#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <windowsx.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

#define FONT_GLYPH_WIDTH 10
#define FONT_GLYPH_HEIGHT 19
#define CELL_WIDTH 16
#define CELL_HEIGHT 20
#define RAIN_SPACING 10
#define MIN_DROP_INTERVAL_FRAMES 5
#define MAX_DROP_INTERVAL_FRAMES 28
#define MIN_GLYPH_CHANGE_INTERVAL_FRAMES 2
#define TIMER_ID 1
#define FRAME_INTERVAL_MS 16
#define MOUSE_STARTUP_GRACE_MS 2000

static const WCHAR KATAKANA_GLYPHS[] =
    L"ｱｲｳｴｵｶｷｸｹｺｻｼｽｾｿﾀﾁﾂﾃﾄﾅﾆﾇﾈﾉ"
    L"ﾊﾋﾌﾍﾎﾏﾐﾑﾒﾓﾔﾕﾖﾗﾘﾙﾚﾛﾜﾝｰﾞﾟ";
static const WCHAR ALPHANUMERIC_GLYPHS[] =
    L"ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    L"abcdefghijklmnopqrstuvwxyz"
    L"0123456789";
static const WCHAR HANGUL_GLYPHS[] =
    L"가나다라마바사아자차카타파하"
    L"한국어한글안녕하세요";
static const WCHAR GLYPHS[] =
    L"ｱｲｳｴｵｶｷｸｹｺｻｼｽｾｿﾀﾁﾂﾃﾄﾅﾆﾇﾈﾉ"
    L"ﾊﾋﾌﾍﾎﾏﾐﾑﾒﾓﾔﾕﾖﾗﾘﾙﾚﾛﾜﾝｰﾞﾟ"
    L"ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    L"abcdefghijklmnopqrstuvwxyz"
    L"0123456789"
    L"가나다라마바사아자차카타파하"
    L"한국어한글안녕하세요";
#define GLYPH_COUNT ((int)(sizeof(GLYPHS) / sizeof(GLYPHS[0]) - 1))
#define KATAKANA_COUNT ((int)(sizeof(KATAKANA_GLYPHS) / sizeof(KATAKANA_GLYPHS[0]) - 1))
#define ALPHANUMERIC_COUNT ((int)(sizeof(ALPHANUMERIC_GLYPHS) / sizeof(ALPHANUMERIC_GLYPHS[0]) - 1))
#define HANGUL_COUNT ((int)(sizeof(HANGUL_GLYPHS) / sizeof(HANGUL_GLYPHS[0]) - 1))

typedef struct RainColumn {
    int head;
    int length;
    int speed;
    int tick;
    int glyph_tick;
} RainColumn;

static HWND g_window;
static int g_width;
static int g_height;
static int g_columns;
static int g_rows;
static HDC g_back_dc;
static HBITMAP g_back_bitmap;
static HBITMAP g_old_bitmap;
static uint32_t *g_pixels;
static uint8_t *g_glyph_mask;
static uint8_t *g_symbols;
static RainColumn *g_rain;
static uint32_t g_random_state;
static BOOL g_mouse_position_set;
static BOOL g_preview;
static DWORD g_mouse_grace_until;
static POINT g_last_mouse_position;

static uint32_t random_value(void)
{
    uint32_t value = g_random_state;
    value ^= value << 13;
    value ^= value >> 17;
    value ^= value << 5;
    g_random_state = value;
    return value;
}

static uint8_t random_glyph(void)
{
    if (random_value() % 5 == 0)
        return (uint8_t)(KATAKANA_COUNT +
                         random_value() % ALPHANUMERIC_COUNT);
    if (random_value() % 2 == 0)
        return (uint8_t)(random_value() % KATAKANA_COUNT);
    return (uint8_t)(KATAKANA_COUNT + ALPHANUMERIC_COUNT +
                     random_value() % HANGUL_COUNT);
}

static void release_resources(void)
{
    if (g_back_dc && g_old_bitmap)
        SelectObject(g_back_dc, g_old_bitmap);
    if (g_back_bitmap)
        DeleteObject(g_back_bitmap);
    if (g_back_dc)
        DeleteDC(g_back_dc);
    free(g_glyph_mask);
    free(g_symbols);
    free(g_rain);

    g_back_dc = NULL;
    g_back_bitmap = NULL;
    g_old_bitmap = NULL;
    g_pixels = NULL;
    g_glyph_mask = NULL;
    g_symbols = NULL;
    g_rain = NULL;
    g_width = 0;
    g_height = 0;
    g_columns = 0;
    g_rows = 0;
}

static int random_length(void)
{
    int maximum = g_rows > 16 ? g_rows / 2 : 8;
    int length = 5 + (int)(random_value() % (uint32_t)(maximum - 4));
    length = (length * 4 + 2) / 3;
    return (length * 4 + 1) / 3;
}

static int drop_speed_for_length(int length)
{
    int maximum = g_rows > 16 ? g_rows / 2 : 8;
    int maximum_length = (maximum * 4 + 2) / 3;
    maximum_length = (maximum_length * 4 + 1) / 3;
    int speed;

    if (length < 5)
        length = 5;
    if (length > maximum_length)
        length = maximum_length;

    speed = MAX_DROP_INTERVAL_FRAMES -
            ((length - 5) *
             (MAX_DROP_INTERVAL_FRAMES - MIN_DROP_INTERVAL_FRAMES)) /
            (maximum_length - 5);
    if (speed < MIN_DROP_INTERVAL_FRAMES)
        speed = MIN_DROP_INTERVAL_FRAMES;
    return speed;
}

static BOOL create_resources(HWND window)
{
    RECT client;
    BITMAPINFO bitmap_info;
    HDC atlas_dc = NULL;
    HBITMAP atlas_bitmap = NULL;
    HBITMAP atlas_old_bitmap = NULL;
    HFONT font = NULL;
    HGDIOBJ atlas_old_font = NULL;
    uint32_t *atlas_pixels = NULL;
    int atlas_width = FONT_GLYPH_WIDTH * GLYPH_COUNT;
    int x;
    int y;
    int i;
    size_t symbol_count;
    size_t symbol_index;

    if (!GetClientRect(window, &client))
        return FALSE;

    g_width = client.right - client.left;
    g_height = client.bottom - client.top;
    if (g_width <= 0 || g_height <= 0)
        return FALSE;

    g_columns = (g_width + RAIN_SPACING - 1) / RAIN_SPACING;
    g_rows = (g_height + CELL_HEIGHT - 1) / CELL_HEIGHT;
    symbol_count = (size_t)g_columns * (size_t)g_rows;

    ZeroMemory(&bitmap_info, sizeof(bitmap_info));
    bitmap_info.bmiHeader.biSize = sizeof(bitmap_info.bmiHeader);
    bitmap_info.bmiHeader.biWidth = g_width;
    bitmap_info.bmiHeader.biHeight = -g_height;
    bitmap_info.bmiHeader.biPlanes = 1;
    bitmap_info.bmiHeader.biBitCount = 32;
    bitmap_info.bmiHeader.biCompression = BI_RGB;

    g_back_dc = CreateCompatibleDC(NULL);
    if (!g_back_dc)
        goto failed;
    g_back_bitmap = CreateDIBSection(g_back_dc, &bitmap_info, DIB_RGB_COLORS,
                                    (void **)&g_pixels, NULL, 0);
    if (!g_back_bitmap || !g_pixels)
        goto failed;
    g_old_bitmap = (HBITMAP)SelectObject(g_back_dc, g_back_bitmap);
    if (!g_old_bitmap || g_old_bitmap == (HBITMAP)HGDI_ERROR)
        goto failed;

    ZeroMemory(&bitmap_info, sizeof(bitmap_info));
    bitmap_info.bmiHeader.biSize = sizeof(bitmap_info.bmiHeader);
    bitmap_info.bmiHeader.biWidth = atlas_width;
    bitmap_info.bmiHeader.biHeight = -CELL_HEIGHT;
    bitmap_info.bmiHeader.biPlanes = 1;
    bitmap_info.bmiHeader.biBitCount = 32;
    bitmap_info.bmiHeader.biCompression = BI_RGB;

    atlas_dc = CreateCompatibleDC(NULL);
    if (!atlas_dc)
        goto failed;
    atlas_bitmap = CreateDIBSection(atlas_dc, &bitmap_info, DIB_RGB_COLORS,
                                   (void **)&atlas_pixels, NULL, 0);
    if (!atlas_bitmap || !atlas_pixels)
        goto failed;
    atlas_old_bitmap = (HBITMAP)SelectObject(atlas_dc, atlas_bitmap);
    if (!atlas_old_bitmap || atlas_old_bitmap == (HBITMAP)HGDI_ERROR)
        goto failed;

    ZeroMemory(atlas_pixels, (size_t)atlas_width * CELL_HEIGHT * sizeof(uint32_t));
    font = CreateFontW(-FONT_GLYPH_HEIGHT, 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE,
                       DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS,
                       NONANTIALIASED_QUALITY, FIXED_PITCH | FF_MODERN,
                       L"Segoe UI");
    if (!font)
        goto failed;

    atlas_old_font = SelectObject(atlas_dc, font);
    if (!atlas_old_font || atlas_old_font == HGDI_ERROR)
        goto failed;
    SetBkMode(atlas_dc, TRANSPARENT);
    SetTextColor(atlas_dc, RGB(255, 255, 255));
    SetTextAlign(atlas_dc, TA_LEFT | TA_TOP);
    for (i = 0; i < GLYPH_COUNT; ++i) {
        RECT clip = { i * FONT_GLYPH_WIDTH, 0,
                      (i + 1) * FONT_GLYPH_WIDTH, CELL_HEIGHT };
        ExtTextOutW(atlas_dc, i * FONT_GLYPH_WIDTH, 0, ETO_CLIPPED, &clip,
                    &GLYPHS[i], 1, NULL);
    }

    g_glyph_mask = (uint8_t *)malloc((size_t)GLYPH_COUNT * CELL_WIDTH * CELL_HEIGHT);
    g_symbols = (uint8_t *)malloc(symbol_count);
    g_rain = (RainColumn *)malloc((size_t)g_columns * sizeof(RainColumn));
    if (!g_glyph_mask || !g_symbols || !g_rain)
        goto failed;

    for (symbol_index = 0; symbol_index < symbol_count; ++symbol_index)
        g_symbols[symbol_index] = random_glyph();

    for (i = 0; i < GLYPH_COUNT; ++i) {
        for (y = 0; y < CELL_HEIGHT; ++y) {
            for (x = 0; x < CELL_WIDTH; ++x) {
                int source_x = x * FONT_GLYPH_WIDTH / CELL_WIDTH;
                uint32_t pixel = atlas_pixels[(size_t)y * atlas_width +
                                               i * FONT_GLYPH_WIDTH + source_x];
                uint8_t red = (uint8_t)((pixel >> 16) & 0xff);
                uint8_t green = (uint8_t)((pixel >> 8) & 0xff);
                uint8_t blue = (uint8_t)(pixel & 0xff);
                uint8_t mask = red > green ? red : green;
                if (blue > mask)
                    mask = blue;
                g_glyph_mask[((size_t)i * CELL_HEIGHT + y) * CELL_WIDTH + x] = mask;
            }
        }
    }

    for (i = 0; i < g_columns; ++i) {
        g_rain[i].length = random_length();
        g_rain[i].head = (int)(random_value() % (uint32_t)(g_rows + g_rain[i].length))
                         - g_rain[i].length;
        g_rain[i].speed = drop_speed_for_length(g_rain[i].length);
        g_rain[i].tick = (int)(random_value() % (uint32_t)g_rain[i].speed);
        g_rain[i].glyph_tick = 0;
    }

    SelectObject(atlas_dc, atlas_old_font);
    SelectObject(atlas_dc, atlas_old_bitmap);
    DeleteObject(font);
    DeleteObject(atlas_bitmap);
    DeleteDC(atlas_dc);
    return TRUE;

failed:
    if (atlas_dc && atlas_old_font && atlas_old_font != HGDI_ERROR)
        SelectObject(atlas_dc, atlas_old_font);
    if (atlas_dc && atlas_old_bitmap && atlas_old_bitmap != (HBITMAP)HGDI_ERROR)
        SelectObject(atlas_dc, atlas_old_bitmap);
    if (font)
        DeleteObject(font);
    if (atlas_bitmap)
        DeleteObject(atlas_bitmap);
    if (atlas_dc)
        DeleteDC(atlas_dc);
    release_resources();
    return FALSE;
}

static void draw_glyph(int column, int row, int glyph, int brightness, BOOL head)
{
    int x0 = column * RAIN_SPACING;
    int y0 = row * CELL_HEIGHT;
    int x;
    int y;

    for (y = 0; y < CELL_HEIGHT && y0 + y < g_height; ++y) {
        uint32_t *destination = g_pixels + (size_t)(y0 + y) * g_width + x0;
        const uint8_t *mask = g_glyph_mask +
                              ((size_t)glyph * CELL_HEIGHT + y) * CELL_WIDTH;
        for (x = 0; x < CELL_WIDTH && x0 + x < g_width; ++x) {
            unsigned int intensity = ((unsigned int)mask[x] * brightness) / 255;
            if (intensity) {
                unsigned int red = head ? 48 : 0;
                unsigned int green = head ? 255 : intensity;
                unsigned int blue = head ? 230 : intensity / 5;
                destination[x] = (red << 16) | (green << 8) | blue;
            }
        }
    }
}

static void render_frame(HWND window)
{
    int column;
    HDC window_dc;

    if (!g_pixels || !g_rain || !g_glyph_mask || !g_symbols)
        return;

    memset(g_pixels, 0, (size_t)g_width * g_height * sizeof(uint32_t));
    for (column = 0; column < g_columns; ++column) {
        RainColumn *stream = &g_rain[column];
        int row;

        if (++stream->tick >= stream->speed) {
            stream->tick = 0;
            ++stream->head;
            if (stream->head - stream->length >= g_rows) {
                stream->length = random_length();
                stream->head = -(int)(random_value() %
                                     (uint32_t)(g_rows / 2 + 1));
                stream->speed = drop_speed_for_length(stream->length);
                stream->tick = 0;
                stream->glyph_tick = 0;
            }
        }

        ++stream->glyph_tick;
        {
            int glyph_change_interval =
                (stream->speed + 2) / 3;
            glyph_change_interval =
                (glyph_change_interval * 2 + 2) / 3;
            if (glyph_change_interval < MIN_GLYPH_CHANGE_INTERVAL_FRAMES)
                glyph_change_interval = MIN_GLYPH_CHANGE_INTERVAL_FRAMES;
            if (stream->head >= 0 && stream->head < g_rows &&
                stream->glyph_tick >= glyph_change_interval) {
                stream->glyph_tick = 0;
                size_t symbol_index =
                    (size_t)column * g_rows + stream->head;
                g_symbols[symbol_index] = random_glyph();
            }
        }

        for (row = stream->head - stream->length + 1;
             row <= stream->head && row < g_rows; ++row) {
            int distance;
            int brightness;
            if (row < 0)
                continue;
            distance = stream->head - row;
            brightness = distance == 0 ? 255 :
                         220 - (distance * 188) / stream->length;
            if (brightness < 24)
                brightness = 24;
            draw_glyph(column, row,
                       g_symbols[(size_t)column * g_rows + row],
                       brightness, distance == 0);
        }
    }

    window_dc = GetDC(window);
    if (window_dc) {
        BitBlt(window_dc, 0, 0, g_width, g_height, g_back_dc, 0, 0, SRCCOPY);
        ReleaseDC(window, window_dc);
    }
}

static LRESULT CALLBACK window_proc(HWND window, UINT message,
                                    WPARAM wparam, LPARAM lparam)
{
    switch (message) {
    case WM_CREATE:
        if (!create_resources(window))
            return -1;
        if (!SetTimer(window, TIMER_ID, FRAME_INTERVAL_MS, NULL)) {
            release_resources();
            return -1;
        }
        render_frame(window);
        return 0;
    case WM_TIMER:
        if (wparam == TIMER_ID)
            render_frame(window);
        return 0;
    case WM_PAINT: {
        PAINTSTRUCT paint;
        HDC dc = BeginPaint(window, &paint);
        if (g_back_dc && g_width > 0 && g_height > 0)
            BitBlt(dc, 0, 0, g_width, g_height, g_back_dc, 0, 0, SRCCOPY);
        else
            FillRect(dc, &paint.rcPaint, (HBRUSH)GetStockObject(BLACK_BRUSH));
        EndPaint(window, &paint);
        return 0;
    }
    case WM_ERASEBKGND:
        return 1;
    case WM_SIZE:
        if (g_window == window && g_width > 0 &&
            ((int)LOWORD(lparam) != g_width ||
             (int)HIWORD(lparam) != g_height)) {
            release_resources();
            if (!create_resources(window))
                PostMessageW(window, WM_CLOSE, 0, 0);
        }
        return 0;
    case WM_SETCURSOR:
        SetCursor(NULL);
        return TRUE;
    case WM_MOUSEMOVE: {
        POINT position = { GET_X_LPARAM(lparam), GET_Y_LPARAM(lparam) };
        if (g_preview)
            return 0;
        if (!g_mouse_position_set ||
            (LONG)(GetTickCount() - g_mouse_grace_until) < 0) {
            g_mouse_position_set = TRUE;
            g_last_mouse_position = position;
            return 0;
        }
        if (abs(position.x - g_last_mouse_position.x) > 3 ||
            abs(position.y - g_last_mouse_position.y) > 3)
            PostMessageW(window, WM_CLOSE, 0, 0);
        return 0;
    }
    case WM_LBUTTONDOWN:
    case WM_RBUTTONDOWN:
    case WM_MBUTTONDOWN:
        if (!g_preview && (LONG)(GetTickCount() - g_mouse_grace_until) < 0)
            return 0;
        if (g_preview)
            return 0;
        DestroyWindow(window);
        return 0;
    case WM_KEYDOWN:
        if (!g_preview)
            DestroyWindow(window);
        return 0;
    case WM_CLOSE:
        DestroyWindow(window);
        return 0;
    case WM_SYSCOMMAND:
        if ((wparam & 0xfff0) == SC_SCREENSAVE ||
            (wparam & 0xfff0) == SC_MONITORPOWER)
            return 0;
        break;
    case WM_DESTROY:
        KillTimer(window, TIMER_ID);
        release_resources();
        PostQuitMessage(0);
        return 0;
    }
    return DefWindowProcW(window, message, wparam, lparam);
}

static BOOL is_option(const WCHAR *command, WCHAR option)
{
    while (*command == L' ' || *command == L'\t')
        ++command;
    return (*command == L'/' || *command == L'-') &&
           (command[1] == option || command[1] == (WCHAR)(option - L'a' + L'A'));
}

int WINAPI wWinMain(HINSTANCE instance, HINSTANCE previous, PWSTR command_line,
                    int show_command)
{
    WNDCLASSEXW window_class;
    MSG message;
    HWND parent = NULL;
    DWORD style;
    DWORD extended_style;
    int x;
    int y;
    int width;
    int height;
    BOOL preview = FALSE;
    LARGE_INTEGER counter;
    (void)previous;
    (void)show_command;

    g_random_state = (uint32_t)GetTickCount() ^ (uint32_t)GetCurrentProcessId();
    QueryPerformanceCounter(&counter);
    g_random_state ^= (uint32_t)counter.LowPart;
    if (!g_random_state)
        g_random_state = 0x9e3779b9u;

    if (is_option(command_line, L'c')) {
        MessageBoxW(NULL, L"Matrix Rain screensaver. Press Escape or move the mouse to exit.",
                    L"Matrix Rain", MB_OK | MB_ICONINFORMATION);
        return 0;
    }

    if (is_option(command_line, L'p')) {
        const WCHAR *argument = command_line + 2;
        while (*argument == L' ' || *argument == L'\t')
            ++argument;
        parent = (HWND)(UINT_PTR)wcstoull(argument, NULL, 10);
        if (!parent || !IsWindow(parent))
            return 1;
        preview = TRUE;
        {
            RECT parent_rect;
            if (!GetClientRect(parent, &parent_rect))
                return 1;
            width = parent_rect.right - parent_rect.left;
            height = parent_rect.bottom - parent_rect.top;
        }
        x = 0;
        y = 0;
    } else {
        x = GetSystemMetrics(SM_XVIRTUALSCREEN);
        y = GetSystemMetrics(SM_YVIRTUALSCREEN);
        width = GetSystemMetrics(SM_CXVIRTUALSCREEN);
        height = GetSystemMetrics(SM_CYVIRTUALSCREEN);
    }

    ZeroMemory(&window_class, sizeof(window_class));
    window_class.cbSize = sizeof(window_class);
    window_class.hInstance = instance;
    window_class.lpfnWndProc = window_proc;
    window_class.lpszClassName = L"MatrixRainScreensaverWindow";
    window_class.hCursor = LoadCursorW(NULL, MAKEINTRESOURCEW(32512));
    window_class.hbrBackground = (HBRUSH)GetStockObject(BLACK_BRUSH);
    if (!RegisterClassExW(&window_class))
        return 1;

    style = preview ? WS_CHILD | WS_VISIBLE : WS_POPUP;
    extended_style = preview ? 0 : WS_EX_TOPMOST | WS_EX_TOOLWINDOW;
    g_preview = preview;
    g_window = CreateWindowExW(extended_style, window_class.lpszClassName,
                               L"Matrix Rain", style, x, y, width, height,
                               parent, NULL, instance, NULL);
    if (!g_window)
        return 1;

    if (!preview)
        SetWindowPos(g_window, HWND_TOPMOST, x, y, width, height,
                     SWP_SHOWWINDOW);
    else
        ShowWindow(g_window, SW_SHOW);
    if (!preview) {
        g_mouse_position_set = GetCursorPos(&g_last_mouse_position);
        if (g_mouse_position_set)
            ScreenToClient(g_window, &g_last_mouse_position);
        g_mouse_grace_until = GetTickCount() + MOUSE_STARTUP_GRACE_MS;
    }
    UpdateWindow(g_window);

    while (GetMessageW(&message, NULL, 0, 0) > 0) {
        TranslateMessage(&message);
        DispatchMessageW(&message);
    }
    return (int)message.wParam;
}