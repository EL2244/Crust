// The modelled hardware: button, seed store, latch, screen and port. The last 256 bytes of the input stand for what is not the host's:
// seed, random word, length of the request, and the two presses. The output is the screen, then the reply.
#pragma clang section bss = ".board"
#define port_send wire_send
#define port_sent wire_sent
#include "device.c"
#undef port_send
#undef port_sent
#include "shell.h"
enum { LOCKED, OPEN, HELD, SHOWN, APPROVED, SPENT };
static struct { u32 state, screen; word held[2]; } hw;
#define BOARD ((const u32 *)(HOST + 0xff00))
u32 board_press(void) { u32 second = hw.state == SHOWN; if ((hw.state && !second) || !(BOARD[17] >> second & 1)) return 0; hw.state++; return 1; }
void board_secrets(word seed, word noise) { if (hw.state == OPEN) copy(seed, BOARD, 32), copy(noise, BOARD + 8, 32); }
u32 board_length(void) { return BOARD[16] < 0xff00 ? BOARD[16] : 0; }
void board_hold(const word pool, const word lane) { if (hw.state == OPEN) copy(hw.held[0], pool, 32), copy(hw.held[1], lane, 32), hw.state = HELD; }
void board_draw(u32 b) { if (hw.state == HELD) wire_send(&b, 1), hw.screen++; }
void board_shown(void) { if (hw.state == HELD) { wire_send(ZERO, -hw.screen & 3); hw.state = SHOWN; } }
void board_held(word pool, word lane) { static u32 read; if (hw.state == APPROVED && !read++) copy(pool, hw.held[0], 32), copy(lane, hw.held[1], 32); }
void port_send(const void *p, u32 n) { if (hw.state == APPROVED) wire_send(p, n); }
u32 port_sent(void) { return hw.state == APPROVED ? wire_sent() - (hw.screen + 3 & ~3) : 0; }
void board_off(u32 code) { COUNT(code); COUNT(hw.state >= SHOWN); COUNT(hw.screen); COUNT(port_sent()); hw.state = SPENT; for (;;) MARK(99); }
