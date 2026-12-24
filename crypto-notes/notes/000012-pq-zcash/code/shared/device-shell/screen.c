// The pages, byte for byte as the Lean device draws them.
#include "shell.h"
void title(u32 c) { board_draw(c); }
void end(void) { board_draw(12); }
void hex(const void *p, u32 n) { for (const u8 *q = p; n--; q++) board_draw("0123456789abcdef"[*q >> 4]), board_draw("0123456789abcdef"[*q & 15]); }
void text(u32 b) { if (32 <= b && b < 127 && b != 92) board_draw(b); else board_draw(92), hex(&b, 1); }
void number(u64 x) { hex(NUM(x), 32); }
void integer(big x) { u8 s = x.hi < 0; if (s) { x.hi = ~x.hi + !x.lo; x.lo = -x.lo; } hex(&s, 1); hex(&x, 16); }
void rows(u32 kind, const word dig) {
#ifdef TWICE
  extern void again(void); again();
#endif
  MARK(71); board_hold(cell.msg[0], cell.lane_msg); title('N'); number(kind); hex(dig, 32); }
static void payouts(const section *x, u32 mask, u32 want) { for (u32 i = 0; i < x->nout; i++) if ((x->kind[i] & mask) == want) { u32 a = x->outs + 53 * i; word w = {0};
  number(rd_num(a, 1)); number(rd_num(a + 1, 8)); rd(a + 9, w, 12); hex(w, 32); rd_word(a + 21, w); hex(w, 32); } }
void lane_pages(const section *x) {   // kinds of output: 1 own, 2 kept, 4 own mint
  title('N'); if (x) { number(x->vin); hex(&x->kept, 16); hex(ZERO, 16); number(x->exp); hex(&x->rest, 16); hex(ZERO, 16); } end();
  title('N'); if (x && x->nks) number(x->th), number(x->abs); end();
  title('N'); if (x) payouts(x, 2, 0); end();
  title('N'); if (x) payouts(x, 4, 4), payouts(x, 3, 1); end();
  title('M'); if (x) for (u32 i = 0; i < x->memo_len; i++) text(rd_num(x->memo + i, 1)); end(); }
void id_name(const word id) { word w; if (!zero(id)) H(w, T_INPUTS, 1, id), hex(w, 32); }
void banner(const session *s) { u64 n = s->c.members; title('B'); hex(s->avk, 32); hex(s->c.label, 32); hex(&s->c.t, 8); hex(&n, 8); end(); }
void approve(void) { board_shown(); MARK(72); need(board_press(), DECLINED); }
