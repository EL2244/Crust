// lines.h: statement and witness of the lift proof. LINES lines; ENC 1 adds the encrypted witness of the
// first stage
constexpr int LINES = LINES_, PER = 4, BLOCKS = LINES / 256; // lines a strip, blocks of lines
struct Line {
  u64 sl[4], ot[8], rt[8], up[4][8], l, nonce; // up: the siblings on the path from rt to the table
};
struct Witness {
  Line t[LINES];
  u64 ke[4];
};
struct Statement {
  u64 d1[LINES][8], ce[LINES][14], nu[4], tg[8]; // the public words; ce, nu and tg are read only if ENC
  u64 tab[256][8], lo, hi;
};
extern Witness *W_lift;
extern Statement *X_lift;
#define TAG(k, w) PAD(31, (u64)(k) << 40 | (w)) // k numbers the hash tag
enum { AC = 16, WN = 17, AF = 18 };
