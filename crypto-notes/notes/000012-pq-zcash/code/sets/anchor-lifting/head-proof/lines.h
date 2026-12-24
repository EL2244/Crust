// lines.h: statement and witness of the head proof, in list order. GN lines, a multiple of 128
constexpr int GN = GN_, B0_ = GN / 128, NU_ = GN / 64;
struct Tk {
  u64 key[4], y[2][8], yc[8], B[8], Bp[8], cr[8], sib[3][8], nonce, sl[8], rt[8], up[4][8], l;
};
struct PW_ {
  Tk t[GN];
};
struct PX_ {
  u64 d1[GN][8], num[GN][2], nx[GN][4], nf[GN][12], tab[256][8], lo, z;
}; // nf: two names, a
extern PW_ *PWT;
extern PX_ *PXS;
// k numbers the hash tag: 16 is ac (the anchor commitment), 17 is wn (the window's tree)
#define PT_(k, w) PAD(31, (u64)(k) << 40 | (w))
