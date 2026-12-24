// piles.h: statement and witness of the pile proof. GN groups, a power of two from 128
constexpr int GN = GN_, LG_ = __builtin_ctz(GN), SN = (2 * LG_ + 1) * GN / 64, SK = (2 * LG_ - 1) * GN / 128,
              ST_ = SN + SK, B0_ = GN / 128, QSP = 3 + SW1, QSB = 32 * QSP; // slots of 64 switches
struct Tk {
  u64 sa[8], y[2][8], k[8], in[8], out[8], Y1[8], rt[8], cr[8], sib[3][8], nonce;
}; // a ticket
struct PW_ {
  Tk t[GN];
  u64 Psi[GN][8];
  u32 pn[2 * GN], pk[GN];
}; // Psi in pile order; source -> entry
struct PX_ {
  u64 d1[GN][8], num[GN][2], nf[2 * GN][4], psi[GN][4], oc[GN][8];
}; // num = n | g << 12 | e << 23 | first << 33
extern PW_ *PWT;
extern PX_ *PXS;
#define PT_(k, w) PAD(31, (u64)(k) << 40 | (w))
