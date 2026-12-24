// witnesses and native functions of the wallet steps
#pragma once
#ifndef SJN
#define SJN 4  // list positions in the Sig+Join step (0 with STOCK, which has separate steps)
#endif
const int PA1 = 16, PA2 = (NPERM - 20) / 2 - NMQ, A2O = CD + 2 <= PA2, SPT = 4;  // path depths; blocks a stretch member
struct Nt {
  F rcm, pk, v, psi;
};
struct WSp {
  F rcm, nk, ak, bl, v, psi, th0, dl;
};
struct WOu {
  F au, rcm, pk, v, th;
};
struct WFe {
  F th, au, rcm, pk, cap, w, fee, dl;
};
struct WNew {
  F r[3];
  WPath p;
};
struct WAct {
  WSp s, s2;
  WOu o[3];
  WFe f;
  F pl[6][6], x, hx[3], prev, bk[8];
  WNew n[2];
};  // pl[slot][0]=keep, [1]=spend root, [2..4]=outputs, [5]=fee
struct WOp {
  F x[4], k[3];
}; /* k one-hot: spend, output, fee slot; all 0 = not opened */
struct WPart {
  F m, mask, com, flo, n1, fin, en[8], a[24];
  WOp q[24];
  F fl[6], hk;
};
struct WEd {
  F s[9], r[9], f[9], pd;
};
struct WPx {
  WPart p;
  WEd e;
  F ex;
}; /* 3 plus, 6 minus ends */
enum { PA_PD = 15 };
static const char TG_SC[17] = "pqn/scope/3\0\0\0\0\0";
struct WStretch {
  F start, b[24][8], fl[24];
};
struct WGen {
  F x, fl[6], y[4], k, ex, b[4];
  WOu o[3];
  WFe f;
};
static F cmof(const Nt& n) { return Hn(G_CM, {n.rcm, n.pk, n.v, n.psi}); }
static F pkof_(F ak, F nk, F bl) { return Hn(G_PK, {Hn(G_OW, {ak, nk}), bl}); }
static F mkof(const WSp& s, u64 e0) {
  return Hn(G_MK, {s.rcm + s.bl, s.nk, cmof({s.rcm, pkof_(s.ak, s.nk, s.bl), s.v, s.psi}), fu(e0)});
}
static F nfof(const F& mk, u64 e) {
  F x[2] = {mk, fu(e & ~3ULL)}, o[4];
  Hn(G_NF, x, 2, o);
  return o[e & 3];
}
static F aof(const WOp& q) { return Hn(q.k[0] == F1 ? G_ACT : q.k[1] == F1 ? G_OU : G_FS, q.x, 4); }
static WOp opS(const WSp& s, u64 e0) { return {Hn(G_TH, {s.th0, s.dl}), mkof(s, e0), s.ak, s.v, F1, F0, F0}; }
static Nt noteO(const WOu& o) { return {o.rcm, o.pk, o.v, Hn(G_PAD, {o.th, o.au})}; }
static WOp opO(const WOu& o) { return {o.th, cmof(noteO(o)), o.au, o.v, F0, F1, F0}; }
static WOp opF(const WFe& f) { return {f.th, Hn(G_FO, {f.rcm, f.pk, f.cap, f.dl}), f.au, f.w, F0, F0, F1}; }
static Nt noteF(const WFe& f) { return {f.rcm, f.pk, f.w - f.fee, aof(opF(f))}; }
static F msgof(F m, F mask, F com, F flo) { return Hn(G_MSG, {m, mask, com, flo}); }
static F dgof(F a, F x, F y, u64 ex) { return Hn(G_DG, {a, x, y, fu(ex)}); }
static F Dof(const F* a, int n1) {
  F d = F0;
  for (int i = 0; i < n1; i += 3) d = Hn(G_D, {d, a[i], i + 1 < n1 ? a[i + 1] : F0, i + 2 < n1 ? a[i + 2] : F0});
  return d;
}
