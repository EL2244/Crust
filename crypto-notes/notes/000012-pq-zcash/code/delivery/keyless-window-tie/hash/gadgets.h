// The gadgets that open blocks (circuits B and O). Include after native.h or circuit.h. IN(x) is a word that the prover
// supplies; x is read only when the witness is written. Appendix C of the page defines each gadget in words.
#include "chain.h"
#define IN2(x) L2{IN((x).a), IN((x).b)}
#ifndef DELETED
#define DELETED(n) 0
#endif
#define MUST(n, ...) \
  if (!DELETED(n)) az(__VA_ARGS__)
enum { cNODE = 1, cLEAF, cTOKEN, cUNIT, cCHAIN, cROOT, cBOUND, cFILE, cENTRY, cWORD, cTAG };
// label fields: first bit
enum { fH = 0, fPLACE = 10, fPAR = 24, fROW = 25, fIDX = 42, fKIND = 56, fLB = 60, fLM = 74, fLC = 87, fLP = 97, fEND = 107,
       fLEV = 10, fPHASE = 42, fNONE = 44, fFRESH = 45, fC1 = 42, fHOT = 64, fSKIP = 110, fON = 111 };
static const u128 ONE = 1, KAPPA = (u128)0x9e3779b97f4a7c15 << 64 | 0xf39cc0605cedc835; // marks a pending unit
#define PENDING (DELETED(22) ? 0 : KAPPA)
static u128 G(long k) { // g^k for g = x
  u128 r = 1, b = 2;
  for (; k; k >>= 1, b = mu(b, b))
    if (k & 1) r = mu(r, b);
  return r;
}
static L GA, D1, D2, D3, KW[2], KN[2], HE; // challenges, PRF keys, and the height at which the epoch changes
static L b1(const L &x, int i) { return fld(x, i, 1); }
static L cls(int c, const L &x) { return x + L((u128)c << 124); }
static L place(const L &x) { return fld(x, fPLACE, 14) + fld(x, fH, 9, 14); }
static Lin nodeCV[2], nodeStep, nodeFlip, leafStep, spreadX, diagonal, hotPtr, hotRow, hotInt;
static void gadgets_init() {
  chain_init();
  int t[4] = {tBLOCK, tMEMO, tCELLS, tPROVING};
  R(j, 2) nodeCV[j].set([&](int i) { return i >= fKIND && i < fKIND + 4 ? TAGCV[t[i - fKIND]][j] : 0; });
  // levels are unary: bit j is set if the level exceeds j. s(k, j) is the right child's step at level j + 1
  auto s = [](int k, int j) { return j < 0 ? 0 : k == fLP ? G(4L << j) : j > 4 ? 1 : G((k == fLM ? 8 : 9) << j); };
  auto f = [](int j) { return j < 5 ? 0 : ONE << fROW + j - 5; };
  nodeStep.set([&](int i) { int k = i >= fLP ? fLP : i >= fLC ? fLC : fLM; return i < fLM || i >= fEND ? 0 : s(k, i - k) ^ s(k, i - k - 1); });
  nodeFlip.set([&](int i) { int k = i >= fLP ? fLP : i >= fLC ? fLC : fLM; return i < fLM || i >= fEND ? 0 : f(i - k) ^ f(i - k - 1); });
  leafStep.set([&](int i) { int j = i - fLEV; return j < 0 || j >= LEAFD ? 0 : G(1L << j) ^ (j ? G(1L << j - 1) : 0); });
  spreadX.set([](int i) { return i < 7 ? ONE << 7 * i : 0; });
  diagonal.set([](int i) { return i % 8 || i > 48 ? 0 : ONE << i / 8; });
  auto w = [](int i) { return 3 + ENTRY * (i - fHOT) + 5; }; // the memo word that holds the tag of entry a
  auto hot = [](int i) { return i >= fHOT && i < fHOT + 32; };
  hotPtr.set([&](int i) { return hot(i) ? G(w(i) & 255) : 0; });
  hotRow.set([&](int i) { return hot(i) ? (u128)(w(i) >> 8) : 0; });
  hotInt.set([&](int i) { return hot(i) ? (u128)(i - fHOT) : 0; });
}
// products of the forms emitted and consumed, and the list
struct Books {
  L p[2] = {1, 1}, g[2];
  L2 cv = {L(LISTIV[0]), L(LISTIV[1])};
  LV q;
  void open() { g[0] = g[1] = 1; }
  void mul(int s, const L &t) {
    if (!NATIVE) g[s] = g[s] * t;
  }
  void mul(int s, const L &f, const L &t) {
    if (!NATIVE) mul(s, dot({{f, t + 1}}, 1));
  }
  void close(const L &on) {
    if (!NATIVE) R(s, 2) p[s] = p[s] * dot({{on, g[s] + 1}}, 1);
  }
  void list(const L &x) {
    q.push_back(x);
    if (q.size() < 4) return;
    L a[6] = {cv[0], cv[1], q[0], q[1], q[2], q[3]};
    auto o = call(cLIST, a, HI, 64, 0);
    cv = {o[0], o[1]};
    q.clear();
  }
  void list(const L2 &x) { list(x[0]), list(x[1]); }
  void flush() {
    while (q.size()) list(L());
  }
};
static thread_local Books *bk;
enum { EMIT, TAKE };
static L times2(const L &label) { return NATIVE ? L() : D2 * label; }
static L form(const L &a, const L &b, const L &label, const L &e) {
  return NATIVE ? L() : dot({{D1, b}, {D2, label}, {D3, e}}, GA + a);
}
static L form(const L2 &d, const L &label, const L &e = L()) { return form(d[0], d[1], label, e); }
// a unit at pointer p; lab is D2 times its label
static L unit(const L &p, const L2 &w, const L &lab) { return NATIVE ? L() : dot({{D1, w[1]}, {D3, w[0]}}, GA + p + lab); }
static L unitlab(const L &row) { return times2(cls(cUNIT, row)); }
static L2 blk(const L2 &cv, const L2 &x, const L2 &y, int len, int fl) {
  L a[6] = {cv[0], cv[1], x[0], x[1], y[0], y[1]};
  auto o = call(0, a, 0, len, fl);
  return {o[0], o[1]};
}
static L2 H(int t, const vector<L2> &w) { // the chain's hash, after its constant first block
  L2 c = {L(TAGCV[t][0]), L(TAGCV[t][1])};
  for (size_t i = 0; i < w.size(); i += 2) {
    int odd = i + 1 == w.size();
    c = blk(c, w[i], odd ? L2{} : w[i + 1], odd ? 32 : 64, i + 2 >= w.size() ? 10 : 0);
  }
  return c;
}
static L2 mux(const L &b, const L2 &x, const L2 &y) { return {dot({{b, x[0] + y[0]}}, x[0]), dot({{b, x[1] + y[1]}}, x[1])}; }
static L nz(const L &x, bool lie = 0) { // 1 if x is not 0. Here and below, lie is for tests
  L b = x * IN(lie ? 0 : inv0(x.v));
  MUST(1, {{b + 1, x}}, 0);
  return b;
}
#if NATIVE
static u128 carries(u128 x) { return (x ^ x + 1) & ~ONE; }
#endif
static L inc(const L &x, int n, u128 lie = 0) { // x + 1 for an integer of n <= 14 bits, which may not wrap
  L c = IN(carries(x.v) ^ lie), p = (fld(c, 1, 6, 1) + 1) * spreadX(x), q = fld(c, 7, 7) * spreadX(fld(x, 7, n - 7));
  MUST(2, diagonal(p) + fld(diagonal(q), 0, 7, 7) + fld(c, 1, n - 1));
  return x + 1 + fld(c, 1, n - 1, 1);
}
static L gexp(const L &x, int n, long s = 1) { // g^(s x)
  L r = 1;
  R(i, n) r = r * (sc(b1(x, i), G(s << i) ^ 1) + 1);
  return r;
}
static L token(const L &p, const L &leaf, const L &lab) { return form(p, leaf, cls(cTOKEN, lab), 0); }
static L nodelab(const L &y) { return cls(cNODE, y); }
static L keep(const L &y) { return fld(y, fH, 10, fH) + fld(y, fROW, 17, fROW) + fld(y, fNONE, 1, fNONE); }
struct Tok { u128 ptr, leaf, lab; };
#define TOKEN(t, w) L t[3] = {IN((w).ptr), IN((w).leaf), IN((w).lab)}; R(i_, 3) bk->list(t[i_])

struct Blk { W x, tree, r15; u128 wr, l, lab, sum, ctr; Tok t[3]; };
// lab: height, parity, level of the tree (fLB), bit fSKIP: the tree is empty, bit fSKIP - 1: there are leaves
static void gBLK(const Blk *w) {
  bk->open();
  L2 x = IN2(w->x), tree = IN2(w->tree), r = IN2(w->r15), z = r;
  L wr = IN(w->wr), l = fld(IN(w->l), 0, 64), y = IN(w->lab), s = IN(w->sum), ctr = IN(w->ctr), has = b1(y, fSKIP - 1),
    sk = b1(y, fSKIP), h = fld(y, fH, 10), par = fld(y, fPAR, 1, fPAR);
  for (int i = LEAFD; i < 25; i++) z = H(tNODE, {z, {}});
  z = {has * z[0], has * z[1]};
  L2 hd = H(tHEAD, {{wr, l}, tree});
  L a[6] = {x[0], x[1], hd[0], hd[1], z[0], z[1]};
  auto o = call(cVALUE, a, HI, 64, 0);
  bk->list(L2{o[0], o[1]}), bk->list(y), bk->list(ctr), bk->list(r);
  L h1 = inc(h, 10), turn = nz(h1 + HE) + 1;
  bk->mul(TAKE, form(x, cls(cCHAIN, h + par)));
  bk->mul(EMIT, form({o[0], o[1]}, cls(cCHAIN, h1 + par + fld(turn, 0, 1, fPAR))));
  R(i, 2) MUST(3, {{sk, tree[i]}}, 0);
  bk->mul(EMIT, sk + 1, form(tree, nodelab(h + par + fld(y, fLB, 14, fLB) + L(ONE << fKIND))));
  bk->mul(EMIT, has, form(r, cls(cLEAF, h + L(((ONE << LEAFD) - 1) << fLEV)), 1));
  bk->mul(EMIT, has, form(r, cls(cROOT, h), 1));
  bk->mul(TAKE, has, form(r, cls(cROOT, h), ctr));
  MUST(4, {{gexp(wr, 14), gexp(fld(wr, 64, 14), 14)}}, gexp(s, 14)); // s = w + r
  R(j, 3) {
    L p = IN(w->t[j].ptr), lf = j < 2 ? IN(w->t[j].leaf) : gexp(l, LEAFD), t = IN(w->t[j].lab);
    bk->list(p), bk->list(t);
    if (j < 2) bk->list(lf);
    L k = fld(t, fROW, 17, fROW) + fld(t, fNONE, 1, fNONE),
      pl = j == 1 ? fld(t, fPLACE, 14, fPLACE) : fld(j ? s : wr, 0, 14, fPLACE);
    bk->mul(TAKE, token(p, lf, h + k + pl + L((u128)j << fPHASE)));
    bk->mul(EMIT, j < 2 ? token(p, lf, h + k + pl + L((u128)j + 1 << fPHASE)) : token(p, 1, h1 + k));
  }
  bk->close(b1(y, fON));
}
struct Node { W l, r; u128 lab, e; };
static void gNODE(const Node *w) {
  bk->open();
  L2 l = IN2(w->l), r = IN2(w->r);
  L y0 = IN(w->lab), e = IN(w->e), sk = b1(y0, fSKIP);
  // the lowest bits of the four levels have odd parity
  L y = fld(y0, 0, fLB) + fld(y0, fLB + 1, fEND - fLB - 1, fLB + 1) + fld(y0, fLM, 1, fLB) + fld(y0, fLC, 1, fLB) +
        fld(y0, fLP, 1, fLB) + L(ONE << fLB);
  if (DELETED(5)) y = fld(y0, 0, fEND);
  L2 d = blk({nodeCV[0](y), nodeCV[1](y)}, l, r, 64, 10);
  bk->list(d), bk->list(y0), bk->list(e);
  L c = fld(y, 0, fIDX) + fld(y, fIDX, 13, fIDX + 1) + fld(y, fKIND, 4, fKIND) + fld(y, fLB + 1, 13, fLB) +
        fld(y, fLM + 1, 12, fLM) + fld(y, fLC + 1, 9, fLC) + fld(y, fLP + 1, 9, fLP);
  bk->mul(TAKE, form(d, nodelab(y), e));
  bk->mul(EMIT, form(l, nodelab(c), e));
  R(i, 2) MUST(6, {{sk, r[i]}}, 0);
  bk->mul(EMIT, sk + 1, form(r, nodelab(c + L(ONE << fIDX) + nodeFlip(y)), e * nodeStep(y)));
  bk->close(b1(y0, fON));
}
static void gLNODE(const Node *w) {
  bk->open();
  L2 l = IN2(w->l), r = IN2(w->r), d = H(tNODE, {l, r});
  L y0 = IN(w->lab), e = IN(w->e), sk = b1(y0, fSKIP), h = fld(y0, fH, 10),
    y = h + fld(y0, fLEV + 1, LEAFD - 1, fLEV + 1) + L(ONE << fLEV), c = cls(cLEAF, h + fld(y0, fLEV + 1, LEAFD - 1, fLEV));
  bk->list(d), bk->list(y0), bk->list(e);
  bk->mul(TAKE, form(d, cls(cLEAF, y), e));
  bk->mul(EMIT, form(l, c, e));
  R(i, 2) MUST(7, {{sk, r[i]}}, 0);
  bk->mul(EMIT, sk + 1, form(r, c, e * leafStep(y)));
  bk->close(b1(y0, fON));
}
struct Lrun { W x[8]; u128 lab, e; };
static void gLRUN(const Lrun *w) {
  bk->open();
  vector<L2> x;
  R(i, 8) x.push_back(IN2(w->x[i]));
  L y = IN(w->lab), e = IN(w->e), h = fld(y, fH, 10), k = NATIVE ? L() : cm(GA + times2(cls(cLEAF, h))), f = NATIVE ? L() : D3 * e;
  R(i, 8) bk->mul(EMIT, NATIVE ? L() : dot({{D1, x[i][1]}}, k + x[i][0] + sc(f, G(i))));
  for (int n = 4; n; n /= 2) R(i, n) x[i] = H(tNODE, {x[2 * i], x[2 * i + 1]});
  bk->list(x[0]), bk->list(y), bk->list(e);
  bk->mul(TAKE, form(x[0], cls(cLEAF, h + L(7 << fLEV)), e));
  bk->close(b1(y, fON));
}
// an object at the token's place: consumes its digest, and returns the label of the next token
static L object(const L2 &d, const L *t, int phase) {
  L y = t[2], pl = fld(y, fPLACE, 14), ph = L((u128)phase << fPHASE);
  bk->mul(TAKE, form(d, nodelab(fld(y, fH, 10) + fld(y, fIDX + 4, 1, fPAR) + fld(pl, 0, 14, fIDX) + L(ONE << fKIND))));
  bk->mul(TAKE, token(t[0], t[1], keep(y) + fld(pl, 0, 14, fPLACE) + ph + (phase == 1 ? L() : fld(y, fFRESH, 1, fFRESH))));
  return keep(y) + fld(inc(pl, 14), 0, 14, fPLACE) + ph;
} // bit fIDX + 4 of the listed word is the parity of the block's epoch
struct Obj { W d; Tok t; };
static void gSTAMP(const Obj *w) {
  bk->open();
  L2 d = IN2(w->d);
  bk->list(d);
  TOKEN(t, w->t);
  bk->mul(EMIT, token(t[0], t[1], object(d, t, 1)));
  bk->close(b1(t[2], fON));
}
static void gMINT(const Obj *w) { // bit fSKIP: last in its row
  bk->open();
  L2 d = IN2(w->d);
  bk->list(d);
  TOKEN(t, w->t);
  L last = b1(t[2], fSKIP), u = unitlab(fld(t[2], fROW, 17));
  bk->mul(EMIT, token((last + 1) * sc(t[0], G(2)), sc(t[1], 2), object(d, t, 2)));
  bk->mul(TAKE, form(d, cls(cLEAF, fld(t[2], fH, 10)), t[1]));
  bk->mul(EMIT, unit(t[0], {0, fld(place(t[2]), 0, 23, 2) + fld(last, 0, 1, 25) + 2}, u));
  bk->mul(EMIT, unit(sc(t[0], 2), d, u));
  bk->close(b1(t[2], fON));
}
#include "bundles.h"
