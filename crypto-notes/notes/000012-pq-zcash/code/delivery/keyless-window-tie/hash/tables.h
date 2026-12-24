// The circuits that hash rows: X (Bodies), TW (Words) and TN (Tags). A run takes 2^a rows.
#include "gadgets.h"
#include "shape.h"
static L2 keyed(int view, int lev, const L *x, long n, u32 c, int root) { // keyed BLAKE3 of n 16-byte words, as hk in the box
  L2 k = {L((u128)view | (u128)lev << 32), 0}, v = k;
  if (n > 64) {
    long h = 64;
    while (2 * h < n) h *= 2;
    L2 l = keyed(view, lev, x, h, c, 0), r = keyed(view, lev, x + h, n - h, c + h / 64, 0);
    L a[6] = {k[0], k[1], l[0], l[1], r[0], r[1]};
    auto o = call(0, a, 0, 64, 20 | root);
    return {o[0], o[1]};
  }
  for (long i = 0; i < n; i += 4) {
    L a[6] = {v[0], v[1]};
    R(j, min(4L, n - i)) a[2 + j] = x[i + j];
    auto o = call(c, a, 0, 16 * min(4L, n - i), 16 | !i | (n - i <= 4 ? 2 | root : 0));
    v = {o[0], o[1]};
  }
  return v;
}
static L2 chain(int ctr, LV x) { // a chain of compressions over x, padded with zeros
  L a[6] = {L(LISTIV[0]), L(LISTIV[1])};
  x.resize(x.size() + 3 & -4);
  for (size_t i = 0; i < x.size(); i += 4) {
    copy(&x[i], &x[0] + i + 4, a + 2);
    auto o = call(ctr, a, HI, 64, 0);
    a[0] = o[0], a[1] = o[1];
  }
  return {a[0], a[1]};
}
struct Rows { const u128 *T, *flags, *items; long k, live; }; // the whole table; X's flags; TN's filter; the run
static LV PT[2];                                            // the links' points
struct Out { L k, live, prod, share[2], head, tail; L2 list, cap; };
static Out rows(int view, const Rows *w) {
  const Table &t = SH.t[view];
  int n = 1 << t.a, pay = t.words - 2 * t.d, sw = slicew(t), lw = lgc(sw);
  Out o;
  Books b;
  bk = &b;
  b.open();
  o.k = fld(IN(w->k), 0, 10);
  o.live = view == WORDS ? L(1) : b1(IN(w->live), 0);
  vector<LV> x(n);
  vector<vector<L2>> nd(1);
  LV items;
  L base = view == BODIES ? unitlab(fld(o.k, 0, 10, t.a)) : times2(cls(view == WORDS ? cWORD : cTAG, 0));
  base = cm(base + GA + 1 + (view == WORDS ? fld(o.k, 0, 10, t.a + 1) : L()));
  R(i, n) {
    R(j, pay) x[i].push_back(IN(w->T[((w->k << t.a) + i) * t.words + j]));
    nd[0].push_back(keyed(view, 0, &x[i][0], pay, 0, 8));
    auto bits = [&](long p, int m) { // m bits of the row from bit p
      int s = p % 128, h = min(m, 128 - s);
      return fld(x[i][p / 128], s, h) + (h < m ? fld(x[i][p / 128 + 1], 0, m - h, h) : L());
    };
    if (view == BODIES) {
      L f, row = NATIVE ? L() : cm(base + sc(D2, i));
      R(j, pay / 2) {
        if (j % 128 == 0) b.list(f = IN(w->flags[((w->k << t.a) + i) * (t.words / 256) + j / 128]));
        if (!NATIVE) b.mul(TAKE, dot({{D1, x[i][2 * j + 1]}, {D3, x[i][2 * j]}, {b1(f, j % 128), row + G(j)}}, 1));
      }
    }
    if (view == WORDS && !NATIVE)
      R(j, 192) b.mul(TAKE, dot({{D1, bits(72 * j, 72)}, {bits(72 * j + 44, 1), base + L(2 * (int)i + (j >= 96))}}, 1));
    if (view == TAGS)
      R(j, 17) {
        L y = IN(w->items[((w->k << t.a) + i) * 17 + j]);
        items.push_back(y);
        if (!NATIVE) b.mul(TAKE, dot({{D1, y}, {D3, bits(160 * j, 128)}, {D2, bits(160 * j + 128, 32)}, {b1(y, 107), base}}, 1));
      }
    if (view == TAGS) { // the last 15 entries of a row are the first 15 of the next
      LV u, v;
      R(j, 19) u.push_back(bits(128 * j, j < 18 ? 128 : 96)), v.push_back(bits(2720 + 128 * j, j < 18 ? 128 : 96));
      static thread_local LV prev;
      if (i) R(j, 19) MUST(21, prev[j] + u[j]);
      prev = v;
      if (!NATIVE && !i) R(j, 19) o.head = dot({{o.head, D1}}, u[j]);
      if (!NATIVE && i == n - 1) R(j, 19) o.tail = dot({{o.tail, D1}}, v[j]);
    }
  }
  R(l, min(t.a, t.d)) {
    nd.push_back({});
    R(i, n >> l + 1) {
      L a[4] = {nd[l][2 * i][0], nd[l][2 * i][1], nd[l][2 * i + 1][0], nd[l][2 * i + 1][1]};
      nd[l + 1].push_back(keyed(view, l + 1, a, 4, 0, 8));
    }
    R(i, n) x[i].insert(x[i].end(), nd[l][i >> l ^ 1].begin(), nd[l][i >> l ^ 1].end());
  }
  o.cap = nd.back()[0];
  for (int l = t.a; l < t.d; l++) { // climb to the cap
    L2 s = {IN(w->T[(w->k << t.a) * t.words + pay + 2 * l]), IN(w->T[(w->k << t.a) * t.words + pay + 2 * l + 1])},
       u = mux(b1(o.k, l - t.a), o.cap, s);
    L a[4] = {u[0], u[1], u[0] + o.cap[0] + s[0], u[1] + o.cap[1] + s[1]};
    o.cap = keyed(view, l + 1, a, 4, 0, 8);
    R(i, n) x[i].insert(x[i].end(), s.begin(), s.end());
  }
  if (t.a > t.d) {
    LV c;
    for (auto &y : nd.back()) c.insert(c.end(), y.begin(), y.end());
    o.cap = chain(cFOLD, c);
  }
  b.flush();
  o.list = view == TAGS ? chain(cFILTER, items) : b.cv;
#if !NATIVE
  b.close(o.live);
  o.prod = b.p[TAKE];
  R(s, t.slices) {
    LV e = eql(&PT[s][0], lw, sw), f = eql(&PT[s][lw], t.a), u;
    R(i, n) u.push_back(dot(&e[0], &x[i][s * sw], sw));
    o.share[s] = o.live * dot(&f[0], &u[0], n);
  }
  o.head = o.live * o.head, o.tail = o.live * o.tail;
#endif
  return o;
}
// a run of B or O
struct Pool {
  vector<Blk> blk; vector<Node> node, lnode; vector<Lrun> lrun; vector<Obj> stamp, mint; vector<Head> head;
  vector<Group> group; vector<File> file; vector<Entry> entry; vector<Run<60>> r60; vector<Run<32>> r32;
  vector<Run<8>> chunk; vector<Cut> cut;
};
template <class T> static void each(void (*g)(const T *), const vector<T> &v, long from, int n) {
  static const T idle = {};
  R(i, n) g(NATIVE && from + i < (long)v.size() ? &v[from + i] : &idle);
}
static void pool(Books &b, const int *n, const Pool &p, const long *at) {
  bk = &b;
  each(gBLK, p.blk, at[BLOCK], n[BLOCK]), each(gNODE, p.node, at[NODE], n[NODE]), each(gLNODE, p.lnode, at[LNODE], n[LNODE]);
  each(gLRUN, p.lrun, at[LRUN], n[LRUN]), each(gSTAMP, p.stamp, at[STAMP], n[STAMP]), each(gMINT, p.mint, at[MINT], n[MINT]);
  each(gHEAD, p.head, at[HEAD], n[HEAD]), each(gGROUP, p.group, at[GROUP], n[GROUP]), each(gFILE, p.file, at[FILE_], n[FILE_]);
  each(gENTRY, p.entry, at[ENTRY_], n[ENTRY_]), each(gRUN<60>, p.r60, at[RUN60], n[RUN60]);
  each(gRUN<32>, p.r32, at[RUN32], n[RUN32]), each(gCHUNK, p.chunk, at[CHUNK], n[CHUNK]), each(gCUT, p.cut, at[CUT], n[CUT]);
  b.flush();
}
