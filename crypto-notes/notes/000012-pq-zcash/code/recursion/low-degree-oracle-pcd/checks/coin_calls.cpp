// coin_calls.cpp: where the output words of the child's coin calls go; tree shapes and call counts.  coin_calls layers
#include <array>
#include <string>
#include <set>
#include "extractor.h"
int main(int c, char **v) {
  if (c != 2) DIE("coin_calls layers");
  P.nl = atoi(v[1]);
  setup(1, 0);
  shape();
  // use of each output word of every coin call of the child in slot 0
  for (int term = 0; term < 2; term++) {
    const Prog &p = term ? PX : PN;
    vector<u8> us(p.nv, 0);
    for (auto &o : p.ops) {
      if (o.t == DEF || o.t == CHK)
        for (u32 e = o.e0; e < o.e1; e++) us[p.en[e].a] |= 1, us[p.en[e].b] |= 1;
      if (o.t == BITS || o.t == QS) us[o.x] |= 2;
    }
    for (auto &a : p.calls)
      for (u32 x : a.x) us[x] |= 4;
    int nch = 0, nco = 0, wide = 0, j8 = 0, chw = 0, unused = 0;
    std::set<u32> pl;
    int np = 0;
    std::string s;
    int prevcls = 0, r = 0;
    for (size_t i = 0; i < p.calls.size(); i++) {
      auto &a = p.calls[i];
      if (a.sec != 2) continue;
      if (a.cls == -4 || a.cls == -2) {
        nch++;
        if (a.cls == -4 && a.J == 8) chw++;
      }
      if (a.cls == -2) {
        nco++;
        j8 += a.J == 8;
        if (!term) {
          wide += P.wide(a.cell / P.n1);
          for (int j = 0; j < 8; j++) {
            u32 q = TB.pos[a.y[j]];
            pl.insert(q);
            np++;
            if (q != TB.ce[a.cell].y[j]) puts("PLACE MISMATCH");
          }
        }
        char b[40];
        sprintf(b, " r%d[#%d prev%d]", r++, a.tag & 0xffff, prevcls);
        s += b;
        for (int j = 0; j < 8; j++) s += us[a.y[j]] ? 'u' : '-', unused += j > 1 && !us[a.y[j]];
      }
      if (a.cls == -4 || a.cls == -2) prevcls = a.cls;
    }
    printf("term %d: chain calls %d, coin calls %d, J=8 %d, in a wide group %d, distinct places %zu of %d, plain chain "
           "calls widened %d, coin words unread by V %d\n%s\n",
           term, nch, nco, j8, wide, pl.size(), np, chw, unused, s.c_str());
  }
  // Psi weights all 8 output places of each coin cell, in every slot
  {
    K T[64];
    for (int i = 0; i < P.NT; i++) T[i] = rk();
    static Ctx<K> cx;
    cx.set(T);
    std::map<u32, K> co;
    cx.terms(TB, [&](K k, u32 q) { co[q] ^= k; });
    int n = 0, z = 0;
    for (auto &a : PN.calls)
      if (a.cls == -2)
        for (int j = 0; j < 8; j++) {
          n++;
          z += !co[TB.pos[a.y[j]]];
        }
    printf("coin-cell output places in claim 2, all slots: %d, with zero weight %d\n", n, z);
  }
  for (int i = 0; i < 8; i++) {
    auto &h = P.sh[i];
    double n = (double)h.ntop() * (h.bin ? 1 << h.ib() : 125 * P5[h.d1]);
    printf("tree %d: rows %d k %d n %.0f rate 1/%.1f blocks %d levels %d ib %d t %d height %d calls %.0f\n", i, h.nrow,
           h.k, n, n / h.k, h.nblk(), h.nlev(), h.ib(), h.t, h.nblk() + h.nlev(),
           n * h.nblk() + (n - h.ntop()) / (h.ar() - 1));
  }
  printf("V calls %zu (terminal calls %zu) node calls %zu\n", PT.calls.size(), PX.calls.size(), PN.calls.size());
}
