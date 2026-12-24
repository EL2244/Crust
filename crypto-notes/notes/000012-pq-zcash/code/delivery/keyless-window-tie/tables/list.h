// Lists of terms and items from programs, the packed table P and its root
#pragma once
#include <map>
#include <unordered_map>
struct List {
  TLayout y;
  u64 *addr; // of each slot
  F *c;
  long used[PARTS] = {};
  long slots() const { return (long)PARTS << y.lo; }
  List(const TLayout &y_) : y(y_) { addr = (u64 *)huge(8 * slots()), c = (F *)huge(16 * slots()); }
  void put(int type, u64 a, F x) {
    int b = y.first(type);
    while (b < PARTS && y.type(b) == type && used[b] >> y.lo) b++;
    if (b == PARTS || y.type(b) != type) printf("no room for slots of type %d\n", type), exit(2);
    long e = ((long)b << y.lo) + used[b]++;
    addr[e] = a, c[e] = x;
  }
  std::map<std::string, u32> index; // (point, place, images of the bits) -> v
  void add(int t, const Pg *P) {
    int p = table_point(t);
    std::vector<u32> v(P->nphi);
    FOR(k, P->nphi) {
      u32 pl = P->phi[2 * k];
      const F *im = P->view + 128L * P->phi[2 * k + 1];
      auto r = index.emplace(std::string((char *)im, 2048) + std::to_string(pl << 2 | p), index.size());
      v[k] = r.first->second;
      if (v[k] >> VB || ppos(pl, 0) >> IB || ppos(pl, pl < 52 ? 127 : 0) >> IB) puts("an index is too wide"), exit(2);
      if (r.second) FOR(b, pl < 52 ? 128 : 1) if (pl >= 52 || !fz(im[b])) put(2 * p + 1, ppos(pl, b) | (u64)v[k] << IB, pl < 52 ? im[b] : F1);
    }
    FOR(s, 4) FOR(i, s < 3 ? P->ns : P->nx)
      for (u32 f = P->S[s][i], e = P->fo[f]; e < P->fo[f + 1]; e++) {
        const u32 *a = P->atom + 3 * P->ent[2 * e];
        if (i >> 20 || a[0] >> 15 || t >> 4) puts("an address is too wide"), exit(2);
        put(2 * p, i | s << 20 | (u64)a[0] << 22 | (u64)t << XB | (u64)v[a[1]] << (XB + 4), P->coef[P->ent[2 * e + 1]]);
      }
  }
  void values(F (*pt)[PB_], F *o) const { // of the tables that the list defines
    std::vector<F> ip(1 << VB, F0), e(3 << 14);
    for (int k = 2 * NPT; k--;) {
      const F *r = pt[k / 2] + (k & 1 ? XB : 0);
      feq(r, 14, &e[0], F1);
      if (~k & 1) feq(r + 14, 14, &e[1 << 14], F1), feq(r + 28, XB - 28, &e[2 << 14], F1);
      FOR(b, PARTS) if (y.type(b) == k) FOR(i, used[b]) {
        u64 a = addr[(b << y.lo) + i];
        F x = fm(c[(b << y.lo) + i], e[a & 16383]);
        if (k & 1) ip[a >> IB] ^= x;
        else o[a >> XB & 15] ^= fm(fm(x, ip[a >> XB + 4]), fm(e[1 << 14 | a >> 14 & 16383], e[2 << 14 | a >> 28 & 511]));
      }
    }
  }
  void pack(F *P) const { // word k of slot e at k 2^(lo + 7) + e
    FOR(b, PARTS)
#pragma omp parallel for schedule(static)
      FOR(i, used[b]) {
        long e = (b << y.lo) + i;
        uint16_t w[16] = {};
        FOR(j, 15) w[j] = 1 << (addr[e] >> 4 * j & 15);
        memcpy(P + e, w, 16), memcpy(P + slots() + e, w + 8, 16), P[2 * slots() + e] = c[e];
      }
  }
  void save(const char *n) const { FILE *f = fopen(n, "wb"); fwrite(used, 8, PARTS, f); FOR(b, PARTS) fwrite(addr + (b << y.lo), 8, used[b], f), fwrite(c + (b << y.lo), 16, used[b], f); fclose(f); }
  void load(const char *n) { FILE *f = fopen(n, "rb"); fread(used, 8, PARTS, f); FOR(b, PARTS) fread(addr + (b << y.lo), 8, used[b], f), fread(c + (b << y.lo), 16, used[b], f); fclose(f); }
};
// The tree over the codeword of P. Only its nodes are kept, and an opened column is computed again from P.
struct ExactTree : Tree {
  const F *P;
  void shape(const TLayout &y, const F *p) {
    OpenShape s = y.open();
    id = 0, lk = s.lk[0], lr = s.lr[0], ng = 3 << (s.mu[0] - 5), P = p;
    nd = (u8 *)huge(64 * n());
  }
  void release() {
    long k = 1L << lk;
#pragma omp parallel
    {
      E8 *b = (E8 *)aligned_alloc(64, 128 * k);
      V *h = (V *)aligned_alloc(64, 32 * k);
#pragma omp for schedule(dynamic)
      FOR(q, 1 << lr) {
        FOR(g, ng) {
          FOR(r, 8) FOR(i, k) e8put(b + i, r, P[(8 * g + r << lk) + i]);
          int lo = lk < 11 ? lk : 11;
          butterflies(b, lk, lo, 1 << lo, q << lk);
          FOR(z, k >> lo) butterflies(b + (z << lo), lo, 0, 1, (q << lk) + (z << lo));
          FOR(z, k / 16) {
            V m[16], *c = h + 8 * z;
            if (!g) gk16(c, id, _mm512_add_epi32(IOTA16, _mm512_set1_epi32((q << lk) + 16 * z)));
            FOR(j, 2) b3t16((u8 *)(b + 16 * z) + 64 * j, 128, m), G16(c, m, KL_K, 2 * g + j, c, 0);
          }
        }
        FOR(z, k) FOR(j, 8) ((u32 *)(nd + 32 * (n() + (q << lk) + z)))[j] = ((u32 *)(h + z / 16 * 8 + j))[z & 15];
      }
      free(b), free(h);
      for (int s = 1; s <= lk + lr; s++) {
        long c0 = n() >> s;
#pragma omp for schedule(static)
        FOR(z, (c0 + 15) / 16) {
          V c[16], m[16], t[16];
          gk16(c, id | s << 8, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(16 * z)));
          b3t16(nd + 64 * (c0 + 16 * z), 64, m);
          G16(c, m, KN_K, 0, c, 0);
          FOR(j, 8) c[8 + j] = ZV;
          b3t16((u8 *)c, 64, t);
          FOR(j, c0 < 16 ? c0 : 16) memcpy(nd + 32 * (c0 + 16 * z + j), t + j, 32);
        }
      }
    }
  }
  void column(Tr *t, long x, int steps) {
    std::vector<F> w(1L << lk);
    std::vector<E8> o(ng + 1);
    E8 *a = (E8 *)((u64)&o[0] + 63 & -64);
    w[0] = F1;
    FOR(b, lk) { F z = cantor(x >> b); FOR(j, 1L << b) w[(1L << b) + j] = fm(w[j], z); }
#pragma omp parallel for schedule(dynamic)
    FOR(r, 8 * ng) e8put(a + r / 8, r % 8, fdot(&w[0], P + (r << lk), 1 << lk));
    tr_raw(t, a, 128 * ng);
    for (long i = n() + x; steps--; i >>= 1) tr_raw(t, nd + 32 * (i ^ 1), 32);
  }
};
