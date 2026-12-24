// final_walk.h: the prover's eq rounds in step 5 of the final proof. A group is 64 consecutive sites.
// The first six rounds work on bits: the wires of a group are extended to the grid {0, 1, infinity}^6, where the value at infinity is the leading coefficient.
#pragma once
#include "final_layers.h"

struct Walk {
  int groups, blocks, l;           // groups in use, blocks of eight groups, log of the number of sites
  // lin[r] = L a_r. by_site[r][lane][c / 8] holds eight consecutive sites; by_group[r][lane][64 block + i] holds site i of eight groups
  V *by_site, *by_group; u64 idle[12][25];
  V *wire, *prod, *mats, *low; KV *grid, *a, *b, *x; Ks phi;
  int most = 0;
  static void linear_lanes(const V* A, V* B) { V C[5];
    UN for (int x = 0; x < 5; x++) C[x] = vx3(vx3(A[x], A[x + 5], A[x + 10]), A[x + 15], A[x + 20]);
    UN for (int x = 0; x < 5; x++) { V D = _mm512_rol_epi64(C[(x + 1) % 5], 1); UN for (int y = 0; y < 5; y++) B[PIx(x, y)] = _mm512_rol_epi64(vx3(A[x + 5 * y], D, C[(x + 4) % 5]), RHO[x + 5 * y]); } }
  static V chi(V a, V b, V c) { return _mm512_ternarylogic_epi64(a, b, c, 0xd2); }
  static State idle_input() {      // the call whose table entry is zero
    State s = {};
    for (int r = 3; r >= 0; r--) { V y[25], o[25]; u64* v = s.lane;
      for (int i = 0; i < 25; i++) y[i] = bits_to_bytes(v[i] ^ (~v[NEXT(i, 1)] & (v[NEXT(i, 2)] ^ (~v[NEXT(i, 3)] & v[NEXT(i, 4)]))));
      linear_inverse(y, 1, o); for (int i = 0; i < 25; i++) v[i] = _mm512_test_epi8_mask(o[i], o[i]);
      if (r) v[0] ^= RCi(r - 1); }
    return s;
  }
  void load(const State* in, int J) {      // in holds 512 * blocks states; those from J on are idle
    l = 32 - __builtin_clz(J - 1); groups = (J + 63) / 64; blocks = (groups + 7) / 8; int n = 64 * blocks;
    if (n > most) { most = n; by_site = alloc<V>(300L * n); by_group = alloc<V>(300L * n); wire = alloc<V>(125L * n); prod = alloc<V>(27 * 75); mats = alloc<V>(75 * 16); low = alloc<V>(75 * 8);
      grid = alloc<KV>(729 * (blocks + 7) / 8 + 729); a = alloc<KV>(SLOTS * (8 * blocks + 1)); b = alloc<KV>(SLOTS * (8 * blocks + 1)); x = alloc<KV>(75); }
    V near = _mm512_mullo_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(25)), far = _mm512_slli_epi64(near, 6);
    for (int h = 0; h < 2; h++) for (int i = 0; i < n; i++) { V A[25], B[25], *o = (h ? by_group : by_site) + i; const State* s = in + (h ? 512 * (i >> 6) + (i & 63) : 8 * i);
      for (int k = 0; k < 25; k++) A[k] = _mm512_i64gather_epi64(h ? far : near, s->lane + k, 8);
      for (int r = 0; r < 12; r++) { linear_lanes(A, B); UN for (int k = 0; k < 25; k++) o[(25L * r + k) * n] = B[k], A[k] = chi(B[k], B[NEXT(k, 1)], B[NEXT(k, 2)]); A[0] = vx(A[0], _mm512_set1_epi64(RCi(r))); } }
    State s = idle_input(); V A[25], B[25]; for (int k = 0; k < 25; k++) A[k] = _mm512_set1_epi64(s.lane[k]);
    for (int r = 0; r < 12; r++) { linear_lanes(A, B); for (int k = 0; k < 25; k++) idle[r][k] = B[k][0], A[k] = chi(B[k], B[NEXT(k, 1)], B[NEXT(k, 2)]); A[0] = vx(A[0], _mm512_set1_epi64(RCi(r))); }
  }
  // For n vectors of lanes: the sets T, Y, N and the outputs of the two layers, at move d
  template <bool Outputs> static void wires(const V* lin, long n, long used, int d, bool second, V* o) {
    const V *t = lin + 25 * n * (5 + 2 * d - second), *u = lin + 25 * n * (3 - d);
    for (int r = 0; r < 25; r += 5) for (long i = 0; i < used; i++) { V p[5], q[5], y[5], m[5];
      UN for (int k = 0; k < 5; k++) p[k] = t[(r + k) * n + i], q[k] = u[(r + k) * n + i];
      UN for (int k = 0; k < 5; k++) y[k] = chi(q[k], q[(k + 1) % 5], q[(k + 2) % 5]);
      UN for (int k = 0; k < 4; k++) m[k] = chi(y[k], y[(k + 1) % 5], y[(k + 2) % 5]);
      m[4] = _mm512_andnot_si512(y[3], y[1]);
      UN for (int k = 0; k < 5; k++) o[(r + k) * n + i] = p[k], o[(25 + r + k) * n + i] = y[k], o[(50 + r + k) * n + i] = m[k];
      if (Outputs) UN for (int k = 0; k < 5; k++) o[(75 + r + k) * n + i] = chi(p[k], p[(k + 1) % 5], p[(k + 2) % 5]), o[(100 + r + k) * n + i] = second ? m[k] : q[k]; }
  }
  void matrices(const KV* w, int lanes, int at) { for (int k = 0; k < lanes; k++) for (int o = 0; o < 16; o++) mats[((o >> 3) * 75 + at + k) * 8 + (o & 7)] = LinearMap::matrices(w[k].p[o]); }
  // out[j][o] byte i = byte o of the weighted sum of the bits of item i, over the lanes of x[j]; each x[j][k] is transposed by PT
  NI void weigh3(const V* mats, const V* const* x, int lanes, u64 (*out)[16]) {
    for (int h = 0; h < 2; h++) { V s[3][8]; UN for (int j = 0; j < 3; j++) UN for (int o = 0; o < 8; o++) s[j][o] = ZV;
      const V* m = mats + h * 600;
      for (int k = 0; k < lanes; k++, m += 8) { V p = x[0][k], q = x[1][k], r = x[2][k];
        UN for (int o = 0; o < 8; o++) { V c = m[o]; s[0][o] = vx(s[0][o], GA(p, c)); s[1][o] = vx(s[1][o], GA(q, c)); s[2][o] = vx(s[2][o], GA(r, c)); } }
      UN for (int j = 0; j < 3; j++) { V t[8]; tq8(s[j], t); VS(out[j] + 8 * h, vx3(vx3(t[0], t[1], t[2]), vx3(t[3], t[4], t[5]), vx(t[6], t[7]))); } }
  }
  static void expand(const V* in, V* o) {      // eight values to the 27 points
    V u[12], v[18]; UN for (int i = 0; i < 4; i++) u[i] = in[i], u[4 + i] = in[4 + i], u[8 + i] = vx(in[i], in[4 + i]);
    UN for (int j = 0; j < 3; j++) UN for (int i = 0; i < 2; i++) v[6 * j + i] = u[4 * j + i], v[6 * j + 2 + i] = u[4 * j + 2 + i], v[6 * j + 4 + i] = vx(u[4 * j + i], u[4 * j + 2 + i]);
    UN for (int j = 0; j < 9; j++) o[3 * j] = v[2 * j], o[3 * j + 1] = v[2 * j + 1], o[3 * j + 2] = vx(v[2 * j], v[2 * j + 1]);
  }
  static int boolean(int p) { return p % 3 < 2 && p / 3 % 3 < 2 && p / 9 < 2 ? p % 3 + 2 * (p / 3 % 3) + 4 * (p / 9) : -1; }
  // grid[729 (g / 64) + p], lane g mod 64: the claim's summand for group g at point p
  void fill_grid(const Stage& S, int d) {
    long n = 64 * blocks; wires<true>(by_group, n, n, d, S.second, wire); matrices(S.w[0], 25, 0); matrices(S.w[1], 25, 25); if (S.second) matrices(S.w[2], 25, 50);
    for (int v = 0; v < blocks; v++) for (int o = 0; o < 27; o++) { int terms[8], nt = 1, bo = boolean(o); terms[0] = 0;
      for (int k = 0, q = o; k < 3; k++, q /= 3) for (int i = 0, m = nt; i < m; i++) { if (q % 3 == 1) terms[i] += 8 << k; if (q % 3 == 2) terms[nt++] = terms[i] + (8 << k); }
      for (int r = 0; r < 25; r += 5) { V e[3][5][27];
        for (int s = 0; s < 3 - S.second; s++) for (int k = 0; k < 5; k++) { const V* w = wire + (25 * s + r + k) * n + 64 * v; V u[8];
          UN for (int i = 0; i < 8; i++) u[i] = w[terms[0] + i];
          for (int j = 1; j < nt; j++) UN for (int i = 0; i < 8; i++) u[i] = vx(u[i], w[terms[j] + i]);
          expand(u, e[s][k]); }
        for (int h = 0; h < 2; h++) { const Layer& L = S.layer(h); for (int i = 0; i < 5; i++) { const V *f = e[L.set][L.cover[L.pivot[i]]], *g = e[L.other][L.with[i]];
          for (int p = 0; p < 27; p++) prod[75 * p + 25 * h + r + i] = permb(PT, _mm512_and_si512(f[p], g[p])); } } }
      int order[27], k = 0, plain = 0;      // points off the cube first
      for (int p = 0; p < 27; p++) if (bo < 0 || boolean(p) < 0) order[k++] = p;
      plain = k;
      for (int p = 0; p < 27; p++) if (bo >= 0 && boolean(p) >= 0) { order[k++] = p; long i = 64 * v + 8 * bo + boolean(p);
        for (int j = 0; j < 50 + 25 * S.second; j++) prod[75 * p + j] = permb(PT, wire[(j < 50 ? 75 + j : j - 25) * n + i]); }
      for (int i = 0; i < 27;) { int stop = i < plain ? plain : 27, m = std::min(3, stop - i); const V* y[3]; u64 out[3][16];
        for (int j = 0; j < 3; j++) y[j] = prod + 75 * order[i + std::min(j, m - 1)];
        weigh3(mats, y, i < plain || !S.second ? 50 : 75, out);
        for (int j = 0; j < m; j++) { KV* g = grid + 729 * (v >> 3) + 27 * o + order[i + j]; UN for (int p = 0; p < 16; p++) g->p[p][v & 7] = out[j][p]; }
        i += m; } }
  }
  // The l eq rounds. r is replaced by the challenges; a, b hold the vectors for the sum rounds
  void eq_rounds(Chain& ch, K& nu, K* r, const Stage& S, int d) {
    fill_grid(S, d); int parts = (blocks + 7) / 8, size = 729; auto hi = eq_vectors(r + 6, l - 6); K rho[16];
    for (int i = 0; i < 6; i++) { Ks e = eq_table(r + i + 1, 5 - i); SE s[32]; for (size_t j = 0; j < e.size(); j++) sex(e[j], s + j);
      K p[3] = {K0, K0, K0};
      for (int c = 0; c < parts; c++) { u64 on = groups - 64 * c >= 64 ? ~0ULL : (1ULL << (groups - 64 * c)) - 1;
        for (int z = 0; z < 3; z++) { KV t[32], u; for (size_t j = 0; j < e.size(); j++) { int q = 0; for (int k = 4; k >= 0; k--) q = 3 * q + (j >> k & 1); t[j] = grid[729 * c + 3 * q + z]; }
          dots(t->p, 16, s, 1, e.size(), u.p); p[z] ^= masked_sum(times(u, hi[c]), on); } }
      rho[i] = ch.eq_round(nu, r[i], p[0] ^ p[1] ^ p[2], p[2]); SE z[2]; sex(rho[i], z); sex(sq(rho[i]), z + 1); size /= 3;
      for (int c = 0; c < parts; c++) for (int j = 0; j < size; j++) { KV* g = grid + 729 * c; KV t[2] = {g[3 * j] ^ g[3 * j + 1] ^ g[3 * j + 2], g[3 * j + 2]}, u; dots(t->p, 16, z, 1, 2, u.p); g[j] = g[3 * j] ^ u; } }
    phi.resize(64 * parts + 1); for (int c = 0; c < parts; c++) kv2aos(grid + 729 * c, &phi[64 * c]);
    // the wires over K, group by group; the last entry is an idle group
    long n = 64 * blocks; wires<false>(by_site, n, 8 * groups, d, S.second, wire); KV e = eq_vectors(rho, 6)[0]; alignas(64) u64 m[16][8]; for (int o = 0; o < 16; o++) VS(m[o], LinearMap::matrices(e.p[o]));
    for (int g = 0; g < groups; g++) {
      for (int k = 0; k < 75 - 25 * S.second; k++) { if (!S.second && k / 25 == Y_SET && k % 5 % 2) continue;
        V y[8]; UN for (int j = 0; j < 8; j++) y[j] = l2p(wire[k * n + 8 * g + j]);
        for (int o = 0; o < 16; o++) { V s = ZV; UN for (int j = 0; j < 8; j += 2) s = vx3(s, af(y[j], m[o][j]), af(y[j + 1], m[o][j + 1])); x[k].p[o] = s; } }
      S.vectors((KV(*)[25])x, a + SLOTS * g, b + SLOTS * g); }
    { V lin[300], w[125]; for (int i = 0; i < 300; i++) lin[i] = _mm512_set1_epi64(idle[i / 25][i % 25]); wires<true>(lin, 1, 1, d, S.second, w); K s = K0;
      for (int k = 0; k < 75; k++) x[k] = bits_kv(w[k][0]);
      for (int k = 0; k < 50 + 25 * S.second; k++) s ^= masked_sum(S.w[k / 25][k % 25], w[k < 50 ? 75 + k : k - 25][0]);
      int g = 8 * blocks; S.vectors((KV(*)[25])x, a + SLOTS * g, b + SLOTS * g); phi.back() = s; }
    for (int i = 6, count = groups; i < l; i++, count = (count + 1) / 2) { Ks e = eq_table(r + i + 1, l - i - 1), c2((count + 1) / 2); K c[2] = {K0, K0};
      for (int g = 0; 2 * g < count; g++) { bool real = 2 * g + 1 < count; int o = real ? 2 * g + 1 : 8 * blocks; KV *p = a + SLOTS * 2 * g, *q = b + SLOTS * 2 * g, *u = a + SLOTS * (2 * g + 1), *w = b + SLOTS * (2 * g + 1);
        if (!real) u = x, w = x + 30, phi[2 * g + 1] = phi.back();
        for (int s = 0; s < REST; s++) u[s] = a[SLOTS * o + s] ^ p[s], w[s] = b[SLOTS * o + s] ^ q[s];
        c2[g] = kdot(u, w, REST); c[0] ^= mul(e[g], phi[2 * g] ^ phi[2 * g + 1] ^ c2[g]); c[1] ^= mul(e[g], c2[g]); }
      rho[i] = ch.eq_round(nu, r[i], c[0], c[1]); SE z; sex(rho[i], &z);
      for (int g = 0; 2 * g < count; g++) { bool real = 2 * g + 1 < count; const KV *u = real ? a + SLOTS * (2 * g + 1) : x, *w = real ? b + SLOTS * (2 * g + 1) : x + 30;
        for (int s = 0; s < REST; s++) { KV t; kse(u + s, &z, &t); a[SLOTS * g + s] = a[SLOTS * 2 * g + s] ^ t; kse(w + s, &z, &t); b[SLOTS * g + s] = b[SLOTS * 2 * g + s] ^ t; }
        phi[g] = phi[2 * g] ^ mul(rho[i], phi[2 * g] ^ phi[2 * g + 1] ^ c2[g] ^ mul(rho[i], c2[g])); } }
    memcpy(r, rho, 16 * l);
    for (int s = REST; s < SLOTS; s++) k0(a + s), k0(b + s);
    kset(a + REST, 0, K1); kset(b + REST, 0, nu ^ kdot(a, b, REST));
  }
  // <U, w_c> for every site c
  void table_values(const KV* U, K* o) {
    long n = 64 * blocks; const V* q = by_site + 75 * n; matrices(U, 25, 0);
    for (long i = 0; i < n; i++) { for (int k = 0; k < 25; k++) prod[k] = permb(PT, chi(q[k * n + i], q[NEXT(k, 1) * n + i], q[NEXT(k, 2) * n + i]));
      const V* y[3] = {prod, prod, prod}; u64 out[3][16]; weigh3(mats, y, 25, out);
      for (int u = 0; u < 8; u++) for (int p = 0; p < 16; p++) ((u8*)(o + 8 * i + u))[p] = out[0][p] >> 8 * u; }
  }
};
