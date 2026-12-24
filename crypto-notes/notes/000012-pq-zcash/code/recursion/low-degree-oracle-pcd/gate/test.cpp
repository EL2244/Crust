// test.cpp: ./test nl n1 G extra threads path reps; whole gate step, checks at points of K from a fixed seed, false rows
#include "gate.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <vector>
using namespace std;
typedef uint8_t u8;
typedef uint64_t u64;
static u64 sd = 88172645463325252ULL;
static u64 rnd() {
  sd ^= sd << 13;
  sd ^= sd >> 7;
  sd ^= sd << 17;
  return sd;
}
static gk rk() { return {rnd(), rnd()}; }
static gk operator^(gk a, gk b) { return {a.lo ^ b.lo, a.hi ^ b.hi}; }
static gk operator*(gk a, gk b) { return gate_mul(a, b); }
static bool operator==(gk a, gk b) { return a.lo == b.lo && a.hi == b.hi; }
static double now() {
  timespec t;
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
  return t.tv_sec * 1e3 + 1e-6 * t.tv_nsec;
}
int main(int c, char **v) {
  if (c != 8) return puts("test layers rows groups extra threads path repeats"), 1;
  int nl = atoi(v[1]), n1 = atoi(v[2]), G = atoi(v[3]), A = atoi(v[4]), T = atoi(v[5]), path = atoi(v[6]),
      rep = atoi(v[7]), mb = 164, nq = 4, J = 8, m = 8 * mb, R = G + A, k = 0;
  while ((1 << k) < R) k++;
  const gk O = {0, 0};
  // the last layer on top of f gives TurboSHAKE128: the first 8 bytes for the empty message (RFC 9861), and a checksum
  // of 160 bytes for the message 0, 1, .., 163
  for (int len : {0, mb}) {
    gate_par p = {11, len, 0x1f, 5, 2, 1, path};
    gate_ctx *g = gate_new(&p);
    u64 b[80];
    u8 x[4 * 164];
    for (int i = 0; i < 4 * mb; i++) x[i] = i % mb;
    for (int n = 1; n < 5; n += 3) {
      gate_hash(g, n, x, (u8 *)b);
      u64 *r = b + 20 * (n - 1), s = 0;
      for (int i = 0; i < (len ? 20 : 1); i++)
        s = (s << 1 | s >> 63) ^ r[i] ^ (~r[i / 5 * 5 + (i + 1) % 5] & r[i / 5 * 5 + (i + 2) % 5]) ^
            (i ? 0 : 0x8000000080008008ULL);
      if (s != (len ? 0x6fa61f6dead6114fULL : 0xf2af83591c5f411eULL)) return puts("FAIL known answer"), 1;
    }
    gate_free(g);
  }
  { // the 128 packing constants are independent over F2
    unsigned __int128 e[128] = {};
    for (int i = 0; i < 256; i++) {
      if (gate_chunk(i)) continue;
      gk a = gate_eps(i);
      unsigned __int128 u = (unsigned __int128)a.hi << 64 | a.lo;
      int t = 127;
      for (; t >= 0 && (!(u >> t & 1) || e[t]); t--)
        if (u >> t & 1) u ^= e[t];
      if (t < 0) return puts("FAIL packing"), 1;
      e[t] = u;
    }
  }
  gate_par p = {nl, mb, 0x1f, nq, n1, T, path};
  gate_ctx *g = gate_new(&p);
  long N = (long)G * n1, l1 = gate_len1(g), l2 = gate_len2(g, R), D = 1L << nl;
  vector<u8> x(N * mb + 64), y(N * 32 * nq);
  vector<gk> w(R * J), q1(l1), p2(l2), Z(R * m), va(R * J), L(256), Zo(m), vo(J), yw(N * J), hw(N * J);
  for (auto &b : x) b = rnd();
  for (int i = 0; i < R * J; i++) w[i] = i % J < 2 || i < J || i >= G * J ? rk() : O;
  for (int i = G * m; i < R * m; i++) Z[i] = rk();
  for (int r = G; r < R; r++) gate_eval(g, &Z[r * m], &va[r * J]);
  gate_hash(g, N, x.data(), y.data());
  for (long i = 0; i < N; i++) gate_pack(g, &y[i * 32 * nq], &yw[i * J]);
  gate_hashw(g, N, x.data(), mb, nq, hw.data());
  int ok = !memcmp(yw.data(), hw.data(), 16 * N * J);
  gate_hashw(g, N, x.data(), mb, 1, hw.data());
  for (long i = 0; i < N; i++) ok &= !memcmp(&yw[i * J], &hw[2 * i], 32);
  {
    gk s = O;
    for (int b = 0; b < 256 * nq; b++)
      if (gate_chunk(b) == 5 && y[b / 8] >> (b & 7) & 1) s = s ^ gate_eps(b);
    ok &= s == yw[5];
    vector<gk> z(m), f(J);
    for (int i = 0; i < m; i++) z[i] = {u64(x[i / 8] >> (i & 7) & 1), 0};
    gate_eval(g, z.data(), f.data());
    ok &= !memcmp(f.data(), yw.data(), 16 * J);
  }
  {
    u64 n = gate_grind(g, x.data(), 16, 9), i = 0;
    u8 t[168], o[128];
    memcpy(t, x.data(), mb);
    for (;; i++) {
      memcpy(t + 16, &i, 8);
      gate_hash(g, 1, t, o);
      if (!(((u64 *)o)[12] >> 32 & 511)) break;
    }
    ok &= i == n;
  }
  gk r1 = rk(), r2 = rk();
  double b1 = 1e18, b2 = 1e18, b3 = 1e18;
  for (int i = 0; i < rep; i++) {
    double t = now();
    gate_q1(g, G, x.data(), w.data(), q1.data());
    double u = now();
    gate_fold1(g, G, x.data(), r1, Z.data());
    double s = now();
    gate_p2(g, 1, R, Z.data(), w.data(), p2.data());
    double e = now();
    gate_fold2(g, 1, R, Z.data(), r2, Zo.data());
    gate_eval(g, Zo.data(), vo.data());
    double f = now() - e + s - u;
    if (u - t < b1) b1 = u - t;
    if (e - s < b2) b2 = e - s;
    if (f < b3) b3 = f;
  }
  int z = 1;
  for (long i = D * (n1 - 1) - n1 + 1; i < l1; i++) z &= q1[i] == O;
  for (long i = D * (R - 1) + (1 << k); i < l2; i++) z &= p2[i] == O;
  gk qn = gate_peval(q1.data(), l1, r1) * gate_nod(n1, r1);
  auto S = [&] {
    gk s = qn;
    gate_lag(n1, r1, L.data());
    for (long i = 0; i < N; i++)
      for (int j = 0; j < J; j++) s = s ^ w[i / n1 * J + j] * L[i % n1] * yw[i * J + j];
    for (int i = G * J; i < R * J; i++) s = s ^ w[i] * va[i];
    return s;
  };
  gk dir = O;
  for (int r = 0; r < R; r++) {
    gk f[10];
    gate_eval(g, &Z[r * m], f);
    for (int j = 0; j < J; j++) dir = dir ^ w[r * J + j] * f[j];
  }
  int c1 = S() == dir, c2 = p2[(1 << k) - 1] == dir;
  gate_lagv(k, r2, L.data());
  gk e = O;
  for (int i = 0; i < R * J; i++) e = e ^ L[i / J] * w[i] * vo[i % J];
  int c3 = e == gate_peval(p2.data(), l2, r2);
  y[(N - 1) * 32 * nq + 5] ^= 4;
  gate_pack(g, &y[(N - 1) * 32 * nq], &yw[(N - 1) * J]);
  int f1 = !(S() == p2[(1 << k) - 1]);
  y[(N - 1) * 32 * nq + 5] ^= 4;
  gate_pack(g, &y[(N - 1) * 32 * nq], &yw[(N - 1) * J]);
  int f2 = 1;
  if (A) {
    va[R * J - 1].lo ^= 1;
    f2 = !(S() == p2[(1 << k) - 1]);
  }
  double bp = 1e18, bq = 1e18;
  {
    size_t s = gate_prep_size(g, 1);
    u8 *B = (u8 *)aligned_alloc(64, s * G);
    vector<const void *> bl;
    for (int i = 1; i < G; i++) bl.push_back(B + s * (i - 1));
    vector<gk> q(l1);
    for (int i = 0; i < rep; i++) {
      double t = now();
      gate_prep(g, G - 1, &x[n1 * mb], 1, B);
      double u = now();
      gate_q1_prep(g, G - 1, 1, bl.data(), &w[J], 1, x.data(), w.data(), q.data());
      double e = now();
      if (u - t < bp) bp = u - t;
      if (e - u < bq) bq = e - u;
    }
    c1 &= !memcmp(q.data(), q1.data(), 16 * l1);
    free(B);
  }
  if (rep == 1) {
    vector<gk> w2(R * J), a(l2), b(l2), d(l2);
    for (auto &e : w2) e = rk();
    gate_p2x(g, R, Z.data(), w2.data(), w.data(), a.data(), b.data());
    gate_p2(g, 1, R, Z.data(), w2.data(), d.data());
    c3 &= !memcmp(b.data(), p2.data(), 16 * l2) && !memcmp(a.data(), d.data(), 16 * l2);
    if (R % 2 == 0 && R > 3) {
      int h = R / 2, kk = 0;
      while ((1 << kk) < h) kk++;
      gate_p2(g, 2, h, Z.data(), w.data(), a.data());
      c2 &= a[(1 << kk) - 1] == dir;
    }
  }
  double th = 1e18;
  for (int i = 0; i < 50; i++) {
    double t = now();
    gate_hashw(g, N, x.data(), mb, 1, hw.data());
    t = now() - t;
    if (t < th) th = t;
  }
  printf("nl %d n1 %d G %d R %d path %d: %s (%d%d%d%d%d%d%d) q1 %.1f ms (%.3f a gate) p2 %.1f ms (%.2f a row) rest "
         "%.1f total %.1f ms (%.3f a gate) hashw %.1f ns prep %.1f q1_prep(one group unprepared) %.1f\n",
         nl, n1, G, R, path, ok & z & c1 & c2 & c3 & f1 & f2 ? "PASS" : "FAIL", ok, z, c1, c2, c3, f1, f2, b1, b1 / N,
         b2, b2 / (R - 1), b3, b1 + b2 + b3, (b1 + b2 + b3) / N, th * 1e6 / N, bp, bq);
  gate_free(g);
  return !(ok & z & c1 & c2 & c3 & f1 & f2);
}
