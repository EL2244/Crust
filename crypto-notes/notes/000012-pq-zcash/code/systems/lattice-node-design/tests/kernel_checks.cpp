// The field is checked against GMP, and the kernels against naive loops. The exit code is the number of failed checks.
#include "mask_kernels.h"
#include <gmpxx.h>
#include <algorithm>
#include <random>
std::mt19937_64 rg(7);
F rf() {
  static u64 c = 0;
  return hashF("t", c++) * hashF("s", 1);
}
bool digits(const int16_t* z, int8_t* a, int8_t* b, u64& nu);
void cells(int8_t* c, const F* e, int n);
void gram32(const Col* c, int k, double* re, double* im);
double corr64(const int16_t* y, const int32_t* z, i64* ryz, i64* rzz);
int bad = 0;
#define CK(n, x)                              \
  {                                           \
    bool o_ = (x);                            \
    if (!o_) bad++;                           \
    printf("%s %s\n", n, o_ ? "ok" : "FAIL"); \
  }
mpz_class Z(const F& a) {
  mpz_class z;
  mpz_import(z.get_mpz_t(), 4, -1, 8, 0, 0, a.l);
  return z;
}
F sm[256];
inline F cf(int s) { return sm[s + 128]; }
F ev(const F* c, int n, F x) {
  F r = F0;
  for (int i = n - 1; i >= 0; i--) r = r * x + c[i];
  return r;
}
int main() {
  keygen();
  for (int i = 0; i < 256; i++) sm[i] = fi(i - 128);
  {
    F pp = {{P0, P1, 0, P3}};
    mpz_class p = Z(pp), R = mpz_class(1) << 256;
    bool ok = Z(F1) == R % p && Z(R2) == R * R % p;
    F m1 = -raw(1);
    Acc s;
    F t = F0;
    for (int i = 0; i < 20000; i++) {
      F a = i % 7 ? rf() : m1, b = i % 5 ? rf() : m1;
      if (i % 11 == 0) a = F0;
      F c = a * b;
      ok &= (Z(c) * R - Z(a) * Z(b)) % p == 0 && Z(c) < p && sqr(a) == a * a && Z(a + b) == (Z(a) + Z(b)) % p &&
            (a - b) + b == a;
      s.mac(a, b);
      t += c;
    }
    ok &= s.red() == t;
    Acc u;
    for (int i = 0; i < 300000; i++) u.mac(m1, m1);
    ok &= u.red() == m1 * m1 * fu(300000);
    CK("field", ok);
  }
  const int K = 28;
  int8_t* cs = al<int8_t>((size_t)K * NC);
  Col c[K];
  for (int j = 0; j < K; j++) c[j] = cs + (size_t)j * NC;
  for (size_t i = 0; i < (size_t)K * NC; i++) cs[i] = rg();
  for (int i = 0; i < NR; i++)
    for (int u = 0; u < 64; u++) {
      int v = (64 - u) % 64;
      u64 x = KA[i * 64 + v].l[0] >> 31 & 1;
      cs[i * 64 + u] = (x ^ (u > 0)) ? -128 : 127;
    }
  memset(cs + 3 * NC + 1000 * 64, 0, NC - 64000);
  memset(cs + 5 * NC, -128, NC);
  F *U = al<F>(K * 256), *V = al<F>(K * 64), *w = al<F>(NR), *f = al<F>(NR);
  for (int i = 0; i < NR; i++) w[i] = rf();
  w[3] = -raw(1);
  commit(c, K, U);
  {
    bool ok = 1;
    for (int j : {0, 3, 5, K - 1})
      for (int rho = 0; rho < KAP; rho++) {
        Acc a[64];
        for (int i = 0; i < NR; i++) {
          F x[64], y[64];
          for (int u = 0; u < 64; u++) {
            x[u] = KA[(rho * NR + i) * 64 + u];
            y[u] = cf(c[j][i * 64 + u]);
          }
          ntt64(x);
          ntt64(y);
          for (int u = 0; u < 64; u++) a[u].mac(x[u], y[u]);
        }
        for (int u = 0; u < 64; u++) ok &= a[u].red() == U[j * 256 + rho * 64 + u];
      }
    F u2[512];
    commit(c + 3, 1, u2);
    ok &= !memcmp(u2, U + 768, 8192);
    commit(c + 4, 2, u2);
    ok &= !memcmp(u2, U + 1024, 16384);
    CK("commit", ok);
    CK("commit, columns shaped against the key are redone", commit_redone > 0);
    ok = commit_check(c, K, U) && commit_check(c + 1, 5, U + 256);
    U[700] += F1;
    ok &= !commit_check(c, K, U);
    CK("check", ok);
    for (int i = 0; i < NC; i++) cs[i] = rg(), cs[5 * NC + i] = rg();
    int redone = commit_redone;
    commit(c, K, U);
    CK("commit, random columns are not redone", commit_redone == redone);
  }
  {
    F a[64], b[64], o[64];
    for (int u = 0; u < 64; u++) {
      a[u] = rf();
      b[u] = rf();
      o[u] = F0;
    }
    for (int x = 0; x < 64; x++)
      for (int y = 0; y < 64; y++)
        if (x + y < 64) o[x + y] += a[x] * b[y];
        else o[x + y - 64] -= a[x] * b[y];
    ntt64(a);
    ntt64(b);
    ntt64(o);
    F x[64] = {F0, F1};  // the slots of X are the 64 roots of X^64 + 1
    ntt64(x);
    bool ok = 1;
    for (int u = 0; u < 64; u++) {
      ok &= fpow(x[u], 64) == -F1;
      for (int v = 0; v < u; v++) ok &= x[u] != x[v];
    }
    for (int u = 0; u < 64; u++) ok &= o[u] == a[u] * b[u];
    CK("ntt", ok);
  }
  {
    F T[64], N[64];
    bool ok = 1;
    for (int m = 0; m < 3; m++) {
      int cnt = m ? 256 : 512, r0 = m == 2 ? 1024 : 0;
      F* el = w;
      F al1[512];
      if (m == 1) {
        for (int i = 0; i < 512; i++) memset(&al1[i], 255, 32);
        el = al1;
        cnt = 512;
      }
      prehash(el, cnt, r0, T);
      for (int j = 0; j < 64; j++) N[j] = F0;
      for (int e = 0; e < cnt; e++)
        for (int q = 0; q < 4; q++)
          for (int u = 0; u < 64; u++)
            if (el[e].l[q] >> u & 1)
              for (int a = 0; a < 32; a++) N[a + u % 32] += KB[(r0 + 4 * e + q) * 64 + (u & 32) + a];
      ok &= !memcmp(T, N, 2048);
    }
    CK("prehash", ok);
  }
  {
    int8_t ch[K * 64];
    for (auto& x : ch) x = rg() % 5 - 2;
    int32_t* z = al<int32_t>(NC);
    fold(c, K, ch, z);
    bool ok = 1;
    for (int i = 0; i < NR; i++) {
      int o[64] = {0};
      for (int j = 0; j < K; j++)
        for (int a = 0; a < 64; a++)
          for (int u = 0; u < 64; u++) {
            int x = ch[j * 64 + a] * c[j][i * 64 + u];
            if (a + u < 64) o[a + u] += x;
            else o[a + u - 64] -= x;
          }
      ok &= !memcmp(o, z + i * 64, 256);
    }
    CK("fold", ok);
  }
  {
    evalV(c, K, w, V);
    bool ok = 1;
    for (int j : {0, 3, 5, K - 1})
      for (int u = 0; u < 64; u++) {
        Acc a;
        for (int i = 0; i < NR; i++) a.mac(w[i], cf(c[j][i * 64 + u]));
        ok &= a.red() == V[j * 64 + u];
      }
    CK("evalV", ok);
  }
  int16_t* z = al<int16_t>(2 * NC);
  F* zf = al<F>(2 * NC);
  for (int m = 0; m < 3; m++) {  // extreme, random, and with zeros that the kernels skip
    for (int i = 0; i < 2 * NC; i++) {
      z[i] = !m ? -32768 : m == 2 && (i & 128 || i >= NC || i >> 13 == 3) ? 0 : rg();
      zf[i] = fi(z[i]);
    }
    u64 ze[DD];
    for (auto& x : ze) x = m ? rg() : ~0ULL;
    static i64 y[NR + 8];
    shortness(z, ze, y);
    F th = rf(), zt[64], sg[2] = {fpow(th, 4), fpow(th, 9)};
    for (int t = 0; t < 64; t++) {
      F a = F0;
      for (int j = DD - 1; j >= 0; j--) {
        a = a * sg[t >> 5];
        if (ze[j] >> t & 1) a += F1;
      }
      zt[t] = a;
    }
    F s = F0, yy = F0;
    for (int R = 0; R < 1024; R++) s += ev(zf + 256 * R, 256, th) * zt[R & 31] * zt[32 + (R >> 5)];
    for (int j = NR - 1; j >= 0; j--) yy = yy * th + fi(y[j]);
    CK("shortness", s == yy);
    lanes16(z, w, f);
    bool ok = 1;
    for (int i = 0; i < NR; i++) {
      Acc a;
      for (int u = 0; u < 64; u++) a.mac(w[u], zf[i * 64 + u]);
      ok &= a.red() == f[i];
    }
    CK("lanes16", ok);
    F k2[2] = {rf(), rf()}, rr[LN];
    for (auto& x : rr) x = rf();
    SqSC q;
    q.init(z, k2);
    ok = 1;
    for (int b = 0; b < LN; b++) {
      F c3[3];
      q.round(c3);
      int n = NR >> b;
      F e[3] = {F0, F0, F0};
      for (int I = 0; I < 2; I++) {
        Acc a[3];
        for (int x = 0; x < n; x += 2)
          for (int u = 0; u < 64; u++) {
            F p = zf[I * NC + x * 64 + u], d = zf[I * NC + x * 64 + 64 + u] - p;
            a[0].mac(p, p);
            a[1].mac(p + p, d);
            a[2].mac(d, d);
            zf[I * NC + x * 32 + u] = p + rr[b] * d;
          }
        for (int t = 0; t < 3; t++) e[t] += a[t].red() * k2[I];
      }
      ok &= !memcmp(e, c3, 96);
      q.bind(rr[b]);
    }
    CK("SqSC", ok);
  }
  {
    const int nb = 6;
    u64* b = al<u64>(nb * NR);
    const u64* bp[nb];
    for (int j = 0; j < nb; j++) bp[j] = b + j * NR;
    for (int i = 0; i < nb * NR; i++) b[i] = rg();
    for (int i = 0; i < NR; i++) {
      if (i >= 1007) b[4 * NR + i] = 0;
      b[5 * NR + i] &= i < 1216 ? (1ULL << 46) - 1 : 0;
      b[i] = i < 40 ? ~0ULL : b[i];
    }
    lanesb(b, w, f);
    bool ok = 1;
    for (int i = 0; i < NR; i++) {
      F a = F0;
      for (int u = 0; u < 64; u++)
        if (b[i] >> u & 1) a += w[u];
      ok &= a == f[i];
    }
    CK("lanesb", ok);
    F ka[nb], rr[LN], *t = al<F>((size_t)nb * NC), *pw = al<F>(NR);
    for (auto& x : ka) x = rf();
    for (auto& x : rr) x = rf();
    ok = 1;
    for (F tau : {rf(), F0, F1, -F1}) {
      vpow(pw, tau, NR);
      ok &= pw[NR - 1] == fpow(tau, NR - 1);
      for (int i = 0; i < nb * NC; i++) t[i] = b[i / 64] >> (i % 64) & 1 ? F1 : F0;
      BoolSC q;
      q.init(bp, nb, ka, w, tau);
      for (int r = 0; r < LN; r++) {
        F c4[4];
        q.round(c4);
        int n = NR >> r;
        for (int X = 0; X < 4; X++) {
          if (r < 2 && X < 2) {
            ok &= r || ev(c4, 4, fu(X)) == F0;
            if (!r) continue;
          }
          F x = fu(X), s = F0;
          for (int i = 0; i < n; i += 2) {
            F g = F0;
            for (int j = 0; j < nb; j++) {
              Acc a;
              for (int u = 0; u < 64; u++) {
                F p = t[j * NC + i * 64 + u], v = p + x * (t[j * NC + i * 64 + 64 + u] - p);
                a.mac(v * w[u], (v - F1) * w[u]);
              }
              g += a.red() * ka[j];
            }
            s += g * (pw[i] + x * (pw[i + 1] - pw[i]));
          }
          ok &= s == ev(c4, 4, x);
        }
        for (int j = 0; j < nb; j++) vfoldrows(t + j * NC, t + j * NC, 64, n / 2, rr[r]);
        vfold(pw, pw, n / 2, rr[r]);
        q.bind(rr[r]);
      }
    }
    CK("BoolSC", ok);
  }
  {
    bool ok = 1;
    for (int m = 0; m < 3; m++) {
      int lo = m == 2 ? 32 : 0, hi = m == 1 ? 32 : 64;
      lanesB(w, lo, hi, f);
      for (int i = 0; i < NR; i++) {
        F a = F0;
        for (int u = lo; u < hi; u++) a += w[u - lo] * KB[i * 64 + u];
        ok &= a == f[i];
      }
    }
    CK("lanesB", ok);
    rowsB(w, f);
    ok = 1;
    for (int u = 0; u < 64; u++) {
      F a = F0;
      for (int i = 0; i < NR; i++) a += w[i] * KB[i * 64 + u];
      ok &= a == f[u];
    }
    CK("rowsB", ok);
  }
  {
    const int n = 16384;
    F *a = al<F>(2 * n), *b = al<F>(2 * n), *o = al<F>(2 * n), r = rf();
    for (int i = 0; i < 2 * n; i++) {
      a[i] = i % 9 ? rf() : -raw(1);
      b[i] = i % 4 ? rf() : i % 8 ? F0 : -raw(1);
    }
    bool ok = 1;
    for (int m : {1, 3, 8, 21, 1000}) {
      vfold(o, a, m, r);
      for (int i = 0; i < m; i++) ok &= o[i] == a[2 * i] + r * (a[2 * i + 1] - a[2 * i]);
      memcpy(o, a, 2 * m * 32);
      vfold(o, o, m, r);
      for (int i = 0; i < m; i++) ok &= o[i] == a[2 * i] + r * (a[2 * i + 1] - a[2 * i]);
      vmul(o, a, b, m);
      for (int i = 0; i < m; i++) ok &= o[i] == a[i] * b[i];
      vscale(o, a, r, m);
      for (int i = 0; i < m; i++) ok &= o[i] == a[i] * r;
      vaxpy(o, a, b, r, m);
      for (int i = 0; i < m; i++) ok &= o[i] == a[i] + b[i] * r;
      F s = F0, s0 = F0, s2 = F0, w0 = F0, w2 = F0, s5 = F0, c0, c2, c6[6];
      for (int i = 0; i < m; i++) {
        s += a[i] * b[i];
        F x = a[2 * i] * b[2 * i], y = (a[2 * i + 1] - a[2 * i]) * (b[2 * i + 1] - b[2 * i]);
        s0 += x;
        s2 += y;
        w0 += x * w[i];
        w2 += y * w[i];
        s5 += w[i] * fpow(a[2 * i] + r * (a[2 * i + 1] - a[2 * i]), 5);
      }
      ok &= s == vdot(a, b, m);
      vpair(a, b, m, &c0, &c2, 0);
      ok &= c0 == s0 && c2 == s2;
      vpair(a, b, m, &c0, &c2, w);
      ok &= c0 == w0 && c2 == w2;
      vsbox(a, w, m, c6);
      ok &= ev(c6, 6, r) == s5;
      for (int L : {1, 5, 6, 12, 16}) {
        s0 = s2 = F0;
        memcpy(o, a, 2 * m * L * 32);
        vfoldrows(o, o, L, m, r);
        for (int i = 0; i < m; i++)
          for (int u = 0; u < L; u++) {
            const F *x = a + 2 * i * L + u, *y = b + 2 * i * L + u;
            s0 += x[0] * y[0];
            s2 += (x[L] - x[0]) * (y[L] - y[0]);
            ok &= o[i * L + u] == x[0] + r * (x[L] - x[0]);
          }
        vrows(a, b, L, m, &c0, &c2);
        ok &= c0 == s0 && c2 == s2;
      }
    }
    {
      F s = F0;
      for (int i = 0; i < 2 * n; i++) {
        o[i] = -raw(1);
        s += o[i] * o[i];
      }
      ok &= s == vdot(o, o, 2 * n);
    }
    veq(o, a + 1, 9);
    for (int x = 0; x < 512; x++) {
      F y = F1;
      for (int b = 0; b < 9; b++) y *= x >> b & 1 ? a[1 + b] : F1 - a[1 + b];
      ok &= o[x] == y;
    }
    CK("vec", ok);
  }
  {  // columns of 16 bits: x = low + 256 high, against the byte kernels checked above
    const int k = 5;
    int16_t* x[k];
    int8_t *lo = al<int8_t>(k * NC), *hi = al<int8_t>(k * NC), ch[k * 64];
    Col l[k], h[k];
    bool ok = 1;
    for (int j = 0; j < k; j++) {
      x[j] = al<int16_t>(NC), l[j] = lo + j * NC, h[j] = hi + j * NC;
      int size = j < 2 ? 32639 : j < 4 ? 900 : 30;
      u64 norm = 0, nu;
      for (int i = 0; i < NC; i++) x[j][i] = rg() % (2 * size + 1) - size, norm += x[j][i] * x[j][i];
      ok &= digits(x[j], lo + j * NC, hi + j * NC, nu) && nu == norm;
      for (int i = 0; i < NC; i++) ok &= l[j][i] + 256 * h[j][i] == x[j][i];
    }
    u64 nu;
    int16_t keep = x[0][77];
    x[0][77] = 32640;
    ok &= !digits(x[0], cs, cs + NC, nu);
    x[0][77] = keep;
    CK("digits", ok);
    static F a[k * 256], b[k * 256], u[k * 256], v[k * 256];
    commit(l, k, a), commit(h, k, b), commit16(x, k, u);
    ok = 1;
    for (int i = 0; i < k * 256; i++) ok &= u[i] == a[i] + fu(256) * b[i];
    commitM(h, 2, v, x + 1, 3, u);
    for (int i = 0; i < 512; i++) ok &= v[i] == b[i];
    for (int i = 0; i < 768; i++) ok &= u[i] == a[256 + i] + fu(256) * b[256 + i];
    CK("commit16", ok);
    evalV(l, k, w, a), evalV(h, k, w, b), evalV16(x, k, w, u);
    ok = 1;
    for (int i = 0; i < k * 64; i++) ok &= u[i] == a[i] + fu(256) * b[i];
    CK("evalV16", ok);
    int32_t *p = al<int32_t>(NC), *q = al<int32_t>(NC), *r = al<int32_t>(NC);
    for (auto& y : ch) y = rg() % 5 - 2;
    fold(l, k, ch, p), fold(h, k, ch, q);
    for (int i = 0; i < NC; i++) r[i] = i % 5;
    fold16(x, k, ch, r);
    ok = 1;
    for (int i = 0; i < NC; i++) ok &= r[i] == i % 5 + p[i] + 256 * q[i];
    CK("fold16", ok);
    i64 yz[64], zz[64], s[64] = {}, t[64] = {};
    for (int i = 0; i < NC; i++) p[i] = rg() % 12001 - 6000;
    ok = corr64(x[2], p, yz, zz) < .2;
    for (int i = 0; i < NC; i += 64)
      for (int d = 0; d < 64; d++)
        for (int e = 0; e < 64; e++) {
          i64 y = e >= d ? p[i + e - d] : -p[i + e - d + 64];
          s[d] += x[2][i + e] * y, t[d] += p[i + e] * y;
        }
    CK("corr64", ok && !memcmp(s, yz, 512) && !memcmp(t, zz, 512));
  }
  {
    const int n = 1001;
    static F e[n];
    static int8_t b[32 * n + 64];
    for (int i = 0; i < n; i++) {
      e[i] = rf();
      if (i % 3) e[i].l[i % 3] = i % 2 ? 0x7f7f7f7f7f7f7f7f : 0x7f7f7f7f7f7f7f80;  // carries that run on
    }
    cells(b, e, n);
    bool ok = 1;
    for (int i = 0; i < n; i++) {
      mpz_class s = 0;
      for (int j = 31; j >= 0; j--) s = 256 * s + b[32 * i + j];
      ok &= s == Z(e[i]);
    }
    CK("cells", ok);
  }
  {
    F T[3][64], o[64], *t[3] = {T[0], T[1], T[2]};
    const F* e[3] = {w, w + 300, w + 700};
    int count[3] = {256, 512, 100}, row[3] = {1024, 0, 400};
    prehashN(3, e, count, row, t);
    bool ok = 1;
    for (int i = 0; i < 3; i++) prehash(e[i], count[i], row[i], o), ok &= !memcmp(o, t[i], 2048);
    CK("prehashN", ok);
    F* g[3] = {al<F>(NR), al<F>(NR), al<F>(NR)};
    int lo[3] = {0, 32, 5}, hi[3] = {64, 64, 40};
    lanesBN(3, e, lo, hi, g);
    ok = 1;
    for (int i = 0; i < 3; i++) lanesB(e[i], lo[i], hi[i], f), ok &= !memcmp(f, g[i], 32 * NR);
    CK("lanesBN", ok);
  }
  {
    bool ok = 1;
    static F a[1024], b[1024], o[1024], s[1024];
    for (int n : {64, 128, 1024}) {
      for (int i = 0; i < n; i++) a[i] = rf(), b[i] = rf(), s[i] = F0;
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) s[(i + j) % n] += a[i] * b[j];
      vpmul(o, a, b, n);
      ok &= !memcmp(o, s, 32 * n);
    }
    CK("vpmul", ok);
    ok = 1;
    for (int step : {1, 2, 28, 5})
      for (int add = 0; add < 2; add++) {
        const F* rows[3] = {a, a + 1, b};
        for (int i = 0; i < 32; i++) o[i] = w[i];
        vlin(o, rows, w + 40, 3, 32, step, add);
        for (int i = 0; i < 32; i++) {
          F y = add ? w[i] : F0;
          for (int r = 0; r < 3; r++) y += w[40 + r] * rows[r][i * step];
          ok &= y == o[i];
        }
      }
    CK("vlin", ok);
    memcpy(o, a, 2048), memcpy(s, b, 2048);
    ntt64(o), ntt64T(s);
    CK("ntt64T", vdot(o, b, 64) == vdot(a, s, 64));
  }
  {  // Gram matrices: each embedding X -> exp(i pi (2e + 1) / 64) appears once, up to conjugation
    const int k = 5;
    static double re[32 * 1024], im[32 * 1024], x[k][NR], y[k][NR];
    for (size_t i = 0; i < (size_t)k * NC; i++) cs[i] = rg();
    memset(cs + 2 * NC + NC / 2, 0, NC / 2);
    for (int i = 0; i < NC; i++) cs[4 * NC + i] = cs[i] / 2 + cs[NC + (i + 1) % NC] / 2;
    gram32(c, k, re, im);
    u64 found = 0;
    for (int e = 0; e < 32; e++) {
      for (int j = 0; j < k; j++)
        for (int i = 0; i < NR; i++) {
          x[j][i] = y[j][i] = 0;
          for (int u = 0; u < 64; u++) {
            double angle = M_PI * (u * (2 * e + 1) % 128) / 64;
            x[j][i] += c[j][64 * i + u] * cos(angle), y[j][i] += c[j][64 * i + u] * sin(angle);
          }
        }
      double r[k * k] = {}, m[k * k] = {};
      for (int j = 0; j < k * k; j++)
        for (int i = 0; i < NR; i++) {
          r[j] += x[j / k][i] * x[j % k][i] + y[j / k][i] * y[j % k][i];
          m[j] += x[j / k][i] * y[j % k][i] - y[j / k][i] * x[j % k][i];
        }
      for (int g = 0; g < 32; g++)
        for (int sign : {1, -1}) {
          double error = 0;
          for (int j = 0; j < k * k; j++)
            error = std::max({error, fabs(re[1024 * g + j] - r[j]), fabs(im[1024 * g + j] - sign * m[j])});
          if (error < 1e-5 * 5461 * NC) found |= 1ULL << g;
        }
    }
    CK("gram32", found == (1ULL << 32) - 1);
  }
  printf("%d checks failed\n", bad);
  return bad;
}
