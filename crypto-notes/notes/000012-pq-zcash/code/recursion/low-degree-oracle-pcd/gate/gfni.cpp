// gfni.cpp: AVX-512 + GFNI back end
#include "boolean_round.h"
#include "cube_calls.h"
struct GF {
  R1 *r;
  KR *k;
};
static void sched(int nl, int *s, int &n, int a, int b) {
  n = 0;
  if (nl - a - b >= 3) s[n++] = nl - a - b;
  if (nl - a >= 3) s[n++] = nl - a;
  s[n++] = nl;
}
static V HM[64], HP;
struct XT {
  V m[65];
  u64 k, pad[5], rc[11];
  V s[15];
};
extern "C" void asmX(const u8 *, size_t, u128 *, XT *, size_t);
void *gf_new(int nl, int mb, int dom, int nq, int n1, Pool *p) {
  static int d;
  if (!d) {
    d = 1;
    ker_init();
    fft_init();
    om_init();
    eps_init();
    pk_init();
    r1_init();
    u8 t[64];
    for (int i = 0; i < 64; i++) t[i] = 8 * (i & 7) + (i >> 3);
    HP = _mm512_loadu_si512(t);
    for (int k = 0; k < 4; k++)
      for (int l = 0; l < 4; l++)
        for (int r = 0; r < 4; r++) {
          u64 m[8];
          for (int o = 0; o < 4; o++) {
            int b = (o + r) & 3;
            u8 c[8];
            for (int i = 0; i < 8; i++) c[i] = EPS[64 * l + 8 * b + i] >> (8 * (4 * k + o));
            m[o] = m[o + 4] = mcols(c);
          }
          HM[16 * k + 4 * l + r] = _mm512_loadu_si512(m);
        }
  }
  GF *g = new GF{new R1(nl, mb, dom, nq, n1, p), new KR(nl, mb, dom, nq, p)};
  sched(nl, g->k->sch, g->k->ns, 3, 3);
  g->r->ip = g->k->ip = p->T < 5;
  g->r->hb = 5;
  g->r->dc = p->T > 7 ? 3 : 0;
  return g;
}
void gf_p1(void *g, long G, const u8 *x, const u128 *w, u128 *p, void *po, int nqg, long Gp, const void *const *pb,
           const u128 *wp, int quo) {
  ((GF *)g)->r->quo = quo;
  ((GF *)g)->r->run(G, x, w, p, (V *)po, nqg, Gp, (const V *const *)pb, wp);
}
size_t gf_bsz(void *g, int n) { return 64 * ((GF *)g)->r->bsz(n); }
void gf_p2(void *g, long G, int R, const u128 *Z, int nw, const u128 *const *w, u128 *const *v) {
  KR *k = ((GF *)g)->k;
  int s[6], n = k->ns, l = 0, J = 2 * k->nq;
  memcpy(s, k->sch, 24);
  while ((1 << l) < R) l++;
  if (l > 5 && s[0] >= l - 2)
    for (int i = 0; i < n - 1; i++) k->sch[i] -= l - 5;
  alignas(64) static u128 W[2][256 * 12];
  k->nw = nw;
  for (long g = 0; g < G; g++) {
    memset(W, 0, sizeof W);
    for (int e = 0; e < nw; e++) {
      k->Wc_[e] = W[e];
      k->v_[e] = v[e];
      k->Wn[e] = w[e] + g * R * J;
      for (int r = 0; r < R; r++) memcpy(W[e] + 12 * r, k->Wn[e] + r * J, 16 * J);
      for (int j = 0; j < J; j++) kfft(W[e] + j, 12, l, 0, 1);
    }
    k->run(R, Z + g * R * 8 * k->mb, 0);
  }
  memcpy(k->sch, s, 24);
  for (int e = 0; e < nw; e++) kfft(v[e], 1, l, 0, 1), k->interp(v[e], R, 1 << l);
}
void gf_hashw(int nl, int mb, int dom, size_t n, const u8 *x, size_t xs, int nq, u128 *v) {
  size_t i = 0;
  if (nl == 11 && nq == 1 && mb >= 128 && n >= 8) {
    static thread_local XT t;
    static thread_local int key;
    if (key != 256 * mb + dom) {
      key = 256 * mb + dom;
      memcpy(t.m, HM, 4096);
      t.m[64] = HP;
      t.k = (1ULL << (mb - 128)) - 1;
      memset(t.pad, 0, 40);
      ((u8 *)t.pad)[mb - 128] = dom;
      ((u8 *)t.pad)[39] ^= 0x80;
      memcpy(t.rc, RC24 + 12, 88);
    }
    asmX(x, xs, v, &t, n / 8);
    i = n & ~7ULL;
  }
  for (; i < n; i += 8) {
    V A[25];
    int c = n - i < 8 ? n - i : 8;
    h8(A, x + i * xs, xs, c, mb, dom, nl, 4 * nq);
    for (int q = 0; q < nq; q++) {
      V a[4];
      UN for (int l = 0; l < 4; l++) {
        V y = _mm512_permutexvar_epi8(HP, A[4 * q + l]), r1 = _mm512_permutex_epi64(y, 0x39),
          r2 = _mm512_permutex_epi64(y, 0x4e), r3 = _mm512_permutex_epi64(y, 0x93);
        UN for (int k = 0; k < 4; k++) {
          const V *m = HM + 16 * k + 4 * l;
          V t = l ? x3(a[k], AF(y, m[0]), AF(r1, m[1])) : vx(AF(y, m[0]), AF(r1, m[1]));
          a[k] = x3(t, AF(r2, m[2]), AF(r3, m[3]));
        }
      }
      UN for (int k = 0; k < 4; k++)
        a[k] = _mm512_permutexvar_epi8(HP, a[k]); // qword c: dword j = bytes 4k.. of word j of call c
      V s0 = _mm512_unpacklo_epi32(a[0], a[1]), s1 = _mm512_unpackhi_epi32(a[0], a[1]),
        s2 = _mm512_unpacklo_epi32(a[2], a[3]), s3 = _mm512_unpackhi_epi32(a[2], a[3]);
      V e0 = _mm512_unpacklo_epi64(s0, s2), e1 = _mm512_unpackhi_epi64(s0, s2), o0 = _mm512_unpacklo_epi64(s1, s3),
        o1 = _mm512_unpackhi_epi64(s1, s3); // 128-lane u: call 2u (e), 2u+1 (o)
      V p0 = _mm512_shuffle_i64x2(e0, e1, 0x88), p1 = _mm512_shuffle_i64x2(e0, e1, 0xdd),
        p2 = _mm512_shuffle_i64x2(o0, o1, 0x88), p3 = _mm512_shuffle_i64x2(o0, o1, 0xdd);
      V z[4] = {_mm512_shuffle_i64x2(p0, p2, 0x88), _mm512_shuffle_i64x2(p1, p3, 0x88),
                _mm512_shuffle_i64x2(p0, p2, 0xdd), _mm512_shuffle_i64x2(p1, p3, 0xdd)};
      if (nq == 1 && c == 8) {
        UN for (int u = 0; u < 4; u++)
          _mm512_storeu_si512(v + 2 * i + 4 * u, z[u]);
      } else
        for (int u = 0; u < c; u++) memcpy(v + 2 * nq * (i + u) + 2 * q, (u8 *)z + 32 * u, 32);
    }
  }
}
