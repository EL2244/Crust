// prover.cpp: prover of the commit-first proof.
// With -DHOOKS it also supports the test cheats.
extern "C" {
#include "field.h"
}
#include "field8.h"
#include <x86intrin.h>
#include "layout.h"
#include <algorithm>
#include "oracle_calls.h"
#include "kernels.h"
#include <omp.h>
#include "codec.h"
extern "C" void b3(void *, size_t, const void *, size_t);
#define SS static __attribute__((section("wz,\"aw\",@nobits#"))) // cleared after every proof
extern u8 __start_wz[], __stop_wz[];
// AR_: start and end of each memory region that is cleared after a proof.
// Entry 0 is the wz section, and entries 1 to 15 are arenas. na_: the number of arenas mapped so far.
static u8 *AR_[16][2] = {__start_wz, __stop_wz};
static int na_, try_, why_;
// Bump allocator of zero memory. It rounds n up to whole pages plus 192 bytes.
// When the current region is full, it maps a new one of at least 256 MB, aligned to 2 MB.
static void *arena(size_t n) {
  static u8 *p, *e;
  n = (n + 4095 & ~4095) + 192;
  if (p + n > e || !p) {
    size_t m = std::max(n, (size_t)256 << 20);
    p = (u8 *)mmap(0, m + (2 << 20), 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    p += -(u64)p & (2 << 20) - 1;
    e = p + m;
    if (++na_ > 15) abort();
    AR_[na_][0] = p;
    if (getenv("HUGE")) madvise(p, m, MADV_HUGEPAGE);
  }
  return (AR_[na_][1] = p += n) - n;
} // zero pages, touched on first use
#define big arena
#define finv fqi
#define fsn fqn
// Proof of work: finds the least nonce below a limit for which the call on x leaves g ground bits zero.
// For g above 63, the nonce must also pass the position test upok. Adds the nonce to the tag word x[TL],
// writes the call's output to y, and returns whether a nonce was found.
static int grind(u64 *x, int g, u64 *y) {
  ON n(x);
  u32 e = g > 63 ? 0xfff00000 : 32 << g, b = e, nx = 0; // least nonce; blocks of 4,096 go to all threads
#pragma omp parallel if (g > 14)
  for (u32 a; (a = __atomic_fetch_add(&nx, 4096, 0)) < __atomic_load_n(&b, 0);)
    for (u64 c = a, o[25];
#ifdef PORT
         (c = n.find(c, a + 4096, (1 << g % 64) - 1)) < a + 4096; c++)
      if (g < 64 || (n.pos(c, o, tq), upok(o))) {
#else
         (c = g < 64 ? n.find(c, a + 4096, (1 << g) - 1)
                     : n.findq(c, a + 4096, (1 << g % 64) - 1, tq, (1 << dd + tb_) - 1, mt << dd, upok)) < a + 4096;) {
#endif
#pragma omp critical
        if (c < b) __atomic_store_n(&b, c, 0);
        break;
      }
  x[TL] += b;
  kf(x, y);
  return b < e;
}
// st: the transcript state (a cv of four words). stp: the number of the next step.
// CO: the 25-word output of the last transcript call; CI(i) reads challenge i from its words 4 onward.
// MS: 256 words for each call of the block circuit. TR[h]: the tree nodes at height h.
// wp: the write position in the proof record.
static u64 st[4], *MS, *MP, *TR[24], CO[25];
static int stp, ng, EO, NP_;
static u8 *wp;
// v: the value of V's running claim, updated by each round.
SS F v;
// TB: the operands of the adder constraints, in chunks (see TBL).
// WT: the words of the calls, in groups of 512 calls. BUF: 16,640 vectors of scratch for each thread.
static V *TB, *WT, *GP, *BUF;
static E *GAM;
#ifdef HOOKS
static int cheat, nof,
    XF = getenv("X") ? atoi(getenv("X"))
                     : 0; // cheats are named in tests/run.sh; X: the error is hidden in h (1), G (2), T (4), the second
                          // h (8), the inverse (16); nof: the rows of the file are not tested, only the cells
#else
enum { cheat, nof = 0, XF = 0 };
#endif
// ch1, ch2: where a test cheat strikes: half-round and addition (cheat 1), or word and bit (cheat 2).
static int ch1, ch2;
#define CI(i) (*(F *)(CO + 4 + 2 * (i)))
// One transcript step. It absorbs nb bytes of m in calls of kind 1, followed by lag empty calls.
// If out is set, m is also copied into the record. If g is nonzero, the last call is ground by g bits
// and its nonce is recorded. Returns 0 when no nonce is found.
static int step(const void *m, int nb, int g, int out, int lag = 0) {
  int n = (nb + 7) / 8, k = nblk(n) + lag;
  u64 x[25] __attribute__((aligned(64)));
  if (out) {
    memmove(wp, m, nb);
    m = wp;
    wp += nb;
  }
  for (int j = 0; j < k; j++) {
    memcpy(x, st, 32);
    memset(x + 4, 0, 168);
    memcpy(x + 4, (u8 *)m + 8 * ML * j, std::max(0, std::min(8 * ML, nb - 8 * ML * j)));
    x[TL] = TAG(1, stp++);
    if (g && j == k - 1) {
      if (cheat == 16 && g == gz())
        kf(x, CO);
      else if (!grind(x, g, CO))
        return 0;
      memcpy(wp, x + TL, 4);
      wp += 4;
    } else
      kf(x, CO);
    memcpy(st, CO, 32);
  }
  return 1;
}
#define ST(m, n, g)                                                                                                    \
  if (!step(m, n, g, 1)) return 0
// halving on (A; B), lo part h, hi part n; A by x, B by 1/x
static int rH(F *A, F *B, long h, long n, F &x, F &xi) {
  F c[2] = {fdot(A, B + h, n), fdot(A + h, B, n)};
  ST(c, 32, gb(2));
  x = CI(0);
  if (fz(x)) return 0;
  xi = finv(x);
  v ^= fm(xi, c[0]) ^ fm(x, c[1]);
  axpy(A, x, A + h, n);
  axpy(B, xi, B + h, n);
  return 1;
}
// Runs b rounds H on index bits of unit u, starting from the top bit.
// Stores each round's challenge x and its inverse in x[] and xi[].
static int rR(F *A, F *B, long u, int b, long n, F *x, F *xi) {
  while (b) {
    long h = u << --b;
    if (!rH(A, B, h, n - h, *x++, *xi++)) return 0;
    n = h;
  }
  return 1;
} // b index bits of unit u, n entries filled
// Tensor product of (1, x_b) over k challenges, the page's x(.).
// o[i] is the product of the challenges that the bits of i select.
static void mono(F *o, const F *x, int k) {
  o[0] = F1;
  for (int b = 0; b < k; b++) memset(o + (1 << b), 0, 16 << b), axpy(o + (1 << b), x[k - 1 - b], o, 1 << b);
} // x[0] on the top bit
AI void bit8(V *a, V w, const u64 *M) {
  V x = AF(IDT, PB(w));
  U_ for (int o = 0; o < 16; o++)
    a[o] ^= AF(x, _mm512_set1_epi64(M[o]));
}
AI void m8r(u64 *M, const F *g) {
  V a = VL(g + 4), b = VL(g);
  F c[8];
  VS(c, _mm512_shuffle_i64x2(a, a, 0x1b));
  VS(c + 4, _mm512_shuffle_i64x2(b, b, 0x1b));
  m8(c, (V *)M, (V *)M + 1);
} // a[o] byte z += byte o of sum_i g_i (bit z of word i)
AI void pl2e(E *o, V *a) {
  t8(a);
  t8(a + 8);
  U_ for (int i = 0; i < 8; i++)
    o[i] = {PB(a[i]), PB(a[8 + i])};
}
template <int n> AI E apl(const u64 *x, const V *M) {
  V l = ZE, h = ZE;
  U_ for (int y = 0; y < n; y += 2) {
    V a = _mm512_set1_epi64(x[y]), b = _mm512_set1_epi64(x[y + 1]);
    l = vx3(l, AF(a, M[2 * y]), AF(b, M[2 * y + 2]));
    h = vx3(h, AF(a, M[2 * y + 1]), AF(b, M[2 * y + 3]));
  }
  return {PB(l), PB(h)};
} // F2-linear map of n byte planes
#define TBL(t, o, q)                                                                                                   \
  (TB + ((4L * (o) + (q) / 44) * 12352 + (t) * 64 + (q) % 44)) // chunk q of table t, four groups of 44
#define S32(x) _mm512_set1_epi32(x)
#define S64(x) _mm512_set1_epi64(x)
#define SHR(a, b) _mm512_shrdi_epi64(a, b, 32)
// Computes the block circuit on eight lanes of calls I = 64(8 eo + e) + i. Calls outside the blocks read 0.
// Stores the carry words in MS and WT, the operands of each adder and check constraint in TB,
// and the outputs and products in MS and WT.
static int trace(int eo, int i) {
  long of[8];
  int mk = 0;
  for (int e = 0; e < 8; e++) {
    int I = 64 * (8 * eo + e) + i;
    mk |= (I >= Z0 && I < Z0 + NB) << e;
    of[e] = 256L * I;
  }
  V ix = VL(of), w[75], *W = WT + (long)eo * NWD * 65 + i;
  auto ab = [&](int q, V a, V b) {
    V *p = TBL(0, eo, q) + 193 * i;
    *p = PB(a);
    p[64] = PB(b);
  };
  // Gather the call's words, from IO0 to 70, out of MS.
  for (int j = IO0; j < 71; j++) w[j] = _mm512_mask_i64gather_epi64(ZE, mk, ix, MS + j, 8);
  // Initial state: the key, the IV times bit 56 of F, the counter, and bytes 0 and 4 of F.
  V lf = w[JLF], one = _mm512_srai_epi64(_mm512_slli_epi64(lf, 7), 63), a[2] = {w[JK], w[JK + 1]},
    b[2] = {w[JK + 2], w[JK + 3]},
    c[2] = {one & S64(IV4[0] | (u64)IV4[1] << 32), one & S64(IV4[2] | (u64)IV4[3] << 32)},
    d[2] = {w[JT], lf & S64(0xff000000ff)}, t;
  // The 14 half-rounds. Each addition ad records its carries and the operands of its adder constraints.
  for (int hr = 0; hr < 14; hr++) {
    if (hr & 1)
      t = SHR(b[0], b[1]), b[1] = SHR(b[1], b[0]), b[0] = t, std::swap(c[0], c[1]), t = SHR(d[1], d[0]),
      d[1] = SHR(d[0], d[1]), d[0] = t;
    for (int k = 0; k < 2; k++) {
      const u8 *s = SC[hr / 2] + 8 * (hr & 1) + 4 * k;
      auto pr = [&](int u, int z) {
        V p = w[JM + u / 2], q = w[JM + z / 2];
        return _mm512_mask_blend_epi32(0xaaaa, u & 1 ? _mm512_srli_epi64(p, 32) : p,
                                       z & 1 ? q : _mm512_slli_epi64(q, 32));
      };
      auto ad = [&](int j, V p, V r) {
        V o = _mm512_add_epi32(p, r);
        if (cheat == 1 && hr == ch1 && j == ch2 && i == 7 && !k) o ^= S64(1 << hr) & one;
        V q = vx3(o, p, r);
        j = 12 * hr + k + 2 * j;
        ab(j, (p ^ q) & S32(0x7fffffff), (r ^ q) & S32(0x7fffffff));
        W[(CW0 + j) * 65] = PB(q);
        _mm512_mask_i64scatter_epi64(MS + 80 + j, mk, ix, q, 8);
        return o;
      };
      a[k] = ad(1, ad(0, a[k], b[k]), pr(s[0], s[2]));
      d[k] = _mm512_ror_epi32(d[k] ^ a[k], 16);
      c[k] = ad(2, c[k], d[k]);
      b[k] = _mm512_ror_epi32(b[k] ^ c[k], 12);
      a[k] = ad(4, ad(3, a[k], b[k]), pr(s[1], s[3]));
      d[k] = _mm512_ror_epi32(d[k] ^ a[k], 8);
      c[k] = ad(5, c[k], d[k]);
      b[k] = _mm512_ror_epi32(b[k] ^ c[k], 7);
    }
    if (hr & 1)
      t = SHR(b[1], b[0]), b[1] = SHR(b[0], b[1]), b[0] = t, std::swap(c[0], c[1]), t = SHR(d[0], d[1]),
      d[1] = SHR(d[1], d[0]), d[0] = t;
  }
  // Outputs o_w = v_w + v_{4+w}, and the products F_63 (K_w + v_{4+w}) at positions 168 + u.
  V hi[4] = {c[0], c[1], d[0], d[1]};
  w[JOUT] = a[0] ^ c[0];
  w[JOUT + 1] = a[1] ^ c[1];
  w[JOUT + 2] = b[0] ^ d[0];
  w[JOUT + 3] = b[1] ^ d[1];
  if (cheat == 2 && i == 7 && ch1 < 4) w[JOUT + ch1] ^= S64(1ull << ch2) & one;
  for (int u = 0; u < 4; u++) t = _mm512_srai_epi64(lf, 63), ab(168 + u, t, hi[u] ^= w[JK + u]), w[71 + u] = t & hi[u];
  // The extra 64-bit addition X + Y, with carry words c and c', and the AND, for check positions 172 and 173.
  {
    V x = w[JX], y = w[JY], s = _mm512_add_epi64(_mm512_add_epi64(x, y), _mm512_srli_epi64(w[JCO], 1) & S64(1)),
      q = vx3(s, x, y);
    w[JC] = q;
    w[JCO] = w[JCO] & S64(2) | _mm512_srli_epi64(x & y | (x | y) & ~s, 63);
    w[JAND] = x & y;
    if (cheat == 2 && i == 7 && ch1 > 3) w[JC + ch1 - 4] ^= S64(1ull << ch2) & one;
    ab(172, x ^ q, y ^ q);
    ab(173, x, y);
  }
  // Store all words in WT, and those from JOUT on (outputs, check words, products) also in MS.
  for (int j = IO0; j < 75; j++) {
    W[j * 65] = PB(w[j]);
    if (j >= JOUT) _mm512_mask_i64scatter_epi64(MS + j, mk, ix, w[j], 8);
  }
  return 0;
}
// TR holds tree nodes from height SL0 upward. Lower nodes are recomputed when a column is opened.
enum { SL0 = 6 };
static u64 GB_[32][16];
static int KE; // the number of coefficient rows
// Sets M to multiplication by t in F. It sums GB_ over the set bits of t's low 32-bit coordinate (via CWI).
static void gmx(V *M, F t) {
  u32 c = lm_ap(&CWI, t)[0];
  V a = ZE, b = ZE;
  for (; c; c &= c - 1) a ^= VL(GB_[__builtin_ctz(c)]), b ^= VL(GB_[__builtin_ctz(c)] + 8);
  M[0] = _mm512_shuffle_i64x2(a, a, 0x44);
  M[1] = _mm512_shuffle_i64x2(a, a, 0xee);
  M[2] = _mm512_shuffle_i64x2(b, b, 0x44);
  M[3] = _mm512_shuffle_i64x2(b, b, 0xee);
}
// o = a + M b on n words, with the matrices from gmx. If bf is set, b also becomes b + o (a butterfly).
template <int bf> AI void gax(u64 *o, const u64 *a, u64 *b, long n, const V *M) {
  for (long i = 0; i < n; i += 8) {
    __mmask8 k = n - i < 8 ? 15 : 255;
    V x = _mm512_maskz_loadu_epi64(k, b + i),
      y = vx3(vx3(_mm512_maskz_loadu_epi64(k, a + i), AF(x, M[0]), AF(_mm512_permutex_epi64(x, 0x39), M[1])),
              AF(_mm512_permutex_epi64(x, 0x4e), M[2]), AF(_mm512_permutex_epi64(x, 0x93), M[3]));
    _mm512_mask_storeu_epi64(o + i, k, y);
    if (bf) _mm512_mask_storeu_epi64(b + i, k, x ^ y);
  }
}
// Re-centres the KE coefficient rows in a, each of MW words, at offset d.
// In each of mm layers, row i gains om(d >> j) times row i + 2^j.
static void shift(u64 *a, u32 d) {
  for (int j = 0; j < mm; j++) {
    V M[4];
    gmx(M, om(d >> j));
    for (int i = 0; i + (1 << j) < KE; i += 2 << j)
      gax<0>(a + (long)i * MW, a + (long)i * MW, a + (long)(i + (1 << j)) * MW,
             (long)std::min(1 << j, KE - i - (1 << j)) * MW, M);
  }
}
// Z4: four zero vectors, used to pad short blocks.
static V Z4[4];
AI void nd8(V *o, const V *a, V tg) { obl(a, a + 4, Z4, Z4, Z4, tg, o); }
// Computes the eight tree nodes b..b+7 at height h. Each is a call of kind 3 on two 4-word children from a.
static void ndt(u64 *o, const u64 *a, int h, u32 b) {
  V x[8];
  for (int c = 0; c < 8; c++) x[c] = VL(a + 8 * c);
  t8(x);
  nd8(x, x, S64(TAG(3, h + tid, b)) + _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7));
  t8(x);
  for (int c = 0; c < 8; c++) memcpy(o + 4 * c, x + c, 32);
}
#include "oracle_commit.h"
// MT_: for each thread, a copy of the coefficient rows shifted to its current part, and that copy in order of use.
static u64 *MT_;
// Commits to the first table, unless comb() has done so.
// For each group of 4,096 positions, it evaluates the rows from MP, hashes each column in chains of kind ckd,
// and builds the trees up to height 9. The levels above are then built across groups.
static void commit() {
  int nG = comb() ? 0 : npts / 4096;
  vector<u32> cur(omp_get_max_threads(), ~0u);
  int nc = KE > 2048 ? KE + 511 & ~511 : std::max(KE + 63 & ~63, 512);
  V ln = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);
#pragma omp parallel for schedule(dynamic, npts >> 20 ? 16 : 4)
  for (int G = 0; G < nG; G++) {
    int th = omp_get_thread_num();
    V *B0 = BUF + 16640L * th, (*cv)[4] = (V(*)[4])(B0 + 12352);
    u64 *Ms = MT_ + 2L * MW * th * nc, *Mt = Ms + MW * nc;
    // Shift this thread's copy of the rows to part G/16, and reorder it in the order of use.
    if (cur[th] != G / 16) {
      if (cur[th] == ~0u) memcpy(Ms, MP, 8L * MW * nc), cur[th] = 0;
      if (cur[th] != G / 16) shift(Ms, (cur[th] ^ G / 16) << 16);
      cur[th] = G / 16;
      F *o = (F *)Mt;
      for (int w0 = 0, nw; nw = std::min(w0 ? (int)ML : TL, MW - w0); w0 += nw)
        for (int i = 0; i < 64; i++)
          for (int w = w0; w < w0 + nw; w += 2)
            for (int c = i; c < nc; c += 64) *o++ = *(F *)(Ms + (long)c * MW + w);
    } // in the order of use
    // Matrices of the transform's constants for this group.
    V Mb[9][4], Mh[8][4], Mu[8][2];
    for (int j = 0; j < 8; j++) {
      int lv = j < 1 ? 3 : j < 2 ? 2 : j < 4;
      u64 o[4];
      mtx(o, (8 * (G & 15) >> lv) + 2 * (j < 2 ? 0 : j < 4 ? j - 2 : j - 4));
      Mu[j][0] = S64(o[0]);
      Mu[j][1] = S64(o[1]);
    }
    for (int c = 0; c < 8; c++) {
      int b = 512 * (8 * (G & 15) + c);
      u64 o[4];
      for (int k = 0; k < 16; k++) {
        F z = F1;
        for (int j = 0; j < 3; j++)
          if (k >> j & 1) z = fm(z, WF[b >> 9 + j]);
        mtx(o, k < 9 ? b >> k : un16(z));
        for (int i = 0; i < 4; i++) ((u64 *)(k < 9 ? Mb[k] + i : Mh[k - 8] + i))[c] = o[i];
      }
    }
    V m6[7][4];
    for (int j = 0; j < 28; j++) {
      int q = j / 4, lv = q < 1 ? 2 : q < 3;
      m6[q][j % 4] = Mb[6 + lv][j % 4] ^ S64(MT[2 * (q < 1 ? 0 : q < 3 ? q - 1 : q - 3)][j % 4]);
    }
    V tg = _mm512_slli_epi64(S64(8 * G) + ln, 9);
    // Evaluate the rows at the group's points one chunk of words at a time (20 words, then 16),
    // and hash each column's chunk into the chaining values cv.
    for (int j = 0, w0 = 0; w0 < MW; j++) {
      int nw = std::min(j ? (int)ML : TL, MW - w0);
      for (int i = 0; i < 64; i++)
        for (int w = 0; w < nw; w += 2) {
          V a[8][2];
          if (nc > 2048) {
            V *x = a[0];
#define G8(y, m) vx(AF(y, m[0]), AF(_mm512_bsrli_epi128(y, 8), m[1]))
            U_ for (int h = 0; h < 2; h++, x += 8) {
              U_ for (int q = 0; q < 8; q++) {
                x[q] = 512 * q < nc ? VL(Mt + 16 * q + 8 * h) : ZE;
                if (512 * q + 4096 < nc) x[q] ^= G8(VL(Mt + 128 + 16 * q + 8 * h), Mu[0]);
              }
              U_ for (int q = 0; q < 12; q++) {
                int b = 4 >> q / 4, l = q % 4 / b * 2 * b + q % 4 % b;
                x[l + b] ^= x[l] ^= G8(x[l + b], Mu[4 / b + l / 2 / b]);
              }
              t8(x);
            }
            Mt += nc / 32;
          } else U_
            for (int q = 0; q < 16; q++) a[q / 2][q % 2] = S64(*Mt++);
          for (int u = 1, r = nc / 64 - 8; r > 0 && nc < 2049; u++, r -= 8) {
            V m = Mh[u][0], n = Mh[u][1];
            U_ for (int q = 0; q < 8; q++)
              if (q < r) {
                V y = S64(Mt[1]);
                a[q][0] = vx3(a[q][0], AF(S64(*Mt), m), AF(y, n));
                a[q][1] ^= AF(y, m);
                Mt += 2;
              }
          } // factors in GF(2^8): three products
          U_ for (int q = 0; q < 4; q++)
            a[q][0] = vx3(a[q][0], AF(a[q + 4][0], m6[0][0]), AF(a[q + 4][1], m6[0][1])),
            a[q][1] ^= AF(a[q + 4][1], m6[0][0]), a[q + 4][0] ^= a[q][0], a[q + 4][1] ^= a[q][1];
          U_ for (int q = 0; q < 4; q++)
            BF(a[q / 2 * 4 + q % 2], a[q / 2 * 4 + q % 2 + 2], m6[1 + q / 2])
          U_ for (int q = 0; q < 4; q++)
            BF(a[2 * q], a[2 * q + 1], m6[3 + q]) U_ for (int q = 0; q < 8; q++) {
              V *o = B0 + (i + 64 * q) * nw + w + 6 * q;
              o[0] = a[q][0];
              o[1] = a[q][1];
            }
        }
      for (int s = 0; s < 512; s += 64) {
        V *BUF = B0 + s / 64 * 6;
        r8(BUF, nw, 3, s, s + 64, Mb);
        for (int i = s; i < s + 64; i++) {
          V *p = BUF + i * nw, *q[5];
          if (i % 8 == 0) r8(BUF, nw, 0, i, i + 8, Mb);
          for (int w = 0; w < nw; w++) _mm_prefetch((char *)(p + 8 * nw + w), _MM_HINT_T0);
          U_ for (int w = 0; w < 5; w++)
            q[w] = 4 * w < nw ? p + 4 * w : Z4;
          V *a[6] = {cv[i], p, q[1], q[2], q[3], q[4]}, *b[6] = {cv[i + 1]};
          U_ for (int w = 0; w < 5; w++)
            b[w + 1] = 4 * w < nw ? q[w] + nw : Z4;
          for (int w = 0; w < nw; w++) _mm_prefetch((char *)(p + 9 * nw + w), _MM_HINT_T0);
          {
            int k = ckd(j, MW);
            V t = tg | S64(TAG(k, j + tid, i));
            oc16(cv[i++], a + !j, b + !j, t, t + 1, k > 2);
          }
        }
      }
      w0 += nw;
    }
    // Tree nodes of heights 1 to 9 inside the group. Those from height SL0 upward are stored in TR.
    for (int h = 1; h < 10; h++)
      for (int i = 0; i < 512 >> h; i++) {
        V t = _mm512_srli_epi64(tg, h) + S64(i);
        if (~i & 1) on16(cv[i], cv[2 * i], t | S64(TAG(3, h + tid)), t + 1 | S64(TAG(3, h + tid)));
        if (h >= SL0)
          for (int w = 0; w < 4; w++) _mm512_i64scatter_epi64(TR[h] + w, _mm512_slli_epi64(t, 2), cv[i][w], 8);
      }
  }
  // Tree levels from height 10 up to dd + 1, across groups.
  for (int h = 10; h <= dd + 1; h++)
#pragma omp parallel for if (npts >> h > 512)
    for (int b = 0; b < npts >> h; b += 8) ndt(TR[h] + 4L * b, TR[h - 1] + 8L * b, h, b);
}
// Reduces the rows to the 64 points around each of four columns x[s], into t (no path here).
static void open4(const u32 *x, u64 *t) {
  V M[130][4][4];
  int n = (KE + 63) / 64;
  for (int s = 0; s < 4; s++) {
    F c[130] = {F1};
    for (int h = 1; h < n; h++) gmx(M[h][s], c[h] = fm(c[h & h - 1], om((x[s] & ~63) >> 6 + __builtin_ctz(h))));
  }
  for (int i = 0; i < 64 * MW; i += 8) {
    V a[4];
    U_ for (int s = 0; s < 4; s++)
      a[s] = VL(MP + i);
    for (int h = 1; h < n; h++) {
      V y = VL(MP + 64L * h * MW + i), u = _mm512_permutex_epi64(y, 0x39), v = _mm512_permutex_epi64(y, 0x4e),
        w = _mm512_permutex_epi64(y, 0x93);
      U_ for (int s = 0; s < 4; s++)
        a[s] = vx3(vx3(a[s], AF(y, M[h][s][0]), AF(u, M[h][s][1])), AF(v, M[h][s][2]), AF(w, M[h][s][3]));
    }
    U_ for (int s = 0; s < 4; s++)
      VS(t + 64 * s * MW + i, a[s]);
  }
} // rows reduced to the 64 points around x[s]
// Opens column x. Finishes the transform of the 64 points around x in t, returns the column in col,
// and writes the path of dep siblings to pa (from the leaf hashes below SL0, and from TR above).
static void openc(u32 x, int dep, u64 *col, u64 *pa, u64 *t) {
  u32 b = x & ~63;
  V M[4], ln = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);
  for (int k = 5; k >= 0; k--)
    for (int s = 0; s < 64; s += 2 << k)
      gmx(M, om(b + s >> k)), gax<1>(t + s * MW, t + s * MW, t + (s + (1 << k)) * MW, MW << k, M);
  memcpy(col, t + (x & 63) * MW, 8 * MW);
  u64 d[64][4] __attribute__((aligned(64)));
  for (int i = 0; i < 64; i += 8) {
    V y[25], ix = _mm512_mullo_epi64(ln, S64(MW));
    for (int j = 0, w = 0; w < MW; j++) {
      for (int l = j ? 4 : 0; l < 25; l++)
        y[l] = l < TL && w < MW ? _mm512_i64gather_epi64(ix, t + i * MW + w++, 8) : ZE;
      y[TL] = S64(TAG(ckd(j, MW), j + tid, b + i)) + ln;
      ob8(y);
    }
    t8(y);
    for (int c = 0; c < 8; c++) memcpy(d[i + c], y + c, 32);
  }
  for (int h = 0; h < dep; h++, pa += 4) {
    memcpy(pa, h < SL0 ? d[(x & 63) >> h ^ 1] : TR[h] + 4L * (x >> h ^ 1), 32);
    if (h + 1 < SL0)
      for (int i = 0; i < 32 >> h; i += 8) ndt(d[i], d[2 * i], h + 1, (b >> h + 1) + i);
  }
}
// CM: an F2-linear map of K, stored for fast application. cm<n> applies it to the low n bytes of its argument.
#ifdef PORT
struct CM {
  F t[128] __attribute__((aligned(32)));
};
static void cm_make(CM *m, const LM *l) {
  for (int i = 0; i < 128; i++) m->t[i] = l->t[i / 8][1 << i % 8];
}
template <int n> AI F cm(const CM *m, F a) {
  Y r = {};
  U_ for (int h = 0; h < n / 8; h++) {
    YU x = (YU){} + (u64)a[h];
    if (Z > 2) x[Z - 1] = x[Z - 2] = (u64)a[h] >> 1;
    for (int i = 0; i < 128 / Z; i++, x >>= Z / 2) r ^= ((Y *)m->t)[128 / Z * h + i] & -(Y)(x & 1);
  }
  return Z > 2 ? *(F *)&r ^ ((F *)&r)[Z / 4] : *(F *)&r;
}
#else
struct CM {
  V t[32];
};
static void cm_make(CM *m, const LM *l) {
  for (int y = 0; y < 16; y++) {
    F c[8];
    for (int i = 0; i < 8; i++) c[i] = l->t[y][1 << i];
    m8(c, m->t + 2 * y, m->t + 2 * y + 1);
  }
}
template <int n> AI F cm(const CM *m, F a) {
  V x = bc(a), l = ZE, h = ZE;
  U_ for (int i = 0; i < n; i += 2) {
    V t = _mm512_shuffle_epi8(x, _mm512_set1_epi8(i)), u = _mm512_shuffle_epi8(x, _mm512_set1_epi8(i + 1));
    l = vx3(l, AF(t, m->t[2 * i]), AF(u, m->t[2 * i + 2]));
    h = vx3(h, AF(t, m->t[2 * i + 1]), AF(u, m->t[2 * i + 3]));
  }
  return _mm512_castsi512_si128(
      _mm512_permutex2var_epi8(l, _mm512_setr_epi64(0x3830282018100800, 0x7870686058504840, 0, 0, 0, 0, 0, 0), h));
}
#endif
// cW, cI, cG: fast forms of the maps CW, CWI and GL. EC: fast forms of the maps EJ, used by c8.
static CM EC[3], cW, cI, cG;
static LM EJ[3];
AI F c8(int j, u64 w) { return cm<8>(EC + j, _mm_cvtsi64_si128(w)); }
// cell: the K element of a symbol's 128 bits, through the map CW.
AI F cell(const u64 *p) { return lm_ap(&CW, _mm_loadu_si128((F *)p)); }
AI F l8(const LM *m, u64 w) {
  F r = m->t[0][w & 255];
  U_ for (int b = 1; b < 8; b++)
    r ^= m->t[b][w >> 8 * b & 255];
  return r;
}
// sv: CW applied to the low 32 bits of a symbol.
// psy: byte o%8 of each of the four words 4(o/8) to 4(o/8)+3 of p, packed as one u32.
AI F sv(u32 a) { return CW.t[0][a & 255] ^ CW.t[1][a >> 8 & 255] ^ CW.t[2][a >> 16 & 255] ^ CW.t[3][a >> 24]; }
AI u32 psy(const u64 *p, int o) {
  const u8 *q = (u8 *)p + o / 8 * 32 + o % 8;
  return q[0] | q[8] << 8 | q[16] << 16 | q[24] << 24;
}
struct TE {
  u32 o, j;
  u64 c;
  F ec;
};
static vector<TE> te;
static vector<u32> tp;
static u64 (*GV)[44][3];
// Reduces a 128-bit carry-less product modulo X^64+X^4+X^3+X+1.
AI u64 kred(F a) {
  u64 l = a[0], h = a[1];
  h ^= h >> 60 ^ h >> 61 ^ h >> 63;
  return l ^ h ^ h << 1 ^ h << 3 ^ h << 4;
}
// cl: the carry-less product of two words. kr8: kred on eight lanes, whose products are split across e and o.
AI F cl(u64 a, u64 b) { return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0); }
AI V kr8(V e, V o) {
  V l = UL(e, o), h = UH(e, o);
  h = vx3(h, _mm512_srli_epi64(h, 60), _mm512_srli_epi64(h, 61));
  return vx3(vx3(l, h, _mm512_slli_epi64(h, 1)), _mm512_slli_epi64(h, 3), _mm512_slli_epi64(h, 4));
}
// Squeeze: n words of challenges from the current state, SL words per call of kind k.
// The calls are tagged by their index and by the step number stp.
static void sqz(u64 *o, int n, int k) {
  for (int j = 0; SL * j < n; j++) {
    u64 s[25] = {};
    memcpy(s, st, 32);
    s[TL] = TAG(k, j, stp);
    ob1(s);
    memcpy(o + SL * j, s, 8 * SL);
  }
}
static void ivs(F *o, int m, F z, F *s) {
  F c[16] = {z};
  for (int k = 0; k < m; k++) c[k + 1] = fs(c[k]) ^ c[k];
  o[0] = finv(*s = c[m]);
  for (int k = m; k--;)
    for (int x = 1 << m - k; x -= 2, x >= 0;) {
      F t = o[x / 2];
      o[x] = (o[x + 1] = fm(t, WF[x] ^ c[k])) ^ t;
    }
} // 1/(om(x)+z), x<2^m
// IN_: scratch for the regrouped slot table used by msg. HB: scratch buffers.
static u64 *WI, *WB, *IN_, *MB, *HB[2];
// Builds the coefficient rows o (4J+1 of them, MU*MW words each) from the slot table W.
// Each column of W is first regrouped into blocks of IN_. For u = 0, MA_[a] times block 4J is added to block a.
// Coefficient e is then the sum of the blocks that CV[u][e] lists.
static void msg(u64 *o, const u64 *W, int u) {
  long bs = MU * MW;
  for (int c = 0; c < Cn; c++) {
    u64 *p = IN_ + (c / 2 / MU * 4 + c % 2 * 2) * bs + c / 2 % MU * MW;
    for (int g = 0; g < MW; g += 4) {
      V x = PB(VL(W + c * NP_ + 2 * g));
      memcpy(p + g, &x, 32);
      memcpy(p + bs + g, (u8 *)&x + 32, 32);
    }
  }
  if (!u)
    for (int a = 0; a < 4; a++) {
      V M[4];
      gmx(M, uf(MA_[a]));
      gax<0>(IN_ + a * bs, IN_ + a * bs, IN_ + 4 * J_ * bs, bs, M);
    }
#pragma omp parallel for schedule(dynamic)
  for (int e = 0; e <= 4 * J_; e++) {
    V *d = (V *)(o + e * bs);
    memset(d, 0, 8 * bs);
    for (int j : CV[u][e])
      for (int i = 0; i < bs / 8; i++) d[i] ^= ((V *)(IN_ + j * bs))[i];
  }
}
// For each symbol, sums over the coefficients e the rows M_ weighted by X[e], and maps the result by cW into o.
// Entries with c >= MU are set to 0.
static void atz(F *o, u64 *M_, const F *X) {
  long bs = MU * MW;
  u64 *t = HB[0];
  memset(t, 0, 32 * bs);
#pragma omp parallel for
  for (int a = 0; a < 4; a++)
    for (int e = 0; e <= 4 * J_; e++) {
      F z = lm_ap(&CWI, X[e]);
      {
        V M[4];
        gmx(M, sv(((u32 *)&z)[a]));
        gax<0>(t + a * bs, t + a * bs, M_ + e * bs, bs, M);
      }
    }
#pragma omp parallel for
  for (int i = 0; i < 2 * MW; i++)
    for (int c = 0; c < 2 * MU; c++) {
      u64 *p = t + c * MW;
      o[(i / 4 * 2 * MU + c) * 4 + i % 4] =
          c < MU ? cm<16>(&cW, _mm_setr_epi32(psy(p, i), psy(p + bs, i), psy(p + 2 * bs, i), psy(p + 3 * bs, i))) : F0;
    }
} // components at zeta
// products of rows over F by transforms in a polynomial basis of GF(2^16): acc[x] += sum of (a)(x) (b)(x), x < 2^m; a,
// b: na, nb coefficients at strides sa, sb, 16 symbols each
static F TG[8193][2];
static LM GL;
AI V g16(V x, const F *t) { return AF(x, bc(t[0])) ^ AF(_mm512_shuffle_epi32(x, (_MM_PERM_ENUM)0x4e), bc(t[1])); }
// Loads n coefficients of 16-bit symbols at stride s into a.
// Expands them to 2^m values by the additive transform with the table TG.
static void f16(V *a, const u64 *p, long s, int n, int m, int mk) {
  int k = 0;
  while (1 << k < n) k++;
  for (int i = 0; i < 1 << k; i++) a[i] = i < n ? g16(_mm512_maskz_loadu_epi64(mk, p + i * s), TG[8192]) : ZE;
  for (int i = 1 << k; i < 1 << m; i += 1 << k) memcpy(a + i, a, 64 << k);
  if (k & 1) {
    k--;
    for (int s = 0; s < 1 << m; s += 2 << k)
      for (V *q = a + s; q < a + s + (1 << k); q++) q[1 << k] ^= *q ^= g16(q[1 << k], TG[s >> k]);
  }
  for (int h; k;) {
    k -= 2;
    h = 1 << k;
    for (int s = 0; s < 1 << m; s += 4 * h) {
      F *t = TG[s >> k + 1], *u = TG[s >> k];
      for (V *q = a + s; q < a + s + h; q++) {
        V x = q[0] ^ g16(q[2 * h], t), y = q[h] ^ g16(q[3 * h], t), z = q[2 * h] ^ x, w = q[3 * h] ^ y;
        x ^= g16(y, u);
        z ^= g16(w, u + 4);
        q[0] = x;
        q[h] = y ^ x;
        q[2 * h] = z;
        q[3 * h] = w ^ z;
      }
    }
  }
}
// Each thread sums, over its 8-word slices, the pointwise products of a and b at the 2^m points.
// The threads' sums are then added together and mapped by cG into o.
static void prods(F *o, const u64 *a, int na, const u64 *b, int nb, long s, int m) {
  V *c = (V *)HB[0];
  int nt = omp_get_max_threads();
  memset(c, 0, 64L * nt << m);
  V ix = _mm512_mullo_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), S64(0x0101010101010101)) + S64(0x181000000800);
#pragma omp parallel for schedule(dynamic)
  for (long i = 0; i < s; i += 8) {
    int t = omp_get_thread_num();
    V *x = BUF + 16640L * t, *y = x + (1 << m) + 9, *z = c + (t << m);
    f16(x, a + i, s, na, m, s - i < 8 ? 15 : 255);
    f16(y, b + i, s, nb, m, 255);
    for (int j = 0; j < 1 << m; j++) {
      V r = z[j];
      U_ for (int u = 0; u < 2; u++) {
        V k = ix + S64(0x2020202020202020 * u), p = _mm512_maskz_permutexvar_epi8(0x3333333333333333, k, x[j]),
          q = _mm512_maskz_permutexvar_epi8(0x3333333333333333, k, y[j]);
        r = vx3(r, CL(p, q, 0), CL(p, q, 0x11));
      }
      z[j] = r;
    }
  }
  for (int j = 0; j < 1 << m; j++) {
    for (int t = 1; t < nt; t++) c[j] ^= c[(t << m) + j];
    o[j] = cm<16>(&cG, vh(c[j]));
  }
}
// Builds the transform tables TG, the map GL, and the fast maps cG, cW, cI and EC.
static void g_init() {
  F q[128], iv[128], g[32] = {F1};
  static LM l;
  for (int i = 1; i < 32; i++) g[i] = fm(g[i - 1], CB[15]);
  for (int i = 0; i < 128; i++) q[i] = fm(g[i % 16], uf((K)1 << i / 16));
  if (!lm_inv(q, iv)) abort();
  lm_make(&l, iv);
  for (int b = 0; b < 14; b++) {
    u8 c[4][8];
    for (int k = 0; k < 16; k++) {
      u16 y = lm_ap(&l, b < 13 ? fm(CB[b], g[k]) : CB[k])[0];
      c[k / 8 * 2][k % 8] = y;
      c[3 - k / 8 * 2][k % 8] = y >> 8;
    }
    for (int i = 0; i < 4; i++) ((u64 *)TG[1 << b])[i] = mat_cols(c[i]);
  }
  for (int t = 1; t < 8192; t++)
    for (int i = 0; i < 2 && t & t - 1; i++) TG[t][i] = TG[t & t - 1][i] ^ TG[t & -t][i];
  for (int i = 0; i < 128; i++) q[i] = i < 32 ? g[i] : fm(q[i - 32], CB[16]);
  lm_make(&GL, q);
  cm_make(&cG, &GL);
  cm_make(&cW, &CW);
  cm_make(&cI, &CWI);
  cm_make(EC, EJ);
}
// Converts n groups of eight elements from split form into plain elements of F.
static void e2f(F *f, const E *S, long n) {
  for (long o = 0; o < n; o++) {
    E x = S[o];
    VS(f + 8 * o, _mm512_permutex2var_epi64(x.l, IL0, x.h));
    VS(f + 8 * o + 4, _mm512_permutex2var_epi64(x.l, IL1, x.h));
  }
}
// The rest of the prover is in these headers.
#include "public_rounds.h"
#include "second_table.h"
#include "cauchy.h"
#include "prover_rounds.h"
