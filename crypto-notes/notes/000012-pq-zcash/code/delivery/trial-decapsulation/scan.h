// scan.h: the entry scan with one re-encryption an entry. Time and addresses depend on (keys, t, entries, pair counts) only.
// The key is the first whose header test (the tag test) passes, or key 0 if none does.
// This departs from FIPS 203's interface: a failed re-encryption zeroes the output, and no rejection key is computed.
#pragma once
#include "lanes.h"
#include <stdlib.h>
#include <utility>
#ifdef __APPLE__
#define NOASM // interleave.h is ELF and writes x29; NOASM is the plain form on any AArch64
#elif ISA == 'n'
#include <sys/auxv.h>
#endif
#ifndef TOY
#define TOY 0 // tests: the header test reads only the low TOY bits of its fields
#endif
#ifndef EVERY
#define EVERY 0 // timing: 1 re-encrypts under every key and selects the valid one (the explicit reader, in the same batches)
#endif
#ifndef MUT
#define MUT 0 // tests: 1-9 weaken a check, 10-15 plant a leak
#endif
namespace fs {
#include "keccak.h"
// Keccak jobs wait in a queue; on AArch64 each BLAKE3 call runs half of one in the integer pipes (the schedule is fixed)
struct KJ {
  const u64 *x, *w;
  u64 *y, u, z;
};
static long nkec, nover; // Keccak calls; those that ran beside BLAKE3
#if ISA == 'n' && !defined NOASM
#include "interleave.h"
extern "C" void b3vN(WV *, const WV *, const WV *, const WV *, U, U, U),
    b3vA(WV *, const WV *, const WV *, const WV *, KJ *, u64 *, U, U, U),
    b3vB(WV *, const WV *, const WV *, const WV *, KJ *, u64 *, U, U, U), kec1(KJ *);
static thread_local struct {
  KJ q[9 * L];
  u64 s[25];
  int h, n;
} kq;
AI void cq(WV &o, const WV &c, const WV &a, const WV &b, U t, U n, U f) {
  ncmp += LB;
  int h = kq.h;
  if (h >= kq.n) return b3vN(&o, &c, &a, &b, t, n, f);
  kq.h++;
  if (h & 1)
    b3vB(&o, &c, &a, &b, kq.q + h / 2, kq.s, t, n, f);
  else
    b3vA(&o, &c, &a, &b, kq.q + h / 2, kq.s, t, n, f);
}
AI void kecL(const u64 *x, const u64 *w, u64 *y, u64 u, u64 z) {
  nkec += L;
  for (int i = 0; i < L; i++) kq.q[kq.n / 2 + i] = KJ{x + i, w + i, y + i, u, z};
  kq.n += 2 * L;
}
static void drain() {
  int i = kq.h / 2;
  nover += i;
  if (KW > 1 && i & 1) kec1(kq.q + i++);
  for (; 2 * i < kq.n; i += KW) {
    KJ &j = kq.q[i];
    if (KW > 1)
      kec(j.x, j.w, j.y, j.u, j.z);
    else
      kec1(&j);
  }
  kq.h = kq.n = 0;
}
#else
#define cq cmp
AI void kecL(const u64 *x, const u64 *w, u64 *y, u64 u, u64 z) {
  nkec += L;
  for (int i = 0; i < L; i += KW) kec(x + i, w + i, y + i, u, z);
}
AI void drain() {}
#endif
struct W {
  u64 a[4];
};
struct Ent {
  const u8 *e, *pr;
  u32 n;
};
struct Row {
  u32 ok, mine, p, key, v[2], av, _;
  W j, pk, cm, psi, rcm, fp, text[16];
}; // a row that fails is zero
enum { NW = 10, SK = 32, KC = 4 };
typedef u8 Cell[32]; // a cell: one pair of coefficients (or 4 bytes of a word) of 8 keys
struct Acct {
  int fmt, g, G, t, nv;
  WV z, cv[256 / 8], par;
  Cell *A, *w;
  u8 *S;
  W *o;
  long sz;
}; // G keys in groups of 8; w: H(ek), he, cv(ik, par), cv(vr, 1), cv(vr, 2), class, nv <= 4 avk (0: a viewer); o: for each vr ovk, cv(vr, 1), cv(vr, 2), avk
template <class F, int... I> AI void un_(F f, std::integer_sequence<int, I...>) {
  (f(std::integral_constant<int, I>()), ...);
}
#define FOR(i, n, ...)                                                                                                 \
  un_(                                                                                                                 \
      [&](auto i##_) __attribute__((always_inline)) {                                                                  \
        constexpr int i = i##_;                                                                                        \
        __VA_ARGS__;                                                                                                   \
      },                                                                                                               \
      std::make_integer_sequence<int, n>())
static constexpr int ti(int t) { return t >= 240 ? t - 230 : t == 31 ? 7 : t == 36 ? 8 : t; }
AI WV num(u32 x) {
  WV o = {};
  o.x[0] = sp(x);
  return o;
}
AI U eqw(const WV &a, const WV &b) {
  U d = a.x[0] ^ b.x[0];
  UR for (int i = 1; i < 8; i++) d |= a.x[i] ^ b.x[i];
  return eqm(d, sp(0));
}
static const WV ZW = {};
AI WV MID(const WV &c, const WV &x, const WV &y) {
  WV o;
  cq(o, c, x, y, sp(0), sp(64), sp(0));
  return o;
}
AI WV END(const WV &c, const WV &x) {
  WV o;
  cq(o, c, x, ZW, sp(0), sp(32), sp(10));
  return o;
}
AI WV END(const WV &c, const WV &x, const WV &y) {
  WV o;
  cq(o, c, x, y, sp(0), sp(64), sp(10));
  return o;
}
#define CV(t) a.cv[ti(t)]
// the chosen key's cell
#if ISA == 'n'
struct Ix {
  V x[32];
};
AI void mkix(Ix &o, V i, int n) {
  V b = (i & dup(7)) * dup(514) + dup(256), g = i >> 3;
  for (int k = 0; k < n; k++) o.x[k] = b | ~(g == dup(k));
}
template <int n1> AI void sel(const Cell *c, const Ix &i, int n, V &a, V &b) {
  const uint8x16_t *t = (const uint8x16_t *)c;
  uint8x16_t x = vqtbl1q_u8(t[0], (uint8x16_t)i.x[0]), y = vqtbl1q_u8(t[1], (uint8x16_t)i.x[0]);
  if (!n1)
    for (int k = 1; k < n; k++)
      x = vqtbx1q_u8(x, t[2 * k], (uint8x16_t)i.x[k]), y = vqtbx1q_u8(y, t[2 * k + 1], (uint8x16_t)i.x[k]);
  a = (V)x;
  b = (V)y;
}
AI void selu(const Cell *c, const Ix &i, int n, U *o, int s) {
  V a, b;
  sel<0>(c, i, n, a, b);
  v2w(a, b, o, s);
}
#elif ISA == 'a'
struct Ix {
  U x[2], m[32][2];
};
AI void mkix(Ix &o, V i, int n) {
  v2w(i, dup(0), o.x, 1);
  for (int k = 0; k < n; k++)
    for (int h = 0; h < 2; h++) o.m[k][h] = eqm(o.x[h] >> 3, sp(k));
}
template <int n1> AI void sel(const Cell *c, const Ix &i, int n, V &a, V &b) {
  const M *t = (const M *)c;
  M x = _mm256_permutevar8x32_epi32(t[0], (M)i.x[0]), y = _mm256_permutevar8x32_epi32(t[0], (M)i.x[1]);
  if (!n1)
    for (int k = 1; k < n; k++)
      x = _mm256_blendv_epi8(x, _mm256_permutevar8x32_epi32(t[k], (M)i.x[0]), (M)i.m[k][0]),
      y = _mm256_blendv_epi8(y, _mm256_permutevar8x32_epi32(t[k], (M)i.x[1]), (M)i.m[k][1]);
  a = (V)x;
  b = (V)y;
}
#elif ISA == 's'
struct Ix {
  U x[64][2];
};
AI void mkix(Ix &o, V i, int n) {
  U y[2];
  v2w(i, dup(0), y, 1);
  for (int k = 0; k < 2 * n; k++)
    for (int h = 0; h < 2; h++) o.x[k][h] = (y[h] & 3) * 0x4040404 + 0x3020100 | ~eqm(y[h] >> 2, sp(k));
}
template <int n1> AI void sel(const Cell *c, const Ix &i, int n, V &a, V &b) {
  const M *t = (const M *)c;
  M x = {}, y = {};
  for (int k = 0; k < (n1 ? 2 : 2 * n); k++)
    x |= _mm_shuffle_epi8(t[k], (M)i.x[k][0]), y |= _mm_shuffle_epi8(t[k], (M)i.x[k][1]);
  a = (V)x;
  b = (V)y;
}
#else
struct Ix {
  u64 x[128];
};
AI void mkix(Ix &o, V i, int n) {
  for (int k = 0; k < 4 * n; k++) o.x[k] = eqm(i, 2 * k) | (u64)eqm(i, 2 * k + 1) << 32;
}
AI u32 sel1(const Cell *c, const Ix &i, int n) {
  const u64 *t = (const u64 *)c;
  u64 x = 0;
  for (int k = 0; k < 4 * n; k += 4)
    x |= t[k] & i.x[k] | t[k + 1] & i.x[k + 1] | t[k + 2] & i.x[k + 2] | t[k + 3] & i.x[k + 3];
  return x | x >> 32;
}
template <int n1> AI void sel(const Cell *c, const Ix &i, int n, V &a, V &b) {
  u32 x = sel1(c, i, n1 ? 1 : n);
  a = (i16)x;
  b = (i32)x >> 16;
}
AI void selu(const Cell *c, const Ix &i, int n, U *o, int) { *o = sel1(c, i, n); }
#endif
#if ISA == 'a' || ISA == 's'
AI void selu(const Cell *c, const Ix &i, int n, U *o, int s) {
  V a, b;
  sel<0>(c, i, n, a, b);
  o[0] = (U)a;
  o[s] = (U)b;
}
#endif
typedef VM Pol[2][128];
// o[r] = sum_j (row r of the chosen key)_j y_j
template <int n1, int nr> NI void rows(const Cell *A, int n, const Ix &ix, const Pol *y, Pol *o) {
  for (int p = 0; p < 128; p++) {
    V a, b;
#if ISA == 'a' || ISA == 's'
    V d[4][4];
    UR for (int j = 0; j < 4; j++) {
      V u = y[j][0][p], v = y[j][1][p], z = mulc<0>(v, ldt(ZT[18 + p / 8]) + 1 + p % 8);
      d[j][0] = t1(u, z);
      d[j][1] = t2(u, z);
      d[j][2] = t1(v, u);
      d[j][3] = t2(v, u);
    }
    UR for (int r = 0; r < nr; r++) {
      AC c = {}, e = {};
      UR for (int j = 0; j < 4; j++) {
        sel<n1>(A + ((p * nr + r) * 4 + j) * (n1 ? 1 : n), ix, n, a, b);
        c.a += md(a, d[j][0]);
        c.b += md(b, d[j][1]);
        e.a += md(a, d[j][2]);
        e.b += md(b, d[j][3]);
      }
      o[r][0][p] = mont(c);
      o[r][1][p] = mont(e);
    }
#else
    V d[4][3];
    UR for (int j = 0; j < 4; j++) {
      V u = y[j][0][p], v = y[j][1][p];
      const i16 *g = ZT[18 + p / 8] + 1 + p % 8;
#if ISA == 'n'
      V z = mls(v * dup(*g), rmh(v, g[16]), Q);
      d[j][0] = u;
      d[j][1] = z - u;
      d[j][2] = v - u;
    }
    UR for (int r = 0; r < nr; r++) {
      AC s, c, e;
      UR for (int j = 0; j < 4; j++) {
        sel<n1>(A + ((p * nr + r) * 4 + j) * (n1 ? 1 : n), ix, n, a, b);
        if (j)
          mac(s, a + b, d[j][0]), mac(c, b, d[j][1]), mac(e, a, d[j][2]);
        else
          s = mul(a + b, d[j][0]), c = mul(b, d[j][1]), e = mul(a, d[j][2]);
      }
      o[r][0][p] = mont(s + c);
      o[r][1][p] = mont(s + e);
    }
#else
      d[j][0] = u;
      d[j][1] = mulc<0>(v, g);
      d[j][2] = v;
    }
    UR for (int r = 0; r < nr; r++) {
      AC c = 0, e = 0;
      UR for (int j = 0; j < 4; j++) {
        sel<n1>(A + ((p * nr + r) * 4 + j) * (n1 ? 1 : n), ix, n, a, b);
        c += a * d[j][0] + b * d[j][1];
        e += a * d[j][2] + b * d[j][0];
      }
      o[r][0][p] = mont(c);
      o[r][1][p] = mont(e);
    }
#endif
#endif
  }
}
// s_k^T u for KC keys
NI void keys(const u8 *S, const Pol *u, VM *o) {
  for (int p = 0; p < 128; p++) {
    V d[12];
    UR for (int j = 0; j < 4; j++) {
      V x = u[j][0][p], y = u[j][1][p];
#if ISA == 'a' || ISA == 's'
      d[j] = t1(x, y);
      d[4 + j] = t2(x, y);
    }
    UR for (int k = 0; k < KC; k++) {
      AC c = {}, e = {};
      const u32 *s = (const u32 *)(S + (p * KC + k) * SK);
      UR for (int j = 0; j < 4; j++) {
        c.a += md(d[j], (V)sp(s[j]));
        c.b += md(d[4 + j], (V)sp(s[j]));
        e.a += md(d[j], (V)sp(s[4 + j])), e.b += md(d[4 + j], (V)sp(s[4 + j]));
      }
#elif ISA == 'n'
      d[j] = x;
      d[4 + j] = y;
      d[8 + j] = x + y;
    }
    for (int k = 0; k < KC; k++) {
      const V *s = (const V *)(S + (p * KC + k) * SK);
      V f = s[0], g = s[1];
      AC t = mul<0>(d[8], f), c = mul<4>(d[4], f), e = mul<0>(d[0], g);
      FOR(j, 3, mac<j + 1>(t, d[j + 9], f); mac<j + 5>(c, d[j + 5], f); mac<j + 1>(e, d[j + 1], g));
      c = c + t;
      e = e + t;
#else
      d[j] = x;
      d[4 + j] = y;
    }
    for (int k = 0; k < KC; k++) {
      AC c = 0, e = 0;
      const i16 *s = (const i16 *)(S + (p * KC + k) * SK);
      UR for (int j = 0; j < 4; j++) {
        c += d[j] * s[2 * j] + d[4 + j] * s[2 * j + 1];
        e += d[j] * s[8 + 2 * j] + d[4 + j] * s[2 * j];
      }
#endif
      o[k * 256 + p] = mont(c);
      o[k * 256 + 128 + p] = mont(e);
    }
  }
}
template <int B> NI void unp(const U *p, Pol y, Pol u) {
  for (int g = 0; g < 8; g++, p += B) {
    VM c[2 * B];
    UR for (int i = 0; i < B; i++) w2v(p + i, 400, c + 2 * i);
    FOR(f, 32, constexpr int k = B * f / 16, s = B * f % 16, T = 15 - B;
        V x = s > T ? shr<(s > T ? s - T : 0)>(c[k]) : shl<(s > T ? 0 : T - s)>(c[k]);
        if (s + B > 16) x = x | shl<(s + B > 16 ? 16 - s + T : 0)>(c[k + 1]); x = x & dup((1 << B) - 1 << T);
        y[f & 1][16 * g + f / 2] = x; u[f & 1][16 * g + f / 2] = rmh(x, Q));
  }
}
NI void cbd(const u64 *s, Pol o) {
  for (int r = 0; r < 16; r++) {
    VM w[4];
    k2v(s + L * r, w);
    UR for (int i = 0; i < 4; i++) {
      V x = w[i], d = (x & dup(0x5555)) + (shr<1>(x) & dup(0x5555));
      d = shl<0>(((d & dup(0x3333) | dup(0x8888)) - (shr<2>(d) & dup(0x3333))) ^ dup(0x8888));
      int m = 8 * r + 2 * i;
      o[0][m] = shl<12>(d) >> 12;
      o[1][m] = shl<8>(d) >> 12;
      o[0][m + 1] = shl<4>(d) >> 12;
      o[1][m + 1] = d >> 12;
    }
  }
}
NI void msg(const Pol w, const Pol v, VM *m) {
  TW t = ldt(ZT[9]);
  for (int h = 0; h < 2; h++) {
    V a[8] = {};
    for (int c = 15; c >= 0; c--) {
      V x[8];
      inv2<16>(w[c & 1], 8 * h + c / 2, x, t);
      UR for (int k = 0; k < 8; k++) x[k] = v[c & 1][8 * h + c / 2 + 16 * k] - x[k], a[k] = in1(rq<1>(x[k]), a[k]);
    }
    UR for (int k = 0; k < 8; k++) m[2 * k + h] = a[k];
  }
}
// all ones where Compress_B(w + e) differs from the field y: |2^B x - q y| > 1664
template <int B> NI V dif(const Pol w, const Pol e, const Pol y) {
  TW t = ldt(ZT[9]);
  V hi = dup(0), lo = hi;
  for (int c = 0; c < 32; c++) {
    V x[8];
    inv2<16>(w[c & 1], c / 2, x, t);
    UR for (int k = 0; k < 8; k++) {
      V f = y[c & 1][c / 2 + 16 * k], u = rmh(f, Q),
        d = sat<B>(red2(x[k] + (e[c & 1][c / 2 + 16 * k] - u))) + (mls(shl<15>(u), f, Q) >> 15 - B);
      hi = mx(hi, d);
      lo = mn(lo, d);
    }
  }
  return gt(hi, dup(1664 + (MUT == 1) * 99)) | gt(dup(-1664), lo);
}
// pair p of each lane by a full pass; the mask says p < n
NI void at1(const u8 *pr, u32 n, u32 p, u8 *o) {
#if ISA == 'c'
  typedef u64 Y;
#define AM_ (Y)(int) eqm(p, i)
#else
  typedef U Y;
  U q = sp(p);
#define AM_ vb(eqm(q, sp(i)))
#endif
  if (MUT == 10) {
    if (p < n)
      memcpy(o, pr + 64 * p, 64);
    else
      memset(o, 0, 64);
    return;
  }
  if (MUT == 11) {
    for (int i = 0; i < 64; i++) o[i] = ((volatile u8 *)pr)[64 * (p % n) + i];
    return;
  }
  if (MUT == 13) { // a branch ahead of a branch on a public value that leads to the same place
#ifdef __aarch64__
    __asm__ volatile("mov x16, 1; tbnz %w0, 0, 2f; 1: nop; b 3f; 2: cbnz x16, 1b; nop; 3:" ::"r"(p) : "x16");
#else
    __asm__ volatile("lea 0f(%%rip), %%rax; jmp *%%rax; 0: test $1, %0; jnz 2f; 1: nop; jmp 3f; 2: test %%eax, %%eax; jnz 1b; nop; 3:" ::"r"(p) : "cc", "rax");
#endif
  }
  if (MUT == 14) { // a load whose value is overwritten
#ifdef __aarch64__
    __asm__ volatile("and x16, %x0, 8; ldr x16, [sp, x16]; mov x16, 0" ::"r"(p) : "x16");
#else
    __asm__ volatile("mov %0, %%eax; and $8, %%eax; mov (%%rsp,%%rax), %%rax; mov $0, %%eax" ::"r"(p) : "cc", "rax");
#endif
  }
  if (MUT == 15) { // a branch on flags that have passed through another instruction and a jump
#ifdef __aarch64__
    __asm__ volatile("adr x16, 1f; cmp %w0, 4; adcs xzr, xzr, xzr; br x16; 1: b.eq 2f; nop; 2:" ::"r"(p) : "cc", "x16");
#else
    __asm__ volatile("lea 1f(%%rip), %%rcx; xor %%eax, %%eax; cmp $4, %0; inc %%rax; jmp *%%rcx; 1: jc 2f; nop; 2:" ::"r"(p) : "cc", "rax", "rcx");
#endif
  }
  enum { K = 64 / sizeof(Y) };
  Y a[K] = {}, x;
  for (u32 i = 0; i < n; i++, pr += 64) {
    Y m = AM_;
    UR for (int k = 0; k < K; k++) memcpy(&x, pr + sizeof x * k, sizeof x), a[k] |= x & m;
  }
  memcpy(o, a, 64);
}
struct Ln {
  const u8 *e[LB], *pr[LB];
  u8 *o[LB];
  U n;
  u32 c[LB];
  const WV *pt;
}; // pt: the lanes share a long body, its pairs by columns
#if ISA != 'c'
NI void at2(const WV *t, u32 n, U p, WV &o) {
  WV a = {};
  U q = p >> (LB > 4 ? 3 : 2), x = (p & 3) * 0x4040404 + 0x3020100, i = sp(0);
  for (; n--; t += 2, i += 1) {
    U m = vb(eqm(q, i)), y = x | ~m;
    UR for (int k = 0; k < 8; k++)
#if ISA == 'n'
        a.x[k] = (U)vqtbx1q_u8((uint8x16_t)a.x[k], (uint8x16_t)t->x[k], (uint8x16_t)y);
#elif ISA == 's'
        a.x[k] |= (U)_mm_shuffle_epi8((M)t->x[k], (M)y);
#else
        a.x[k] |= (U)_mm256_permutevar8x32_epi32((M)t->x[k], (M)p) & m;
#endif
  }
  o = a;
}
#else
AI void at2(const WV *, u32, U, WV &) {}
#endif
static U at(const Ln &l, U lo, U hi, WV *g, int w = 1) {
  if (l.pt) {
    for (int i = 0; i < w; i++) at2(l.pt + i, (*l.c + LB - 1) / LB, lo, g[i]);
    return ltm(lo, l.n) & eqm(hi, sp(0));
  }
  alignas(32) u8 b[LB][64];
  const u8 *q[LB];
  u32 p[LB];
  memcpy(p, &lo, 4 * LB);
  for (int i = 0; i < LB; i++) at1(l.pr[i], l.c[i], p[i], b[i]), q[i] = b[i];
  g[0] = ldw(q, 0);
  g[1] = ldw(q, 32);
  return ltm(lo, l.n) & eqm(hi, sp(0));
}
AI WV J(const WV &x, int o) {
  WV j = {};
  UR for (int i = 0; i < 4; i++) j.x[i] = x.x[o + i];
  return j;
}
static void pkj(const Acct &a, const WV *au, const WV &c1, const WV &c2, const WV &j, WV *o) {
  if (!a.nv) return;
  WV x = END(c1, j), y = END(CV(2), END(c2, j));
  for (int v = 0; v < a.nv; v++) o[v] = END(CV(3), END(CV(1), au[v], x), y);
}
AI U mine(const Acct &a, const WV &u, const WV *p, U &av) {
  U m = sp(-!a.nv);
  av = sp(0);
  for (int v = 0; v < a.nv; v++) {
    U e = eqw(u, p[v]);
    m |= e;
    av ^= (av ^ v) & e;
  }
  return m;
}
struct Box {
  WV x, j, pk, f[2], rc, fp, t[16];
  U ok;
}; // a row before its mask
static U box(const Acct &a, const Ln &l, const WV &r, const WV &hc, Box &o) {
  WV c = MID(CV(247), r, hc);
  o.x = ldw(l.e, 160) ^ END(c, num(3));
  for (int i = 0; i < a.t; i++) o.t[i] = ldw(l.e, 192 + 32 * i) ^ END(c, num(11 + 8 * i));
  o.j = J(o.x, 2);
  return at(l, o.x.x[6], o.x.x[7], o.f, 2);
}
static void fin(const Acct &a, const WV &r, Box &b, const WV &hr, U ok, U mine, U key, U av) {
  b.fp = END(MID(CV(243), a.par, b.j), b.pk, hr);
  WV c = CV(248), v = {};
  v.x[0] = b.x.x[0];
  v.x[1] = b.x.x[1];
  int i = 0;
  for (; i + 2 < a.t; i += 2) c = MID(c, b.t[i], b.t[i + 1]);
  c = i + 1 < a.t ? END(c, b.t[i], b.t[i + 1]) : END(c, b.t[i]);
  b.rc = END(CV(36), END(MID(MID(CV(244), r, b.fp), v, c), hr), b.f[1]);
  if (MUT != 2) ok &= eqw(END(MID(CV(5), END(CV(4), b.rc, b.pk), b.f[1]), v), b.f[0]);
  b.ok = ok;
  b.x = {{sp(1), mine & 1, b.x.x[6], key, v.x[0], v.x[1], av}};
}
static void join(const Acct &a, Box &b, const Box &s) {
  U *z = (U *)&b;
  for (int i = 0; i < 56 + 8 * a.t; i++) z[i] ^= (z[i] ^ ((U *)&s)[i]) & s.ok;
  b.ok |= s.ok;
}
static void put(const Acct &a, const Box &b, U ok, const Ln &l) {
  for (int k = 0; k < 7 + a.t; k++) {
    WV y;
    UR for (int i = 0; i < 8; i++) y.x[i] = (&b.x)[k].x[i] & ok;
    stw(y, l.o, 32 * k);
  }
}
// word 0 under (K, he, h); c: what the tail keeps
AI WV hdr(const Acct &a, const WV &K, const WV &he, const WV &hc, WV &c) {
  c = MID(CV(247), K, he);
  c = END(c, hc, num(5));
  return END(CV(247), c, a.z);
}
struct Wk {
  WV hc[NH], cw[NH][50];
  VM m[16];
  Pol y[5], u[4], v, w[5], e;
  alignas(32) u64 ki[8][L], ko[9][16][L], kn[9][4][L];
  Ix ix;
  Box b[NH];
#if EVERY
  Pol u2[4], w2[5];
  alignas(32) u64 ki2[4][L], ko2[9][16][L];
#endif
};
#ifndef PHS
#define PHS(x)
#endif
NI void batch(const Acct &a, Wk &k, Ln *l, Ln *ls, const Ent *nx) {
  int n = a.G + 7 >> 3, o = 32 * (6 + a.t);
  WV K[NH], kw[NH][NW], x0[NH], c0[NH], c1[NH];
  const u64 HI_ = 1ull << 63;
  auto hash = [&](int b, int e) {
    for (; b < e; b++)
      for (int h = 0; h < NH; h++) {
        WV *w = k.cw[h] + 2 * b;
        for (int i = 0; i < LB; i++) {
          if (nx) __builtin_prefetch(nx[NH * i + h].e + o + 64 * b - 32, 0, 2);
          if (b < 4)
            __builtin_prefetch(l[h].e[i] + 64 * b);
          else if (b < 16)
            __builtin_prefetch((b & 1 && ls ? ls : l)[h].o[i] + 32 * (b - 4 & ~1), 1, 2);
        }
        if (b < 15)
          cq(k.hc[h], b ? k.hc[h] : CV(246), w[0], w[1], sp(0), sp(64), sp(b == 14 ? 2 : 0));
        else if (b < 25)
          cq(c1[h], b > 15 ? c1[h] : CV(9), w[0], w[1], sp(1), sp(b < 24 ? 64 : 32), sp(b == 15 ? 1 : b == 24 ? 2 : 0));
        else
          cq(k.hc[h], CV(9), k.hc[h], c1[h], sp(0), sp(64), sp(12));
      }
  };
  auto prf = [&](u64 *r, u64(*ko)[16][L]) {
    for (int i = 0; i < 9; i++) {
      for (int j = 0; j < L; j++) k.kn[i][0][j] = i | 31 << 8;
      kecL(r, k.kn[i][0], ko[i][0], 0, HI_);
    }
  };
  // encrypts m under key k.ix with the noise in ko; all ones in the lanes where the result differs from c
  auto enc = [&](u64(*ko)[16][L], Pol *u, Pol *w, const VM *m) __attribute__((always_inline)) {
    drain();
    for (int j = 0; j < 4; j++) cbd(ko[j][0], u[j]), fwd(u[j][0]), fwd(u[j][1]);
    if (n > 1)
      rows<0, 5>(a.A, n, k.ix, u, w);
    else
      rows<1, 5>(a.A, 1, k.ix, u, w);
    V bad = dup(0);
    for (int j = 0; j < 5; j++) {
      cbd(ko[4 + j][0], k.e);
      inv1<16>(w[j][0]);
      inv1<16>(w[j][1]);
      if (j < 4) {
        if (MUT != 4 || j != 2) bad = bad | dif<11>(w[j], k.e, k.y[j]);
        continue;
      }
      for (int g = 0; g < 16; g++) FOR(f, 16, k.e[f & 1][8 * g + f / 2] += shl<15 - f>(m[g]) >> 15 & dup(1665));
      if (MUT != 5) bad = bad | dif<5>(w[j], k.e, k.y[j]);
    }
    return bad;
  };
  U nb[NH];
  PHS("u");
  for (int h = 0; h < NH; h++)
    for (int i = 0; i < 49; i++) k.cw[h][i] = ldw(l[h].e, o + 32 * i);
  for (int j = 0; j < 4; j++) unp<11>(k.cw[0][11 * j].x, k.y[j], k.u[j]), fwd(k.u[j][0]), fwd(k.u[j][1]);
  unp<5>(k.cw[0][44].x, k.y[4], k.v);
  PHS("keys");
  V ix = dup(0);
  VM *w = k.w[0][0];
  auto T_ = [&](const WV &x, long h) {
    U y = sp(TOY ? (1 << TOY) - 1 : -1), z = sp(TOY ? 0 : -1);
    return ltm(x.x[4] & y, l[h].n) & eqm((x.x[5] | x.x[6] | x.x[7] | x.x[3] >> 24 ^ a.fmt) & z, sp(0));
  };
  {
    U bs[NH] = {};
    WV e0[NH], R[NH], r0[NH] = {};
    VM m[4][16], tk[2];
    for (int h = 0; h < NH; h++) e0[h] = ldw(l[h].e, 0), x0[h] = c0[h] = a.z;
    memset(k.m, 0, sizeof k.m);
    int d = 0, hb = 0; // G of key i runs under the hash of c and the tests of earlier keys
    auto test = [&] {
      for (int r = 0; r < 4; r++) k2w(k.ko[d & 3][r], K[0].x + 2 * r, 8), k2w(k.ko[d & 3][4 + r], R[0].x + 2 * r, 8);
      U t[NH];
#if EVERY
      drain();
      for (int r = 0; r < 4; r++) w2k(R[0].x + 2 * r, 8, k.ki2[r]);
      prf(k.ki2[0], k.ko2);
      mkix(k.ix, dup(d), n);
      V bad = enc(k.ko2, k.u2, k.w2, m[d & 3]);
      v2w(bad, bad, nb, 1);
      for (long h = 0; h < NH; h++) {
        U q = t[h] = ~bs[h] & (~nb[h] | sp(-!d)); // the first valid key, else key 0
        bs[h] |= ~nb[h];
        UR for (int j = 0; j < 8; j++) r0[h].x[j] ^= (r0[h].x[j] ^ K[h].x[j]) & q;
      }
#else
      WV he = spw(a.S + 1024 * SK * n + 64 * d + 32);
      for (long h = 0; h < NH; h++) {
        WV c, x = e0[h] ^ hdr(a, K[h], he, k.hc[h], c);
        U s = T_(x, h), q = t[h] = ~bs[h] & (s | sp(-!d)); // the first key that passes, else key 0
        bs[h] |= s;
        UR for (int j = 0; j < 8; j++) x0[h].x[j] ^= (x0[h].x[j] ^ x.x[j]) & q, c0[h].x[j] ^= (c0[h].x[j] ^ c.x[j]) & q,
            r0[h].x[j] ^= (r0[h].x[j] ^ R[h].x[j]) & q;
      }
#endif
      w2v(t, 1, tk);
      V q = tk[0];
      ix = ix ^ (ix ^ dup(d)) & q;
      UR for (int j = 0; j < 16; j++) k.m[j] ^= (k.m[j] ^ m[d & 3][j]) & q;
      d++;
    };
    for (int i = 0; i < a.G; i++) {
      PHS("keys");
      if (i % KC == 0) keys(a.S + 128 * SK * i, k.u, w);
      inv1<16>(k.w[i % KC][0]);
      inv1<16>(k.w[i % KC][1]);
      msg(k.w[i % KC], k.v, m[i & 3]);
      const u64 *hk = (u64 *)(a.S + 1024 * SK * n + 64 * i);
      for (int r = 0; r < 4; r++) {
        v2k(m[i & 3] + 4 * r, k.ki[r]);
        for (int j = 0; j < L; j++) k.ki[4 + r][j] = hk[r];
      }
      PHS("hc");
      kecL(k.ki[0], k.ki[4], k.ko[i & 3][0], 6 | HI_, 0);
      int e = hb < 18 ? hb + 8 : 26, u = e - hb;
      hash(hb, e);
      for (hb = e; e > 25 && d < i && (u += 3) < 9;) test();
      drain();
    }
    hash(hb, 26);
    while (d < a.G) test();
    PHS("dec");
    if (!EVERY) {
      for (int r = 0; r < 4; r++) w2k(r0[0].x + 2 * r, 8, k.ki[r]);
      prf(k.ki[0], k.ko);
    }
    mkix(k.ix, ix, n);
    for (int i = 8; i < 8 * (6 + a.nv); i++) selu(a.w + i * n, k.ix, n, kw[0][0].x + i, 8 * NW);
    if (EVERY)
      for (int h = 0; h < NH; h++) x0[h] = e0[h] ^ hdr(a, r0[h], kw[h][1], k.hc[h], c0[h]), nb[h] = ~bs[h];
  }
  if (MUT == 12) {
    i16 z;
    memcpy(&z, &ix, 2);
    volatile u8 y = a.A[z * 64][0];
  }
  U ki[NH];
  v2w(ix, dup(0), ki, 1);
  auto tail = [&](int h, Box &b, U key) {
    const WV *q = kw[h], &x = x0[h], &c = c0[h], &hc = k.hc[h];
    const Ln &e = l[h];
    WV j = J(x, 0), g[2], r, hr, pk[4];
    U av, ok = (MUT == 6 ? sp(-1) : eqm(END(q[2], num(5), j).x[0] & a.g - 1, q[5].x[0])) &
               (MUT == 7 ? sp(-1) : eqm(j.x[3] >> 24, sp(a.fmt)));
    pkj(a, q + 6, q[3], q[4], j, pk);
    ok &= at(e, x.x[4], x.x[5] | x.x[6] | x.x[7], g);
    U y = ok; // one tail, pk tested under each avk
    r = MID(CV(247), c, g[0]);
    b.pk = ldw(e.e, 96) ^ END(r, num(7));
    U m = mine(a, b.pk, pk, av);
    if (MUT != 8)
      y &= m;
    else
      b.pk = pk[0];
    hr = END(MID(CV(242), q[1], b.pk), END(MID(q[2], num(11), j), b.pk));
    r = ldw(e.e, 32) ^ END(r, num(6));
    y &= box(a, e, r, hc, b);
    if (MUT != 9) y &= eqw(b.j, j);
    if (MUT != 3) y &= eqw(b.f[0], g[0]);
    fin(a, r, b, hr, y, sp(1), key, av);
  };
  for (int h = 0; h < NH; h++) {
    PHS("tail");
    tail(h, k.b[h], ki[h]);
    if (!ls) continue;
    const WV &hc = k.hc[h];
    const Ln &e = l[h];
    Box s;
    WV g[2], r, hr, pk[4];
    U ok, av;
    PHS("sent");
    WV w[7];
    for (int y = 0; y < a.G / a.g; y++) {
      Box u, &b = y ? u : s;
      WV d = MID(CV(247), spw(a.o + 7 * y), hc);
      r = ldw(e.e, 64) ^ END(d, num(1));
      {
        WV z = ldw(e.e, 0) ^ END(CV(247), r, a.z);
        ok = at(e, z.x[4], z.x[5] | z.x[6] | z.x[7], g);
        hr = ldw(e.e, 128) ^ END(d, g[0], num(2));
        r = MID(CV(247), r, g[0]);
        b.pk = ldw(e.e, 96) ^ END(r, num(7));
        r = ldw(e.e, 32) ^ END(r, num(6));
        ok &= box(a, e, r, hc, b) & eqw(b.f[0], g[0]);
      }
      fin(a, r, b, hr, ok, sp(0), sp(y), sp(0));
      if (y) join(a, s, u);
      for (int i = 1; i < 3 + a.nv; i++) {
        d = spw(a.o + 7 * y + i);
        UR for (int z = 0; z < 8; z++) w[i].x[z] = y ? w[i].x[z] ^ (w[i].x[z] ^ d.x[z]) & b.ok : d.x[z];
      }
    }
    pkj(a, w + 3, w[1], w[2], s.j, pk);
    U m = eqm(s.j.x[3] >> 24, sp(a.fmt + 128)) & mine(a, s.pk, pk, av);
    s.x.x[1] = m & 1;
    s.x.x[6] = av & m;
    put(a, s, s.ok, ls[h]);
  } // pk once, for the vr whose row passed
  PHS("enc");
  if (!EVERY) {
    V bad = enc(k.ko, k.u, k.w, k.m);
    v2w(bad, bad, nb, 1);
  }
  for (int h = 0; h < NH; h++) put(a, k.b[h], k.b[h].ok & ~nb[h], l[h]);
}
// for each entry one row for all trials (key: its number) and one for Sent (key: the vr's number; sent = 0: none). n = 0 wipes THIS thread's work space: call it in each thread. Returns 0, all rows zero, if a body has more than MAXN pairs (the header test then has under 124 bits): the caller must use a plain reader.
#define MAXN 4095
NI void burn() {
  char b[1 << 17];
  memset(b, 0, sizeof b);
  __asm__ volatile("" ::"r"(b) : "memory");
}
static int entries(const Acct &a, const Ent *es, long n, Row *recv, Row *sent) {
  static thread_local Wk k;
  static thread_local Row z;
  for (long i = 0; i < n; i++)
    if (es[i].n > MAXN) return memset(recv, 0, n * sizeof z), sent && memset(sent, 0, n * sizeof z), 0;
  if (!n) {
    memset(&k, 0, sizeof k);
    z = {};
    burn();
#if ISA == 'n' && !defined NOASM
    memset(&kq, 0, sizeof kq);
#endif
  }
#if ISA == 'n'
  __asm__ volatile(
      "movi v0.8h,#127,lsl #8;sqshl v0.8h,v0.8h,#8" ::
          : "v0"); // sets the sticky saturation flag FPSR.QC up front, so that its value does not depend on the data
#ifndef __APPLE__
  if (getauxval(AT_HWCAP) >> 24 & 1) __asm__ volatile("msr s3_3_c4_c2_5,%0" ::"r"(1L << 24)); // DIT, left on
#endif
#endif
  if (sent && !a.nv) memset(sent, 0, n * sizeof z), sent = 0;
  WV *pt = 0;
  const u8 *tp = 0;
  u32 tn = 0;
  for (long i = 0, m; i < n; i = m) {
    for (m = i + 1; m < n && m < i + L && (es[m].pr == es[i].pr || (es[m].n | es[i].n) < 512);)
      m++; // a long body has batches of its own
    Ln l[NH], s[NH];
    int one = L > 1 && es[i].n > 32;
    for (int j = 0; j < L; j++) {
      long y = i + j < m ? i + j : m - 1;
      one &= es[y].pr == es[i].pr && es[y].n == es[i].n;
      Ln &q = l[j % NH];
      q.e[j / NH] = es[y].e;
      q.pr[j / NH] = es[y].pr;
      q.c[j / NH] = es[y].n;
      q.o[j / NH] = (u8 *)(i + j < m ? recv + y : &z);
      s[j % NH].o[j / NH] = (u8 *)(i + j < m ? sent + y : &z);
    }
    if (one && (tp != es[i].pr || tn != es[i].n)) {
      free(pt);
      tp = es[i].pr;
      tn = es[i].n;
      pt = (WV *)aligned_alloc(64, 64L * (tn + 8));
      for (u32 j = 0; j < tn; j += LB) {
        const u8 *q[LB];
        for (int z = 0; z < LB; z++) q[z] = tp + 64L * (j + z < tn ? j + z : 0);
        pt[j / LB * 2] = ldw(q, 0);
        pt[j / LB * 2 + 1] = ldw(q, 32);
      }
    }
    for (int h = 0; h < NH; h++) memcpy(&l[h].n, l[h].c, 4 * LB), l[h].pt = one ? pt : 0;
    batch(a, k, l, sent ? s : 0, m + L <= n ? es + m : 0);
  }
  free(pt);
  return 1;
}
#undef CV
} // namespace fs
