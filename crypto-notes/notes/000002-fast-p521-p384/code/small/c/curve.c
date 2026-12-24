/* The operations of fastp.h. */
#include "comb.h"
#include "fastp.h"
#include "routines.h"
#include <stddef.h>
#include <string.h>

static const char *const parameters[2][5] = { /* p, n, b, and x and y of G */
  {"fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff",
   "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
   "b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef",
   "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7",
   "3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f"},
  {"1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
   "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
   "1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
   "a51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
   "051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e"
   "156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00",
   "0c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3db"
   "aa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66",
   "11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662"
   "c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650"}};

/* Columns and tables for PUBLIC, SECRET and ONCE, by curve, and then for fields with lanes, which want eight columns.
 * layouts.c has faster ones for SECRET, which build on this argument for sums that begin at the start 2P.
 *
 * An addition fails for equal x, and a step R ← 2R + T for R = T and for 2R + T = 0. The multiples of one point P of
 * order n never meet these (chapter 6). Take points as the integers that multiply P. Let c be the number of columns,
 * and t the largest column, the sum of 2^(c·v) over all teeth v, with 4t < 3n.
 * - In tables and within a column, the sum or difference of two operands is a sum of ±2^(c·v) over some teeth: not
 *   zero, and at most t < n in size.
 * - 2R + T is odd. With j steps to come it is (2k − n − Σ 2^i·T[i])/2^j, over i < j and with 0 < k < n. That is below n
 *   in size, and for j ≥ 1 below n/2 + t. So it is not a multiple of n.
 * - R − T is 2 − T in the first step: odd, and below n in size. Later it is even and below n/2 + 2t < 2n, so it has to
 *   be zero to fail. Write it as a sum of b[v]·2^(c·v). All b[v] are even, and after i < c steps from the start 2,
 *   b[0] lies in [2^i, 3·2^i]. So it is not zero modulo 2^(c+1).
 * - The doublings that make the teeth have division polynomials as factors of Z, which vanish at points of small order.
 * So neither R nor T is ever the point at infinity; R = −T is no exception for step. Verification can have k = 0.
 * tests/program_test.c checks the conditions for each shape. Should an addition of a sum fail all the same, F is zero
 * and the call fails. Two points can meet, by their maker's choice; verify handles that, and k = 0. */
static const int shapes[2][2][3][2] = {
    {{{6, 8}, {4, 16}, {64, 1}},  /* P-384 */
     {{8, 6}, {8, 8}, {64, 1}}},  /* with lanes */
    {{{8, 8}, {6, 16}, {87, 1}},  /* P-521 */
     {{8, 8}, {8, 11}, {87, 1}}}, /* with lanes */
};

/* The programs, with what they read and leave. "sum" is the point in result. Those of verification count on zero and
 * one from ON_CURVE or SCALARS, and leave T0, T1, start and scale for the next. */
enum {
  PUBLIC_KEY,    /* d; tables of G → x, y */
  ECDH,          /* d; tables of ONCE_COMB → x */
  ECDH_PREPARED, /* d; tables of the peer, their factor in T2 → x */
  SIGN,          /* d, k; e in T2; tables of G → r, s */
  SCALARS,       /* r, s; e in T2 → r in T0, r/2s in T1, e/2s in T2 */
  PREPARED,      /* T1, T2 → digits, for pick */
  PREPARED_SUM,  /* → sum, its F² in T3 */
  ONCE_BOTH,     /* T2 → digits, for pick */
  ONCE_BOTH_SUM, /* T1; tables of ONCE_COMB → sum, its F² in T3 */
  ONCE_KEY,      /* T1; tables of ONCE_COMB → the key's multiple alone, as sum */
  ONCE_G,        /* T2 → digits, for pick */
  ONCE_G_SUM,    /* adds that multiple of G to sum → F² in T3; if that is zero, T2 is zero for equal points */
  COMPARE,       /* r in T0 → X − r·F² in T3, F² in T2 */
  ON_CURVE,      /* x in T0, y in T1, 4b in T3 → 4·(y² − x³ + 3x − b) in T3, the state in plane */
  ONCE_COMB,     /* that state, a factor in T2 → start, scale, and points for write_once */
  ROUTINE_SUM,   /* T1, T2, the key in POINT → sum, its F² in T3 */
  POINT_CHECK,   /* fails unless the point in POINT is on the curve; 4b in T3 */
  TIMES_KEY,     /* T1, the key in POINT → as ONCE_KEY */
  KEY_BY,        /* PUBLIC_KEY, ECDH and SIGN by routines; ECDH_BY finds the point in POINT, a factor in T2 */
  ECDH_BY,
  SIGN_BY
};
enum { ONCE_WORDS = 32 * 22 }; /* the table of a point seen once, in the largest layout */

/* What the types of fastp.h hold. A key has the stamp of its curve, or zero if it is refused. The tables have room for
 * the largest field (tests/program_test.c). */
typedef struct ALIAS { uint64_t w[MEMORY], tables[ONCE_WORDS], piece[PIECE]; } memory;
typedef struct ALIAS { uint64_t tables[28192], stamp; uint8_t point[132]; } key;
typedef struct ALIAS { uint64_t tables[10368], stamp; uint8_t seed[32]; } peer;
typedef char sizes[SIGN_BY < sizeof((curve *)0)->start / sizeof(int) &&
                   sizeof(curve) <= sizeof(fastp_curve) && offsetof(curve, store) % 64 == 0 &&
                   sizeof(memory) + 56 <= sizeof(fastp_work) &&
                   sizeof(key) <= sizeof(fastp_key) && sizeof(peer) <= sizeof(fastp_peer) ? 1 : -1];
#define SLOT_AT(m, i) ((m)->w + SLOT * (i))

/* A field has the same number in all builds: that of its kind, plus 1 for P-521. */
enum { KIND_MULX = 2, KIND_IFMA = 4, KIND_AVX2 = 6, KIND_NEON = 8, KIND_SVE = 10, KIND_WORDS = 12, KIND_NARROW = 14 };
const field *FIXED fastp_fields[] = {
  &fastp_field384, &fastp_field521,
#ifdef FASTP_X86
  [KIND_MULX] = &fastp_mulx384, &fastp_mulx521, &fastp_ifma384, &fastp_ifma521, &fastp_avx2384, &fastp_avx2521,
  [KIND_NARROW] = &fastp_narrow384, &fastp_narrow521,
#endif
#ifdef FASTP_ARM
  [KIND_NEON] = &fastp_neon384, &fastp_neon521, &fastp_sve384, &fastp_sve521, &fastp_words384,
#endif
};

static int choose(int bits, unsigned cpu) {
  int wide = bits == 521;
  (void)cpu;
#ifdef FASTP_X86
  if (cpu & FASTP_IFMA && cpu & FASTP_NARROW && fastp_fields[KIND_NARROW + wide]->run) return KIND_NARROW + wide;
  if (cpu & FASTP_IFMA && fastp_fields[KIND_IFMA + wide]->run) return KIND_IFMA + wide;
  if (cpu & FASTP_MULX && cpu & FASTP_AVX2 && fastp_fields[KIND_AVX2 + wide]->run) return KIND_AVX2 + wide;
  if (cpu & FASTP_MULX && fastp_fields[KIND_MULX + wide]->run) return KIND_MULX + wide;
#endif
#ifdef FASTP_ARM
  if (cpu & FASTP_A64 && cpu & FASTP_SVE2 && fastp_fields[KIND_SVE + wide]->run) return KIND_SVE + wide;
  if (cpu & FASTP_A64 && cpu & FASTP_PAIRS && !wide) return KIND_WORDS;
  if (cpu & FASTP_A64) return KIND_NEON + wide;
#endif
  return wide;
}

/* The routines for BASE and TIMES, by kind of core and curve. One in the fifth place is for verification alone. */
enum { PLAIN, NEOVERSE_N3, NEOVERSE_V2, APPLE, EMERALD, ZEN4, ZEN5, NEOVERSE_V1, SKYLAKE, ZEN3,
       ICE_LAKE, ZEN2, GRANITE, SAPPHIRE, APPLE_M2, SETS };
static const unsigned char sets[SETS][2][5] = {
    [NEOVERSE_N3] = {{r384_core_base_a64h_v2_large},
                     {r521_core_base_a64_v2_large, r521_core_mul_a64_v2}},
    [NEOVERSE_V2] = {{r384_core_base_a64h_v2_large, r384_core_mul_sve2_int}, {r521_core_base_a64_v2_large}},
    [APPLE] = {{r384_core_base_a64h_v2_large, r384_core_mul_a64_v2}, {r521_core_base_a64_v2_large}},
    [EMERALD] = {{0}, {r521_comb, r521_windows}},
    [ZEN4] = {{r384_comb}, {0}},
    [ZEN5] = {{0}, {r521_comb_zen5}},
    [NEOVERSE_V1] = {{0}, {r521_core_base_a64_v2_large}},
    [SKYLAKE] = {{r384_base_adx, r384_times_adx}, {0, r521_times_adx}},
    [ZEN3] = {{0, 0, 0, 0, r384_open_base}, {0, r521avx2_times}},
    [ICE_LAKE] = {{r384_comb}, {0}},
    [ZEN2] = {{0, r384_times_adx, 0, 0, r384_open_base},
              {0, r521avx2_times}},
    [GRANITE] = {{r384_comb}, {0, r521_windows}},
    [SAPPHIRE] = {{r384_comb, r384_times}, {r521_comb, r521_windows}},
    /* [k]P is slower there, and P-521 stores more words that look like addresses, which the M2 follows; M1 and M3 are treated alike */
    [APPLE_M2] = {{r384_core_base_a64h_v2_large}, {0}},
};
/* Some cores drop prefetches of code. There BASE loads so many KiB of its text, which a rare call finds in memory only. */
static const unsigned char ahead[SETS][2] = {[NEOVERSE_N3] = {57, 16}, [NEOVERSE_V2] = {57, 16}, [ZEN4] = {10, 0},
    [ZEN5] = {0, 40}, [NEOVERSE_V1] = {0, 16}};
extern const uint64_t fastp_text384[], fastp_text521[];
static const uint64_t *text_of(const curve *c) {
#if defined(FASTP_ARM)
  return c->bits == 384 ? fastp_text384 : fastp_text521;
#elif defined(FASTP_X86)
  if (c->bits == 384) return IF_IFMA(IF_ASM384(fastp_text384));
  return IF_IFMA(IF_ASM521(fastp_text521));
#else
  (void)c;
  return 0;
#endif
}
#define ROW(name, bits, code, form, stack) {form, stack},
static const struct { int form, stack; } routines[] = {{JAC, 0}, ROUTINES_ARM(ROW) ROUTINES_X86(ROW) ROUTINES_OPEN(ROW)};
enum { POINT = DIGITS_AT / SLOT }; /* routines need no digits, and find their point there */

static int choose_set(int field, unsigned cpu) {
  if (!(cpu & FASTP_TUNED) || field < KIND_MULX) return PLAIN;
#ifdef FASTP_ARM
  if (field / 2 == KIND_SVE / 2) return cpu & FASTP_LANES ? NEOVERSE_V2 : NEOVERSE_N3;
  if (!(cpu & FASTP_PAIRS)) return PLAIN;
  if (cpu & FASTP_LANES) return NEOVERSE_V1;
  return cpu & FASTP_WIDE ? APPLE : APPLE_M2;
#else
  if (field >= KIND_NARROW) return PLAIN;
  if (field / 2 != KIND_IFMA / 2 && cpu & FASTP_SPACED) return PLAIN; /* their loads step, which Emerald and Granite Rapids follow */
  if (field / 2 == KIND_MULX / 2) return SKYLAKE;
  if (field / 2 == KIND_AVX2 / 2) return cpu & FASTP_PAIRS ? ZEN2 : ZEN3;
  if (cpu & FASTP_AVX2) return cpu & FASTP_WIDE ? ZEN5 : ZEN4;
  if (cpu & FASTP_SHORT) return GRANITE; /* under load the comb is the faster [k]G */
  if (cpu & FASTP_PACED) return SAPPHIRE;
  return cpu & FASTP_MIXED ? EMERALD : ICE_LAKE;
#endif
}

static int set_of(const curve *c) { return c->method ? PLAIN : choose_set(c->field, (unsigned)c->constants[CPU]); }
static int byte_of(enum code code) { return code - BASE + 2; }
static int routine(const curve *c, enum code code) { return c->constants[CHOICE] >> 8 * byte_of(code) & 255; }

/* Programs depend on the field alone: on whether it can have routines, and on whether they divide. BASE then gives HOM. */
static int routed(const curve *c) { return c->field >= KIND_MULX && c->field < KIND_NARROW; }
static int divides(const curve *c) { return c->field / 2 == KIND_IFMA / 2; }

/* With avx2 on P-384, ROUTINE_SUM only adds. The program that multiplies stands before it, and runs on fastp_run_open384. */
enum { OPEN_BYTE = 6, OPEN_WORDS = 13 }; /* the byte of CHOICE, and the length of that program */
static int opens(const curve *c) { return c->constants[CHOICE] >> 8 * OPEN_BYTE & 255; }

/* choice is the word CHOICE. Below the stack of a routine the frame of a signal has room. */
static uint64_t choice(int set, int bits) {
  const unsigned char *r = sets[set][bits == 521];
  uint64_t word = (uint64_t)ahead[set][bits == 521] << 56;
  for (int i = 0; i < 5; i++) word |= (uint64_t)r[i] << 8 * (i + 2);
  for (int i = 0; i < 2; i++)
    if (r[i]) word |= (uint64_t)(routines[r[i]].stack + 64 + 16384 + 4095) / 4096 << 8 * i;
  return word;
}

/* For each field, a hash of what fastp_init_with writes, and of a key and a peer. Curves, keys and peers carry it, so that
 * those stored by another version are refused. tests/program_test.c fails, and prints the new one, when it has changed;
 * to see all fields takes a core with IFMA and check-arm. The bits of cpu are not in it and keep their numbers. */
static const uint64_t stamps[] = {
    0xe4aea07ec1c0526a, /* portable P-384 */
    0x882dccffeca099c1, /* portable P-521 */
    0x2f26c3966ad1b1d1, /* mulx P-384 */
    0x3dd98e1905bd2072, /* mulx P-521 */
    0x5e63af0797fffe7c, /* ifma P-384 */
    0x04f2eb695ba59d33, /* ifma P-521 */
    0x94a2dfed458608b8, /* avx2 P-384 */
    0xeaade838172fb51a, /* avx2 P-521 */
    0x5849f593aceaeea0, /* neon P-384 */
    0x0410ebb9ac450eaa, /* neon P-521 */
    0xff10afa1c0012932, /* sve P-384 */
    0x29867829b8caa2b5, /* sve P-521 */
    0x6a1f96ed92eac998, /* words P-384 */
    0,                  /* no field */
    0x53d6d38772edcb8d, /* ifma128 P-384 */
    0x22a874f56aadd0bb, /* ifma128 P-521 */
};

static uint64_t stamp(const curve *c) { return stamps[c->field] ^ (c->method >> 8) * 0x9e3779b97f4a7c15; }

/* usable returns the curve if fastp_init of this build could have made it, and else null. */
static const curve *usable(const fastp_curve *storage) {
  const curve *c = (const curve *)storage;
  return c->field == choose(c->bits, (unsigned)c->constants[CPU]) && c->stamp == stamp(c) ? c : 0;
}

/* usable_by is usable for the calls that read CHOICE. */
static const curve *usable_by(const fastp_curve *storage) {
  const curve *c = usable(storage);
  return c && c->constants[CHOICE] == choice(set_of(c), c->bits) ? c : 0;
}

static void hex(uint64_t *w, const char *s) {
  memset(w, 0, 72);
  for (size_t n = strlen(s), i = 0; i < n; i++)
    w[i / 16] |= (uint64_t)((s[n - 1 - i] & 15) + (s[n - 1 - i] >> 6) * 9) << i % 16 * 4;
}

static void shift_right(uint64_t *w, int k) {
  for (int i = 0; i < 9; i++) w[i] = w[i] >> k | (i < 8 ? w[i + 1] << (64 - k) : 0);
}

static void word_op(program *p, enum code code, int n, int d, int a, int b) {
  fastp_emit(p, code, n, SLOT * d, SLOT * a, SLOT * b);
}

/* begin opens a program. */
static frame begin(program *p) {
  frame f = {p, FIRST};
  p->top = FIRST;
  fastp_set(f, zero, ZERO);
  fastp_set(f, one, ONE);
  return f;
}

/* scalar reads a number in [1, n − 1]. */
static void scalar(program *p, int slot, int input) {
  fastp_emit(p, LOAD, p->c->size, SLOT * slot, input, 0);
  word_op(p, CHECK, 0, 0, slot, N);
}

/* multiple sets T0, and T1 if both, to the coordinates of [2k]P, for the comb of P and the secret in slot k, and clears
 * its elements. If blind, the comb is a kept one over the factor in T2. If nonce, it inverts slot k modulo n. */
static void multiple(frame f, const shape *s, int k, int blind, int both, int nonce) {
  vec z = slice(result, 2, 4);
  if (s->once && !both && f.p->c->method & 255) { /* the other methods leave x alone */
    fastp_window_points(f.p);
    fastp_window_sum(f.p);
  } else {
    fastp_sum(f.p, s, k, k, result, both, 0);
  }
  if (blind) {
    fastp_factor(f);
    mul(f, z, z, scale);
  }
  /* Elements 8 to top are cleared here, where the stores overlap the inversion, in runs that n can count; the last
   * line clears those below. Units with four lanes may have written back three elements more, and would
   * write back what lies behind a run that does not fill them. */
  int end = (f.p->top + 6) & ~3;
  for (int i = 8; i < end; i += 248) mov(f, ((vec){i, end - i < 248 ? end - i : 248}), zero);
  if (both) {
    add(f, z, z, z); /* over (2F², 2F³), affine finds the same 1/F, and y for N = 2y·F³ */
    fastp_affine(f, elem(result, 0), elem(result, 1), z, 0);
    fastp_get(f, T1, elem(result, 1));
  } else {
    fastp_get(f, T3, elem(z, 0));
    word_op(f.p, CHECK, 0, 0, T3, P);
    fastp_invert(f.p, T3, T3, P, 0);
    if (nonce) fastp_invert(f.p, k, k, N, 0); /* next to the other, so that a machine can do both at once */
    fastp_set(f, elem(z, 0), T3);
    mul(f, elem(result, 0), elem(result, 0), elem(z, 0));
  }
  fastp_get(f, T0, elem(result, 0));
  mov(f, ((vec){1, 8}), zero);
}

/* by_routine runs a routine on the scalar in slot k. It leaves the coordinates below p from WORK on, X and Y also in r, and
 * returns their form. */
static int by_routine(frame f, enum code code, int k, vec r) {
  word_op(f.p, code, byte_of(code), WORK, k, POINT);
  static const int order[] = {0, 2, 1}; /* at no constant stride, which the prefetcher of Granite Rapids would follow */
  for (int i = 0; i < 3; i++) word_op(f.p, REDUCE, 0, WORK + order[i], WORK + order[i], P);
  for (int i = 0; i < 3; i++)
    if (order[i] < r.n) fastp_set(f, elem(r, order[i]), WORK + order[i]);
  return code == BASE && divides(f.p->c) ? HOM : JAC;
}

/* ask asks for the code of a division; the other routines do that themselves. */
static void ask(program *p, enum code code) {
  if (divides(p->c)) fastp_emit(p, ASK, 1 + (code == PAIR), 0, 0, 0);
}

/* divided is affine where a division gives x. If k is a nonce, T1 gets R/k. */
static void divided(frame f, enum code code, int k, enum code division) {
  vec z = elem(result, 0);
  ask(f.p, division);
  int form = by_routine(f, code, k, slice(result, 0, 0));
  word_op(f.p, CHECK, 0, 0, WORK + 2, P);
  if (form == JAC) {
    fastp_set(f, z, WORK + 2);
    sqr(f, z, z);
    fastp_get(f, WORK + 2, z);
  }
  mov(f, ((vec){1, code == TIMES ? 15 : 8}), zero); /* with what scale_point has left */
  if (division == PAIR) {
    word_op(f.p, WMUL, f.p->c->words, k, HALF, N); /* k/2, as INVERT gives R/2x */
    word_op(f.p, WADD, 0, WORK + 1, k, ZERO);
  }
  word_op(f.p, division, 1, T0, WORK + 2, WORK);
}

/* affine is multiple by a routine, for [k]P itself. */
static void affine(frame f, enum code code, int k, int both) {
  if (!both && divides(f.p->c)) {
    divided(f, code, k, DIVIDE);
    return;
  }
  vec r = slice(result, 0, 1 + both), z = slice(result, 2, 4);
  ask(f.p, DIVIDE); /* whose code is that of INVERT */
  int form = by_routine(f, code, k, r), last = WORK + 2;
  word_op(f.p, CHECK, 0, 0, last, P);
  fastp_invert(f.p, T3, last, P, 0);
  fastp_set(f, elem(z, 1), T3);
  if (form == JAC) {
    sqr(f, elem(z, 0), elem(z, 1));
    if (both) mul(f, elem(z, 1), elem(z, 1), elem(z, 0));
    mul(f, r, r, slice(z, 0, r.n));
  } else {
    mul(f, r, r, elem(z, 1));
  }
  if (both) fastp_get(f, T1, elem(r, 1));
  fastp_get(f, T0, elem(r, 0));
  mov(f, ((vec){1, code == TIMES ? 15 : 8}), zero);
}

/* scale_point brings the point over the factor in T2. */
static void scale_point(frame f) {
  vec r = slice(result, 0, 2);
  fastp_factor(f);
  for (int i = 0; i < 2; i++) fastp_set(f, elem(r, i), POINT + i);
  mul(f, r, r, scale);
  for (int i = 0; i < 2; i++) fastp_get(f, POINT + i, elem(r, i));
  word_op(f.p, WADD, 0, POINT + 2, T2, ZERO);
}

/* projective turns the coordinates in r into (X, N, F², F³). */
static void projective(frame f, int form, vec r) {
  add(f, elem(r, 1), elem(r, 1), elem(r, 1));
  vec z = take(&f, 1);
  mov(f, z, elem(r, 2));
  sqr(f, elem(r, 2), z);
  mul(f, elem(r, 3), elem(r, 2), z);
  if (form == HOM) {
    mul(f, elem(r, 0), elem(r, 0), z);
    mul(f, elem(r, 1), elem(r, 1), elem(r, 2));
  }
}

/* pages is the n of the END behind a routine. */
static int pages(enum code code) { return code - BASE + 2; }

/* join adds second to result → F² in T3; if that is zero, T2 is zero for equal points. */
static void join_points(frame f) {
  vec raised = {FIRST, 2}; /* both points are brought over the product of their F */
  f.next = FIRST + 4;
  mul(f, raised, slice(second, 0, 2), slice(result, 2, 4));
  mul(f, slice(result, 0, 2), slice(result, 0, 2), slice(second, 2, 4));
  mul(f, slice(result, 2, 4), slice(result, 2, 4), slice(second, 2, 4));
  fastp_get(f, T3, elem(result, 2));
  word_op(f.p, CHECK, 0, 0, T3, P);
  sub(f, elem(second, 0), elem(raised, 1), elem(result, 1));
  fastp_get(f, T2, elem(second, 0));
  level(f, elem(result, 0), elem(result, 1), elem(raised, 0), elem(raised, 1), elem(result, 2), elem(result, 3), 1);
  fastp_get(f, T3, elem(result, 2));
}

/* on_curve fails unless the point in POINT is on the curve; T3 holds 4b. */
static void on_curve(frame f) {
  vec xn = slice(result, 0, 2), squares = slice(result, 2, 4), x = elem(xn, 0), n = elem(xn, 1);
  vec t = elem(squares, 0), off = elem(squares, 1), b = elem(second, 0), three = elem(second, 1);
  fastp_set(f, x, POINT);
  fastp_set(f, n, POINT + 1);
  fastp_set(f, b, T3);
  add(f, n, n, n);
  add(f, three, one, one);
  add(f, three, three, one);
  sqr(f, squares, xn);
  add(f, x, x, x);
  sub(f, t, t, three);
  sub(f, off, off, b);
  mul(f, t, t, x);
  sub(f, off, off, t);
  sub(f, off, off, t); /* (2y)² − 4b − 4·(x³ − 3x) */
  fastp_get(f, T3, off);
  word_op(f.p, WADD, 0, T3, T3, ONE);
  word_op(f.p, WADD, 0, T1, ONE, ONE);
  word_op(f.p, CHECK, 0, 0, T3, T1);
}

/* on_secret writes PUBLIC_KEY, ECDH or ECDH_PREPARED, by routines or not. */
static void on_secret(program *p, int i, int by) {
  const curve *c = p->c;
  enum code code = i == ECDH ? TIMES : BASE;
  frame f = begin(p);
  scalar(p, T0, 0);
  if (by) {
    if (code == TIMES) scale_point(f);
    affine(f, code, T0, i == PUBLIC_KEY);
  } else {
    word_op(p, WMUL, c->words, T0, HALF, N);
    multiple(f, &c->shapes[i == ECDH ? ONCE : SECRET], T0, i == ECDH_PREPARED, i == PUBLIC_KEY, 0);
  }
  fastp_emit(p, STORE, c->size, 0, SLOT * T0, 0);
  if (i == PUBLIC_KEY) fastp_emit(p, STORE, c->size, c->size, SLOT * T1, 0);
  fastp_emit(p, END, by ? pages(code) : 1, 0, 0, 0);
}

/* sign writes SIGN. WMUL works in place: the call's copies of RR and HALF become d·R and k/2. */
static void sign(program *p, int by) {
  const curve *c = p->c;
  frame f = begin(p);
  scalar(p, T0, 0);
  word_op(p, WMUL, c->words, RR, T0, N);
  scalar(p, T0, 1);
  int pair = by && divides(c), s = pair ? T3 : T1;
  if (!pair) word_op(p, WMUL, c->words, HALF, T0, N);
  if (pair) divided(f, BASE, T0, PAIR);
  else if (by) affine(f, BASE, T0, 0);
  else multiple(f, &c->shapes[SECRET], HALF, 0, 0, 1); /* HALF becomes R/k */
  word_op(p, REDUCE, 0, T0, T0, N); /* r */
  word_op(p, WMUL, c->words, RR, T0, N);
  word_op(p, REDUCE, 0, T2, T2, N);
  word_op(p, WADD, 0, s, RR, T2);
  word_op(p, REDUCE, 0, s, s, N);
  if (!pair && by) fastp_invert(p, HALF, HALF, N, 0); /* R/k */
  word_op(p, WMUL, c->words, T1, pair ? T3 : HALF, N); /* s = (e + r·d)/k */
  word_op(p, CHECK, 0, 0, T0, N);
  word_op(p, CHECK, 0, 0, T1, N);
  fastp_emit(p, STORE, c->size, 0, SLOT * T0, 0);
  fastp_emit(p, STORE, c->size, c->size, SLOT * T1, 0);
  fastp_emit(p, END, by ? pages(BASE) : 1, 0, 0, 0);
}

static void write_programs(curve *c, program *p) {
  const shape *once = &c->shapes[ONCE];
  for (int i = PUBLIC_KEY; i <= SIGN; i++) {
    c->start[i] = p->length;
    if (i == SIGN) sign(p, 0);
    else on_secret(p, i, 0);
  }
  frame f = {p, FIRST};

  c->start[SCALARS] = p->length;
  begin(p);
  scalar(p, T0, 0);
  scalar(p, T1, 1);
  fastp_invert(p, T1, T1, N, 1);
  word_op(p, REDUCE, 0, T2, T2, N);
  word_op(p, WMUL, c->words, T2, T1, N);
  word_op(p, WMUL, c->words, T1, T0, N);
  fastp_emit(p, END, 0, 0, 0, 0);

  c->start[PREPARED] = p->length;
  c->start[PREPARED_SUM] = fastp_sum(p, &c->shapes[PUBLIC], T2, T1, result, 0, 0);
  fastp_get(f, T3, elem(result, 2));
  fastp_emit(p, END, 0, 0, 0, 0);

  c->start[ONCE_BOTH] = p->length;
  c->start[ONCE_BOTH_SUM] = fastp_sum(p, &c->shapes[ALONE], T2, T1, result, 0, once);
  fastp_get(f, T3, elem(result, 2));
  fastp_emit(p, END, 0, 0, 0, 0);

  c->start[ONCE_KEY] = p->length;
  fastp_sum(p, once, T1, T1, result, 1, 0);
  fastp_emit(p, END, 0, 0, 0, 0);

  c->start[ONCE_G] = p->length;
  c->start[ONCE_G_SUM] = fastp_sum(p, &c->shapes[ALONE], T2, T2, second, 1, 0);
  join_points(f);
  fastp_emit(p, END, 0, 0, 0, 0);

  c->start[COMPARE] = p->length;
  fastp_set(f, elem(second, 0), T0);
  mul(f, elem(second, 0), elem(second, 0), elem(result, 2));
  sub(f, elem(second, 0), elem(result, 0), elem(second, 0));
  fastp_get(f, T3, elem(second, 0));
  fastp_get(f, T2, elem(result, 2));
  fastp_emit(p, END, 0, 0, 0, 0);

  c->start[ON_CURVE] = p->length;
  vec y = elem(result, 2); /* off of plane_enter, then less 4b */
  begin(p);
  f.next = plane.at + plane.n;
  fastp_set(f, elem(result, 0), T0);
  fastp_set(f, elem(result, 1), T1);
  add(f, elem(result, 1), elem(result, 1), elem(result, 1));
  fastp_plane_enter(f, slice(plane, 4, 8), result, y);
  fastp_set(f, elem(result, 3), T3);
  sub(f, y, y, elem(result, 3));
  fastp_get(f, T3, y);
  fastp_emit(p, END, 0, 0, 0, 0);

  c->start[ONCE_COMB] = p->length;
  c->made = fastp_new_comb(p, once, 0, 1);
  fastp_emit(p, END, 0, 0, 0, 0);

  c->start[ROUTINE_SUM] = p->length;
  f.next = FIRST;
  if (routed(c)) {
    for (int i = T1; i <= T2; i++) { /* SCALARS leaves halves */
      word_op(p, WADD, 0, i, i, i);
      word_op(p, REDUCE, 0, i, i, N);
    }
    if (c->field == KIND_AVX2) {
      word_op(p, BASE, OPEN_BYTE, WORK, T2, POINT);
      word_op(p, TIMES, OPEN_BYTE, POINT, T1, POINT);
      for (int i = 0; i < 6; i++) word_op(p, REDUCE, 0, (i < 3 ? WORK : POINT) + i % 3, (i < 3 ? WORK : POINT) + i % 3, P);
      fastp_emit(p, END, 0, 0, 0, 0);
      c->start[ROUTINE_SUM] += OPEN_WORDS;
      for (int i = 0; i < 3; i++) {
        fastp_set(f, elem(second, i), WORK + i);
        fastp_set(f, elem(result, i), POINT + i);
      }
      projective(f, JAC, second);
      projective(f, JAC, result);
    } else {
      int form1 = by_routine(f, BASE, T2, slice(second, 0, 3));
      projective(f, form1, second);
      int form2 = by_routine(f, TIMES, T1, slice(result, 0, 3));
      projective(f, form2, result);
    }
    join_points(f);
  }
  fastp_emit(p, END, 0, 0, 0, 0);

  c->start[POINT_CHECK] = p->length;
  if (routed(c)) on_curve(begin(p));
  fastp_emit(p, END, 0, 0, 0, 0);

  c->start[TIMES_KEY] = p->length;
  if (routed(c)) {
    word_op(p, WADD, 0, T3, T1, T1);
    word_op(p, REDUCE, 0, T3, T3, N);
    int form3 = by_routine(f, TIMES, T3, slice(result, 0, 3));
    projective(f, form3, result);
  }
  fastp_emit(p, END, 0, 0, 0, 0);

  for (int i = KEY_BY; i <= SIGN_BY; i++) {
    c->start[i] = p->length;
    if (!routed(c)) fastp_emit(p, END, 0, 0, 0, 0);
    else if (i == SIGN_BY) sign(p, 1);
    else on_secret(p, i - KEY_BY, 1);
  }

  if (!(c->method & 255)) return;
  fastp_window_constants(c, p->op + p->length); /* they stand before the program for the tables */
  p->length += 27;
  c->windows_at = (uint64_t)p->length;
  c->windows_made = (uint64_t)fastp_window_tables(p);
  fastp_emit(p, END, 0, 0, 0, 0);
}

/* execute runs a program, and drops COLD. */
static int execute(const curve *c, const uint64_t *op, memory *m, const uint64_t *tables, const uint8_t *in0,
                   const uint8_t *in1, uint8_t *out) {
  fastp_clear_x18();
  int status = field_of(c)->run(op, m->w, tables, in0, in1, out);
  m->w[PACE] &= ~(uint64_t)COLD;
  return status;
}

static int run(const curve *c, int program, memory *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1,
               uint8_t *out) {
  for (int i = 0; i < 256; i += 8) __builtin_prefetch(c->store + c->start[program] + i);
  return execute(c, c->store + c->start[program], m, tables, in0, in1, out);
}

/* factor sets T2 to 2^256 plus the seed, if any. Over a factor that the peer cannot foresee, it cannot give the form of
 * an address to a word that the key selects: Apple's M2 would load from it, whatever DIT says. It can still make
 * an x-coordinate zero. */
static void factor(memory *m, const uint8_t *seed) {
  fastp_set_bytes(SLOT_AT(m, T2), seed, seed ? 32 : 0);
  SLOT_AT(m, T2)[4] = 1;
}

/* enter leaves the state of the public point in T0 and T1 in plane, or fails if that is not on the curve. If bare,
 * it copies the point to POINT, where on_curve will check it. */
static int enter(const curve *c, memory *m, const uint8_t *seed, int bare) {
  uint64_t t[9];
  if (!fastp_sub(t, SLOT_AT(m, T0), SLOT_AT(m, P)) || !fastp_sub(t, SLOT_AT(m, T1), SLOT_AT(m, P))) return 1;
  memcpy(SLOT_AT(m, T3), c->b, 72);
  factor(m, seed);
  if (bare) {
    memcpy(SLOT_AT(m, POINT), SLOT_AT(m, T0), 16 * SLOT);
    memcpy(SLOT_AT(m, POINT + 2), SLOT_AT(m, ONE), 72);
    return 0;
  }
  run(c, ON_CURVE, m, 0, 0, 0, 0);
  return !is_zero(SLOT_AT(m, T3));
}

/* comb_of writes the comb of that point, if there is a shape. */
static int comb_of(const curve *c, memory *m, const shape *s, uint64_t *tables, const uint8_t *seed) {
  if (enter(c, m, seed, !s)) return 1;
  if (!s) return 0;
  if (s->once && seed && c->windows_at) {
    const uint64_t *at = c->store + c->windows_at;
    execute(c, at, m, 0, 0, 0, 0);
    fastp_write_windows(c, m->w, tables);
    memcpy(SLOT_AT(m, T1), at - 27, 72);
    memcpy(SLOT_AT(m, SQUARE), at - 18, 72);
    memcpy(SLOT_AT(m, ONES), at - 9, 72);
  } else if (s->once) {
    run(c, ONCE_COMB, m, 0, 0, 0, 0);
    fastp_write_once(c, m->w, tables, c->made);
  } else {
    program p = {c, m->piece, m->w, 0, 0};
    fastp_new_comb(&p, s, tables, seed != 0);
  }
  return 0;
}

static int comb_of_bytes(const curve *c, memory *m, const shape *s, uint64_t *tables, const uint8_t *point,
    const uint8_t *seed) {
  fastp_set_bytes(SLOT_AT(m, T0), point, c->size);
  fastp_set_bytes(SLOT_AT(m, T1), point + c->size, c->size);
  return comb_of(c, m, s, tables, seed);
}

/* memory_of finds the cache lines in w, and fills in the constants. */
static memory *memory_of(const curve *c, fastp_work *w) {
  memory *m = (memory *)(w->opaque + (-(uintptr_t)w->opaque / 8 & 7));
  memcpy(m->w, c->constants, sizeof c->constants);
  return m;
}

/* given moves a bit of cpu to its place in PACE. */
enum { IFMA_AT, AVX2_AT = 5, PACED_AT, WIDE_AT, SPACED_AT = 9, SHORT_AT, MIXED_AT = 13 };
enum { TO_PACED, TO_WIDE, TO_SPACED = 3, TO_PAIRED, TO_WIDE_PAIR = 7, TO_RUNS };
typedef char places_fit[FASTP_IFMA >> IFMA_AT == 1 && FASTP_AVX2 >> AVX2_AT == 1 && FASTP_PACED >> PACED_AT == 1 && FASTP_WIDE >> WIDE_AT == 1 && FASTP_SPACED >> SPACED_AT == 1
    && FASTP_SHORT >> SHORT_AT == 1 && FASTP_MIXED >> MIXED_AT == 1 && PACED >> TO_PACED == 1 && WIDE >> TO_WIDE == 1
    && SPACED >> TO_SPACED == 1 && PAIRED >> TO_PAIRED == 1 && WIDE_PAIR >> TO_WIDE_PAIR == 1 && RUNS >> TO_RUNS == 1 ? 1 : -1];
static uint64_t given(uint64_t cpu, int from, int to) { return (cpu >> from & 1) << to; }
/* also adds it to a pace that may have it. */
static uint64_t also(uint64_t pace, uint64_t cpu, int from, int to) {
  return (pace & ~((uint64_t)1 << to)) | ((pace >> to | cpu >> from) & 1) << to;
}

/* The same for calls on kept tables, which are short. */
static memory *memory_for_tables(const curve *c, fastp_work *w) {
  memory *m = memory_of(c, w);
  if (c->bits == 521) m->w[PACE] = also(m->w[PACE], c->constants[CPU], SHORT_AT, TO_WIDE);
  m->w[PACE] = also(m->w[PACE], c->constants[CPU], MIXED_AT, c->bits == 384 ? TO_WIDE : TO_PACED);
  if (c->bits == 384) m->w[PACE] &= ~(uint64_t)PACED; /* too short to lower the clock */
  return m;
}

/* The same for calls of routines. */
static memory *memory_for_routines(const curve *c, fastp_work *w, uint64_t more) {
  memory *m = memory_of(c, w);
  if (divides(c)) m->w[PACE] |= NO_LOOPS | more | given(c->constants[CPU], MIXED_AT, TO_RUNS);
  return m;
}

/* The same for calls of G. With MIXED the routine is paced as the tables are: else [k]P behind it lowers the clock. */
static memory *memory_for_base(const curve *c, fastp_work *w) {
  if (!routine(c, BASE)) return memory_for_tables(c, w);
  memory *m = memory_for_routines(c, w, NO_INVERT);
  m->w[PACE] = also(m->w[PACE], c->constants[CPU], MIXED_AT, TO_PACED);
  return m;
}

static uint64_t pace(unsigned cpu) {
  return COLD | given(cpu, PACED_AT, TO_PACED) | given(cpu, WIDE_AT, TO_WIDE) | given(cpu, SPACED_AT, TO_SPACED);
}

/* new_shape lays out a comb, and sets its offset among the constants. */
static void new_shape(curve *c, int kind) {
  const field *f = field_of(c);
  const int *given = shapes[c->bits == 521][f->unit == 1][kind]; /* lanes have elements side by side */
  shape *s = &c->shapes[kind];
  const int *other = fastp_layout(c);
  int laid = kind == SECRET && other;
  if (laid) given = other;
  s->join = laid ? given[2] : FROM_START;
  s->shift = laid ? given[3] : 0;
  s->columns = given[0];
  s->count = given[1];
  s->teeth = (c->bits + s->columns - 1) / s->columns;
  s->secret = kind != PUBLIC;
  s->sides = kind == PUBLIC ? 2 : 1;
  s->once = kind == ONCE;
  s->offset = OFFSET + kind;
  for (int m = 0; m < s->count; m++) {
    int teeth = (m + 1) * (s->teeth + !!s->shift) / s->count - m * (s->teeth + !!s->shift) / s->count;
    s->at[m + 1] = s->at[m] + (f->entry << (teeth - 1));
  }
  int started = s->join == FROM_START;
  /* With spare places the sum of two combs begins at the top too; ALONE reads the start. Without them anyone could
   * make its first step fail, and verification slow. */
  if (kind == PUBLIC && other && s->columns * (s->teeth - 1) >= c->bits - 1) s->join = FROM_TOP;
  if (!s->once) s->at[s->count + 1] = s->at[s->count] + started * f->entry * (s->secret ? f->least : 1); /* the start */

  uint64_t *offset = c->constants + SLOT * s->offset, power[9] = {0};
  int places = s->columns * s->teeth;
  offset[places / 64] = (uint64_t)1 << places % 64;
  fastp_sub(offset, offset, c->constants + SLOT * N);
  shift_right(offset, 1);
  if (kind == PUBLIC) memcpy(c->constants + SLOT * BARE, offset, 72);
  if (started) power[s->columns / 64] = (uint64_t)1 << s->columns % 64;
  if (s->shift) { /* half of 2^shift is taken off, and the sign of that tooth is + in the last column alone */
    power[0] = (uint64_t)1 << (s->shift - 1);
    offset[places / 64] |= (uint64_t)1 << (places % 64 + s->columns - 1);
  }
  fastp_sub(offset, offset, power);
}

#ifndef FASTP_METHOD
#define FASTP_METHOD 0 /* tests run under the others too */
#endif
int fastp_init(fastp_curve *c, fastp_work *w, int bits, unsigned cpu) {
  return fastp_init_with(c, w, bits, cpu, FASTP_METHOD);
}

int fastp_init_with(fastp_curve *storage, fastp_work *w, int bits, unsigned cpu, unsigned method) {
  curve *c = (curve *)storage;
  const char *const *text = parameters[bits == 521];
  uint64_t *k = c->constants;
  memset(c, 0, offsetof(curve, store));
  if ((bits != 384 && bits != 521) || (method & 255) > (unsigned)fastp_chains() || method >> 8 > FASTP_COMB_FOURS >> 8) return 1;
  c->method = method;
  c->field = choose(bits, cpu);
  c->bits = bits;
  c->size = (bits + 7) / 8;
  c->words = (bits + 63) / 64;
  c->limbs = (bits + 6) / 60 + 1;
  int steps = (129 * bits - 110 + 55) / 56; /* f = ±1 if 56·steps ≥ 129·bits − 110 (chapter 7): 883 or 1,199 */
  c->passes = (steps + 59) / 60;
  hex(k + SLOT * P, text[0]);
  hex(k + SLOT * N, text[1]);
  hex(c->b, text[2]);
  for (int i = 0; i < 2; i++) { /* ON_CURVE takes 4b */
    fastp_add(c->b, c->b, c->b);
    fastp_reduce(c->b, c->b, k + SLOT * P);
  }
  fastp_new_modulus(k + SLOT * P, 0, c->limbs);
  fastp_new_modulus(k + SLOT * N, 64 * c->words - 1, c->limbs); /* INVERT gives R/2x for the R by which WMUL divides */
  fastp_power_of_two(k + SLOT * HALF, 64 * c->words - 1, k + SLOT * N);
  fastp_power_of_two(k + SLOT * RR, 128 * c->words, k + SLOT * N);
  k[SLOT * ONE] = 1;
  k[CPU] = cpu;
  k[MODE] = cpu & (FASTP_DIT | FASTP_SB | FASTP_PAIRS);
  k[PACE] = pace(cpu);
  k[CHOICE] = choice(set_of(c), bits);
  fastp_add(k + SLOT * HALF_Y, k + SLOT * P, k + SLOT * ONE); /* 1/2 modulo p, since points hold 2y */
  shift_right(k + SLOT * HALF_Y, 1);
  for (int kind = PUBLIC; kind <= ONCE; kind++) new_shape(c, kind);
  c->shapes[ALONE] = c->shapes[PUBLIC];
  c->shapes[ALONE].sides = 1;
  c->shapes[ALONE].join = FROM_START;

  program p = {c, c->store, 0, 0, 0};
  write_programs(c, &p);
  memory *m = memory_of(c, w);
  c->base[PUBLIC] = (p.length + 7) & ~7;
  c->base[SECRET] = (c->base[PUBLIC] + c->shapes[PUBLIC].at[c->shapes[PUBLIC].count + 1] + 7) & ~7;
  for (int i = PUBLIC; i <= SECRET; i++) {
    hex(SLOT_AT(m, T0), text[3]);
    hex(SLOT_AT(m, T1), text[4]);
    comb_of(c, m, &c->shapes[i], c->store + c->base[i], 0);
  }
  c->stamp = stamp(c);
  return 0;
}

/* drain pushes the caller's copy of a key out of the queue of stores, from which Zen 3 and 4 may hand it to a load of an
 * address (chapter 13). Calls on keys and nonces begin with it, and it follows the digest. */
static inline void drain(void) {
#ifdef FASTP_X86
  uint64_t word;
  __asm__ volatile(".rept 64\n\tmovq %1, %0\n\t.endr" : "=m"(word) : "r"((uint64_t)0) : "memory");
#endif
}

int fastp_public_key(const fastp_curve *storage, fastp_work *w, uint8_t *point, const uint8_t *d) {
  drain();
  const curve *c = usable_by(storage);
  if (!c) return 1;
  memory *m = memory_for_base(c, w);
  if (routine(c, BASE)) return run(c, KEY_BY, m, text_of(c), d, 0, point);
  return run(c, PUBLIC_KEY, m, c->store + c->base[SECRET], d, 0, point);
}

/* clear runs END 1, for calls that have read a seed but run no program that clears. */
static void clear(const curve *c, memory *m) {
  static const uint64_t end[] = {END | 1 << 8};
  execute(c, end, m, 0, 0, 0, 0);
}

static int refuse(const curve *c, uint8_t *shared) {
  memset(shared, 0, (size_t)c->size);
  return 1;
}

static int run_if(int wanted, const curve *c, int program, memory *m) { return wanted && run(c, program, m, 0, 0, 0, 0); }

/* Without a routine for TIMES the doublings come first, on public data, and make a small comb (chapter 4). */
int fastp_ecdh(const fastp_curve *storage, fastp_work *w, uint8_t *shared, const uint8_t *d,
    const uint8_t *point, const uint8_t *seed) {
  drain();
  const curve *c = usable_by(storage);
  if (!c) return 1;
  memory *m = routine(c, TIMES) ? memory_for_routines(c, w, NO_INVERT) : memory_of(c, w);
  if (!seed || comb_of_bytes(c, m, routine(c, TIMES) ? 0 : &c->shapes[ONCE], m->tables, point, seed)
      || run_if(routine(c, TIMES), c, POINT_CHECK, m)) {
    clear(c, m);
    return refuse(c, shared);
  }
  return run(c, routine(c, TIMES) ? ECDH_BY : ECDH, m, m->tables, d, 0, shared);
}

int fastp_prepare_peer(const fastp_curve *storage, fastp_work *w, fastp_peer *to, const uint8_t *point,
    const uint8_t *seed) {
  const curve *c = usable(storage);
  peer *k = (peer *)to;
  k->stamp = 0;
  if (!c || !seed) {
    memset(k->seed, 0, 32);
    return 1;
  }
  for (int i = 0; i < 32; i++) k->seed[i] = (uint8_t)opaque(seed[i]); /* memmove would leave it in registers */
  memory *m = memory_of(c, w);
  k->stamp = comb_of_bytes(c, m, &c->shapes[SECRET], k->tables, point, k->seed) ? 0 : c->stamp;
  clear(c, m); /* first, since a loader that binds memset now saves the registers on the stack */
  if (!k->stamp) memset(k->seed, 0, 32);
  memset(m->w + FIELD_AT, 0, 8 * (MEMORY - FIELD_AT)); /* the seed follows from the powers of the factor */
  return !k->stamp;
}

int fastp_ecdh_prepared(const fastp_curve *storage, fastp_work *w, uint8_t *shared, const uint8_t *d,
    const fastp_peer *from) {
  drain();
  const curve *c = usable(storage);
  if (!c) return 1;
  const peer *k = (const peer *)from;
  if (k->stamp != c->stamp) return refuse(c, shared);
  memory *m = memory_for_tables(c, w);
  factor(m, k->seed);
  return run(c, ECDH_PREPARED, m, k->tables, d, 0, shared);
}

/* digest_of sets T2 to the leftmost bits of the digest, as many as n has, by a program made from its length. */
static void digest_of(const curve *c, memory *m, const uint8_t *digest, size_t length) {
  int n = length < (size_t)c->size ? (int)length : c->size;
  uint64_t op[2] = {LOAD | (uint64_t)n << 8 | (SLOT * T2) << 16, END};
  execute(c, op, m, 0, digest, 0, 0);
  drain();
  if (8 * n > c->bits) shift_right(SLOT_AT(m, T2), 8 * n - c->bits);
}

int fastp_sign(const fastp_curve *storage, fastp_work *w, uint8_t *signature, const uint8_t *d, const uint8_t *k,
               const uint8_t *digest, size_t length) {
  drain();
  const curve *c = usable_by(storage);
  if (!c) return 1;
  memory *m = memory_for_base(c, w);
  if (!routine(c, BASE)) m->w[PACE] = also(m->w[PACE], c->constants[CPU], IFMA_AT, TO_PAIRED);
  m->w[PACE] = also(m->w[PACE], c->constants[CPU], AVX2_AT, TO_WIDE_PAIR); /* AMD; it lowers the clock of Intel's cores */
  digest_of(c, m, digest, length);
  if (routine(c, BASE)) return run(c, SIGN_BY, m, text_of(c), d, k, signature);
  return run(c, SIGN, m, c->store + c->base[SECRET], d, k, signature);
}

static int scalars(const curve *c, memory *m, const uint8_t *digest, size_t length, const uint8_t *signature) {
  digest_of(c, m, digest, length);
  return run(c, SCALARS, m, 0, signature, signature + c->size, 0);
}

/* compare compares the x-coordinate of the sum with r, and with r + n if that is below p. It refuses F = 0. */
static int compare(const curve *c, memory *m) {
  for (uint64_t *r = SLOT_AT(m, T0); fastp_in_range(r, SLOT_AT(m, P)); fastp_add(r, r, SLOT_AT(m, N))) {
    run(c, COMPARE, m, 0, 0, 0, 0);
    if (is_zero(SLOT_AT(m, T3))) return is_zero(SLOT_AT(m, T2));
  }
  return 1;
}

/* apart sums the multiples of G and of the key, which alone cannot fail, and adds them with care. It fails if the sum is
 * the point at infinity. T1 is not zero. */
static int apart(const curve *c, memory *m) {
  uint64_t *u2 = SLOT_AT(m, T1);
  run(c, ONCE_KEY, m, m->tables, 0, 0, 0);
  if (is_zero(SLOT_AT(m, T2))) return 0; /* e = 0 */
  run(c, ONCE_G, m, 0, 0, 0, 0);
  fastp_pick(c, m->w, &c->shapes[ALONE], c->store + c->base[PUBLIC], c->store + c->base[PUBLIC]);
  if (run(c, ONCE_G_SUM, m, 0, 0, 0, 0)) return 1;
  if (!is_zero(SLOT_AT(m, T3))) return 0;
  if (!is_zero(SLOT_AT(m, T2))) return 1; /* the sum is the point at infinity */
  fastp_add(u2, u2, u2);                  /* the two points are equal */
  fastp_reduce(u2, u2, SLOT_AT(m, N));
  run(c, ONCE_KEY, m, m->tables, 0, 0, 0);
  return 0;
}

/* sums says whether BASE serves verification too. On P-521 with IFMA the two routines in a row lower the clock. */
static int sums(const curve *c) { return c->field != KIND_IFMA + 1 && routine(c, BASE); }

/* sum_by sums by routines, with the comb of G if there is none for BASE. It fails if a routine or an addition does. */
static int sum_by(const curve *c, memory *m) {
#if defined(FASTP_X86) && !defined(FASTP_NO_ASM384)
  if (opens(c)) fastp_run_open384(c->store + c->start[ROUTINE_SUM] - OPEN_WORDS, m->w, 0, 0, 0, 0);
#endif
  if (sums(c) || opens(c)) return run(c, ROUTINE_SUM, m, text_of(c), 0, 0, 0);
  run(c, TIMES_KEY, m, 0, 0, 0, 0);
  run(c, ONCE_G, m, 0, 0, 0, 0);
  fastp_pick(c, m->w, &c->shapes[ALONE], c->store + c->base[PUBLIC], c->store + c->base[PUBLIC]);
  return run(c, ONCE_G_SUM, m, 0, 0, 0, 0);
}

int fastp_verify(const fastp_curve *storage, fastp_work *w, const uint8_t *point, const uint8_t *digest, size_t length,
                 const uint8_t *signature) {
  const curve *c = usable_by(storage);
  if (!c) return 1;
  memory *m = sums(c) && routine(c, TIMES) ? memory_for_routines(c, w, 0) : memory_of(c, w);
  if (routine(c, TIMES) || opens(c)) {
    m->w[PACE] = also(m->w[PACE], c->constants[CPU], MIXED_AT, TO_RUNS);
    if (comb_of_bytes(c, m, 0, 0, point, 0) || run(c, POINT_CHECK, m, 0, 0, 0, 0)) return 1;
    if (scalars(c, m, digest, length, signature)) return 1;
    if (!is_zero(SLOT_AT(m, T2)) && !sum_by(c, m) && !is_zero(SLOT_AT(m, T3))) return compare(c, m);
    m = memory_of(c, w); /* inconclusive */
  }
  if (comb_of_bytes(c, m, &c->shapes[ONCE], m->tables, point, 0) || scalars(c, m, digest, length, signature)) return 1;
  run(c, ONCE_BOTH, m, 0, 0, 0, 0);
  fastp_pick(c, m->w, &c->shapes[ALONE], c->store + c->base[PUBLIC], c->store + c->base[PUBLIC]);
  run(c, ONCE_BOTH_SUM, m, m->tables, 0, 0, 0);
  if (!is_zero(SLOT_AT(m, T3))) return compare(c, m);
  if (apart(c, m)) return 1; /* inconclusive: a multiple of the key met one of G */
  return compare(c, m);
}

int fastp_prepare_key(const fastp_curve *storage, fastp_work *w, fastp_key *to, const uint8_t *point) {
  const curve *c = usable(storage);
  key *k = (key *)to;
  k->stamp = 0;
  if (!c) return 1;
  memmove(k->point, point, 2 * (size_t)c->size);
  memory *m = memory_of(c, w);
  k->stamp = comb_of_bytes(c, m, &c->shapes[PUBLIC], k->tables, k->point, 0) ? 0 : c->stamp;
  return !k->stamp;
}

int fastp_verify_prepared(const fastp_curve *storage, fastp_work *w, const fastp_key *from, const uint8_t *digest,
                          size_t length, const uint8_t *signature) {
  const curve *c = usable(storage);
  if (!c) return 1;
  const key *k = (const key *)from;
  memory *m = memory_for_tables(c, w);
  if (c->bits == 521) m->w[PACE] = also(m->w[PACE], c->constants[CPU], SHORT_AT, TO_PACED); /* long enough to lower the clock */
  m->w[PACE] = also(m->w[PACE], c->constants[CPU], MIXED_AT, TO_PACED); /* there on P-384 too */
  if (k->stamp != c->stamp || scalars(c, m, digest, length, signature)) return 1;
  run(c, PREPARED, m, 0, 0, 0, 0);
  fastp_pick(c, m->w, &c->shapes[PUBLIC], c->store + c->base[PUBLIC], k->tables);
  run(c, PREPARED_SUM, m, 0, 0, 0, 0);
  if (!is_zero(SLOT_AT(m, T3))) return compare(c, m);
  /* Inconclusive (chapter 8): a multiple of G has met one of the key. Whoever can aim at this knows the private key. */
  return fastp_verify(storage, w, k->point, digest, length, signature);
}

#include "public.h"
