/* What results do not show: the blinding, the choice of a machine, and refusals that no input is known to reach. */
#include "oracle.h"
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

static const field *real;
static int watched;          /* the program at which meddle acts */
static void (*act)(uint64_t *w);
static int verdict;          /* if not zero, what that program returns */
static int runs;
static uint64_t paces[2];    /* PACE in the first run, and in the last */

static int meddle(const uint64_t *program, uint64_t *w, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1,
                  uint8_t *out) {
  int here = program == c->store + c->start[watched];
  paces[runs++ > 0] = w[PACE];
  if (here && act) act(w);
  int status = real->run(program, w, tables, in0, in1, out);
  if (watched == ONCE_G_SUM && (program == c->store + c->start[ONCE_BOTH_SUM] || program == c->store + c->start[ROUTINE_SUM])) memset(w + SLOT * T3, 0, 72); /* undecided */
  return here && verdict ? verdict : status;
}

static number seen;
static void read_factor(uint64_t *w) { memcpy(&seen, w + SLOT * T2, sizeof seen); }
static void vanish(uint64_t *w) { /* X = F = 0, as after equal x-coordinates */
  real->run((uint64_t[]){op(FILL, 1, at(result.at), at(zero.at), 0), op(FILL, 2, at(result.at + 2), at(zero.at), 0), END},
            w, 0, 0, 0, 0);
}
static void vanish_all(uint64_t *w) { real->run((uint64_t[]){op(FILL, 4, at(result.at), at(zero.at), 0), END}, w, 0, 0, 0, 0); }
static void no_tables(uint64_t *w) { /* and no start */
  memset(((memory *)w)->tables, 0, sizeof m.tables);
  real->run((uint64_t[]){op(FILL, 2, at(start.at), at(zero.at), 0), END}, w, 0, 0, 0, 0);
}

static uint8_t d[66], point[132], rs[132], x[66], blind[32];
static fastp_key prepared;
static fastp_peer friend;

/* The factor is 2^256 plus the seed, and each byte of the seed changes the first and the last entry of the tables. */
static void test_seed(void) {
  static fastp_peer other;
  const uint64_t *once = memory_of(c, &work)->tables;
  uint64_t first[ONCE_WORDS];
  number want = single_bit(256);
  for (int i = 0; i < 32; i++) want.w[i / 8] |= (uint64_t)blind[31 - i] << i % 8 * 8;
  act = read_factor;
  for (watched = set_of(c) ? ECDH_PREPARED : ONCE_COMB; watched >= ECDH_PREPARED; watched -= ONCE_COMB - ECDH_PREPARED) {
    seen = nought;
    fastp_ecdh(&storage, &work, x, d, point, blind), memcpy(first, once, sizeof first);
    fastp_ecdh_prepared(&storage, &work, x, d, &friend);
    if (!equal(seen, want)) FAIL("the factor of program %d", watched);
  }
  static fastp_extra more;
  uint8_t xy[132];
  fastp_extend(&storage, &more);
  seen = nought, watched = ONCE_COMB;
  if (fastp_multiply(&storage, &more, &work, xy, d, point, blind) || !equal(seen, want)) FAIL("the factor of multiply");
  seen = nought, watched = ECDH_BY;
  fastp_ecdh(&storage, &work, x, d, point, blind);
  if (routine(c, TIMES) && !equal(seen, want)) FAIL("the factor of the routine");
  act = 0, watched = 0;
  for (int i = 0; i < 32; i++) {
    blind[i] ^= 128;
    fastp_prepare_peer(&storage, &work, &other, point, blind);
    fastp_ecdh(&storage, &work, x, d, point, blind);
    blind[i] ^= 128;
    int ends[2] = {c->shapes[SECRET].at[c->shapes[SECRET].count] - 8, c->shapes[ONCE].at[c->shapes[ONCE].count] - 8};
    if (!memcmp(other.opaque, friend.opaque, 64) || !memcmp(other.opaque + ends[0], friend.opaque + ends[0], 64) ||
        (!set_of(c) && (!memcmp(once, first, 64) || !memcmp(once + ends[1], first + ends[1], 64))))
      FAIL("byte %d of the seed changes nothing", i);
  }
}

/* If a denominator were zero, a good signature is refused. */
static void test_zero(void) {
  watched = ONCE_G_SUM, verdict = 1;
  if (fastp_verify(&storage, &work, point, d, 48, rs) != 1) FAIL("a failed sum is taken");
  watched = ROUTINE_SUM;
  if (fastp_verify(&storage, &work, point, d, 48, rs)) FAIL("verify does not go on behind the routines");
  watched = COMPARE, verdict = 0, act = vanish;
  if (fastp_verify(&storage, &work, point, d, 48, rs) != 1) FAIL("verify takes 0 = r·0");
  if (fastp_verify_prepared(&storage, &work, &prepared, d, 48, rs) != 1) FAIL("verify_prepared takes 0 = r·0");
  /* Under e = r·d the two multiples are equal, and verify could go on without the sum. */
  number n = *slot(N), e, r;
  uint8_t digest[66], equals[132];
  fastp_set_bytes(e.w, d, c->size), fastp_set_bytes(r.w, rs, c->size);
  e = times(e, r, n);
  for (int i = c->bits; i < 8 * c->size; i++) e = sum(e, e);
  to_bytes(digest, e, c->size);
  if (fastp_sign(&storage, &work, equals, d, d, digest, (size_t)c->size)) FAIL("sign");
  watched = ONCE_G_SUM, act = vanish_all;
  if (fastp_verify(&storage, &work, point, digest, (size_t)c->size, equals) != 1) FAIL("the sum is not checked");
  /* Tables of zeros have equal x-coordinates. */
  static fastp_curve flat;
  static fastp_peer nobody;
  static const uint8_t zeros[132];
  flat = storage, nobody = friend;
  memset(((curve *)&flat)->store + c->base[SECRET], 0, 8 * (size_t)c->shapes[SECRET].at[c->shapes[SECRET].count]);
  memset(((peer *)&nobody)->tables, 0, sizeof((peer *)0)->tables);
  watched = ECDH, act = no_tables;
  for (int i = set_of(c) ? 3 : 0; i < 4; i++) { /* routines have their own tables */
    memset(equals, 7, 132);
    int status = i == 0   ? fastp_public_key(&flat, &work, equals, d)
                 : i == 1 ? fastp_sign(&flat, &work, equals, d, d, d, 48)
                 : i == 2 ? fastp_ecdh(&storage, &work, equals, d, point, blind)
                          : fastp_ecdh_prepared(&storage, &work, equals, d, &nobody);
    if (status != 1 || memcmp(equals, zeros, (size_t)c->size << (i < 2))) FAIL("call %d takes a zero denominator", i);
  }
  act = 0;
}

/* Only the first run of a call asks for the code. Calls on kept tables are short, and not paced on P-384. FASTP_SHORT makes
 * them wide on P-521, and paced under a key. FASTP_MIXED makes them wide on P-384, paced on P-521 and under
 * a key, and paces the routines. */
static void test_pace(void) {
  uint64_t cpu = c->constants[CPU], was = c->constants[PACE];
  uint8_t out[132];
  for (unsigned bits = 0; bits < 8 && !set_of(c); bits++) {
    uint64_t usual = SPACED | (bits & 1 ? PACED : 0), kept = c->bits == 384 ? SPACED : usual | (bits & 2 ? WIDE : 0);
    if (bits & 4) kept |= c->bits == 384 ? WIDE : PACED;
    c->constants[CPU] = (cpu & ~(uint64_t)(FASTP_SHORT | FASTP_MIXED)) | (bits & 2 ? FASTP_SHORT : 0) | (bits & 4 ? FASTP_MIXED : 0);
    c->constants[PACE] = usual | COLD;
    for (int call = 0; call < 6; call++) {
      runs = 0;
      int status = call == 0   ? fastp_ecdh(&storage, &work, out, d, point, blind)
                   : call == 1 ? fastp_verify(&storage, &work, point, d, 48, rs)
                   : call == 2 ? fastp_sign(&storage, &work, out, d, d, d, 48)
                   : call == 3 ? fastp_verify_prepared(&storage, &work, &prepared, d, 48, rs)
                   : call == 4 ? fastp_public_key(&storage, &work, out, d)
                               : fastp_ecdh_prepared(&storage, &work, out, d, &friend);
      uint64_t want = call < 2 ? usual : kept;
      if (call == 3 && ((c->bits == 521 && bits & 2) || bits & 4)) want |= PACED;
      if (call == 2 && cpu & FASTP_IFMA) want |= PAIRED;
      if (call == 2 && cpu & FASTP_AVX2) want |= WIDE_PAIR;
      if (status || paces[0] != (want | COLD) || (runs > 1 && paces[1] != want)) FAIL("PACE in call %d", call);
    }
  }
  c->constants[CPU] = cpu;
  c->constants[PACE] = was;
  runs = 0, fastp_public_key(&storage, &work, out, d);
  if (routine(c, BASE) && !(cpu & FASTP_MIXED) && (paces[0] ^ was) & PACED) FAIL("BASE is paced without MIXED");
  if (!divides(c) || !routine(c, BASE) || !routine(c, TIMES) || c->bits != 521) return;
  uint64_t lean = NO_LOOPS | NO_INVERT, spaced = cpu & FASTP_MIXED ? RUNS : 0;
  const uint64_t more[] = {lean | spaced, spaced, lean | spaced | PACED, lean | spaced | PACED};
  for (int call = 0; call < 4; call++) {
    runs = 0;
    int status = call == 0   ? fastp_ecdh(&storage, &work, out, d, point, blind)
                 : call == 1 ? fastp_verify(&storage, &work, point, d, 48, rs)
                 : call == 2 ? fastp_sign(&storage, &work, out, d, d, d, 48)
                             : fastp_public_key(&storage, &work, out, d);
    if (status || paces[0] != (was | more[call])) FAIL("PACE in call %d of a routine", call);
  }
}

/* ordinate sets y to a root of x³ − 3x + b + off, if there is one. */
static int ordinate(number *y, number x, number off) {
  number p = *slot(P), b, square, three = {{3}};
  memcpy(b.w, c->b, 72);
  b = times(b, inverse((number){{4}}, p), p); /* the curve keeps 4b */
  square = plus(plus(times(minus(times(x, x, p), three, p), x, p), b, p), off, p);
  *y = unity;
  for (int i = c->bits; i >= 2; i--) {
    *y = times(*y, *y, p);
    if (bit(sum(p, unity), i)) *y = times(*y, square, p);
  }
  return equal(times(*y, *y, p), square);
}

/* Points that miss the curve's equation, as ON_CURVE has it, in one word only. */
static void test_near(void) {
  static fastp_key none;
  number p = *slot(P), quarter = inverse((number){{4}}, p), u = unity, y;
  uint8_t near[132];
  for (int i = 0; i < c->words; i++) {
    while (!ordinate(&y, u, times(quarter, single_bit(64 * i), p))) u = sum(u, unity);
    to_bytes(near, u, c->size), to_bytes(near + c->size, y, c->size);
    if (fastp_prepare_key(&storage, &work, &none, near) != 1) FAIL("a point off the curve in word %d", i);
  }
}

/* No nonce is known for an x-coordinate from n on, or of 0. So such points take the place of G, under the nonce 1. */
static void test_r(int from_n) {
  if (set_of(c)) return; /* routines have their own tables */
  static fastp_curve other;
  number n = *slot(N), u = from_n ? sum(n, unity) : nought, y, e = {{5}}, key, want;
  uint8_t k[66] = {0}, digest = 5, got[132], bytes[132] = {0};
  k[c->size - 1] = 1;
  while (!ordinate(&y, u, nought)) u = sum(u, unity);
  other = storage;
  memory *w = memory_of(c, &work);
  memcpy(SLOT_AT(w, T0), u.w, 72), memcpy(SLOT_AT(w, T1), y.w, 72);
  if (comb_of(c, w, &c->shapes[SECRET], ((curve *)&other)->store + c->base[SECRET], 0)) FAIL("not on the curve");
  fastp_set_bytes(key.w, d, c->size);
  want = difference(u, n);
  if (from_n) to_bytes(bytes, want, c->size), to_bytes(bytes + c->size, plus(e, times(key, want, n), n), c->size);
  if (fastp_sign(&other, &work, got, d, k, &digest, 1) != !from_n || memcmp(got, bytes, 2 * (size_t)c->size)) FAIL("r");
}

/* What was prepared before is refused after a refusal. */
static void test_again(void) {
  static fastp_curve none;
  if (fastp_init(&none, &work, c->bits + 1, 0) != 1) FAIL("init");
  if (fastp_prepare_key(&none, &work, &prepared, point) != 1 || fastp_prepare_peer(&none, &work, &friend, point, blind) != 1 ||
      fastp_verify_prepared(&storage, &work, &prepared, d, 48, rs) != 1 || fastp_ecdh_prepared(&storage, &work, x, d, &friend) != 1)
    FAIL("what a refused curve has prepared is taken");
  fastp_prepare_peer(&storage, &work, &friend, point, blind);
  if (fastp_prepare_peer(&storage, &work, &friend, point, 0) != 1 || fastp_ecdh_prepared(&storage, &work, x, d, &friend) != 1)
    FAIL("a peer without a seed is taken");
  if (memcmp(((peer *)&friend)->seed, (uint8_t[32]){0}, 32)) FAIL("a refused peer keeps its seed");
  uint8_t out[132], kept[132];
  memset(out, 7, 132), memset(kept, 7, 132);
  if (!(fastp_sign(&none, &work, out, d, d, d, 48) & fastp_public_key(&none, &work, out, d) &
        fastp_ecdh(&none, &work, out, d, point, blind) & fastp_ecdh_prepared(&none, &work, out, d, &friend)) ||
      memcmp(out, kept, 132))
    FAIL("a refused curve is taken, or changes the output");
  static struct { fastp_peer p; uint8_t behind; } last = {.behind = 7};
  if (fastp_prepare_peer(&storage, &work, &last.p, rs, blind) != 1 || fastp_prepare_peer(&storage, &work, &last.p, rs, 0) != 1 ||
      last.behind != 7)
    FAIL("a refused peer");
  memset(&work, 7, sizeof work);
  fastp_prepare_peer(&storage, &work, &friend, point, blind);
  for (int i = FIELD_AT; i < MEMORY; i++)
    if (memory_of(c, &work)->w[i]) FAIL("prepare_peer leaves an element");
}

/* The bits of cpu are stored in curves and read by the assembly. */
typedef char bits_of_cpu[FASTP_IFMA == 1 && FASTP_MULX == 2 && FASTP_A64 == 4 && FASTP_DIT == 8 && FASTP_SB == 16 &&
    FASTP_AVX2 == 32 && FASTP_PACED == 64 && FASTP_WIDE == 128 && FASTP_PAIRS == 256 &&
    FASTP_SPACED == 512 && FASTP_SHORT == 1024 && FASTP_SVE2 == 2048 && FASTP_MIXED == 8192 &&
    FASTP_NARROW == 16384 ? 1 : -1];

static void test_choice(void) {
  for (unsigned cpu = 0; cpu < 32768; cpu++) {
    const char *want = "portable";
#if defined(__x86_64__) && !defined(FASTP_NO_ASM)
    if (cpu & 3) want = cpu & 1 ? (cpu & 16384 ? "ifma128" : "ifma") : cpu & 32 ? "avx2" : "mulx";
#elif defined(__aarch64__) && !defined(FASTP_NO_ASM)
    if (cpu & 4) want = cpu & 2048 ? "sve" : cpu & 256 && c->bits == 384 ? "words" : "neon";
#endif
    int got = choose(c->bits, cpu);
    if (strcmp(fastp_fields[got]->name, want) || got % 2 != (c->bits == 521)) FAIL("cpu %u chooses field %d", cpu, got);
  }
  if (c->constants[PACE] != ((c->constants[CPU] >> 6 & 11) | 4)) FAIL("PACE");
  if (c->constants[MODE] != (c->constants[CPU] & (8 | 16 | 256))) FAIL("MODE");
  if (56 * 60 * c->passes < 129 * c->bits - 110 || 60 * c->limbs < c->bits + 6) FAIL("INVERT is short (chapter 7)");
  if ((c->base[PUBLIC] | c->base[SECRET]) % 8) FAIL("tables off the cache lines");
  for (int i = 1; i <= 80; i++) {
    static struct { __attribute__((aligned(64))) uint64_t skew[80]; fastp_work w; } room;
    if (memory_of(c, (fastp_work *)(room.skew + i))->w != room.skew + (i + 7) / 8 * 8) FAIL("the memory is off the cache lines");
  }
  program p = {c, memset(m.piece, 0, sizeof m.piece), m.w, PIECE - 64, 0};
  if (fastp_emit(&p, REPEAT, 1, 0, 0, 0), p.length != 1) FAIL("a loop may be cut");
}

/* A machine stops at an instruction that it does not know, but for the one of x86-64 that has all. */
static void test_unknown(machine *run, int code) {
  int status;
  fflush(stdout);
  if (!fork()) _exit((m.w[CHOICE] = 0, run((uint64_t[]){op(code, 1, 0, 0, 0), END, END}, m.w, 0, 0, 0, 0))); /* some take a second word */
  wait(&status);
  if (WIFSIGNALED(status) ? WTERMSIG(status) != SIGILL && WTERMSIG(status) != SIGTRAP : WEXITSTATUS(status) < 99) /* cover.c */
    FAIL("instruction %d runs", code);
}

static void test(int steps) {
  field f = *field_of(c);
  (void)steps;
  test_choice();
#if defined(__x86_64__) || defined(__aarch64__)
  static const uint8_t pads[2][4] = {{0xf3, 0x0f, 0x1e, 0xfa}, {0x5f, 0x24, 0x03, 0xd5}}; /* endbr64, bti c */
  if (c->field >= KIND_MULX && memcmp((const void *)f.run, pads[c->field >= KIND_NEON && c->field < KIND_NARROW], 4)) FAIL("no landing pad");
#endif
  int ifma = c->field / 2 == KIND_IFMA / 2, last = f.last;
  for (int code = TWICE; code <= (ifma ? LESS : ASK + 1); code++)
    if (code > last || (code > STEP && code < PLUS && last >= PLUS)) test_unknown(f.run, code);
  if (!ifma) test_unknown(f.run, 255);
#ifdef FASTP_X86
  for (int code = SET; c->field == KIND_AVX2 && code <= ASK; code++) test_unknown(fastp_run_open384, code == REPEAT || code == NEXT ? MUL : code);
  if (c->field == KIND_AVX2) fastp_run_open384((uint64_t[]){op(REPEAT, 2, 0, 0, 0), NEXT, END}, m.w, 0, 0, 0, 0);
#endif
  for (int i = 1; i < 66; i++) d[i] = (uint8_t)random_word(), blind[i % 32] = (uint8_t)random_word();
  if (fastp_public_key(&storage, &work, point, d) || fastp_sign(&storage, &work, rs, d, d, d, 48) ||
      fastp_prepare_key(&storage, &work, &prepared, point) || fastp_prepare_peer(&storage, &work, &friend, point, blind))
    FAIL("a call fails");
  real = field_of(c), f.run = meddle, fastp_fields[c->field] = &f;
  test_seed();
  test_pace();
  test_zero();
  fastp_fields[c->field] = real;
  test_near();
  test_r(0);
  test_r(1);
  test_again();
}
