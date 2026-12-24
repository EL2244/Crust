/* orders test|orders|cores: whole calls of the C implementation, which is linked three times: as it stands, once more
 * (names begin with copy_), and with its assembly in the generator's order (plain_). README.md has the comparisons. */
#include "../turns.h"
#include "comb.h"
#include "routines.h"

typedef struct {
  const char *name;
  __typeof__(fastp_init) *init;
  __typeof__(fastp_public_key) *key;
  __typeof__(fastp_ecdh) *ecdh;
  __typeof__(fastp_sign) *sign;
  __typeof__(fastp_verify) *verify;
} build;
#define DECLARE(p)                                                                                          \
  __typeof__(fastp_init) p##fastp_init;                                                                     \
  __typeof__(fastp_public_key) p##fastp_public_key;                                                         \
  __typeof__(fastp_ecdh) p##fastp_ecdh;                                                                     \
  __typeof__(fastp_sign) p##fastp_sign;                                                                     \
  __typeof__(fastp_verify) p##fastp_verify;
#define BUILD(name, p) {name, p##fastp_init, p##fastp_public_key, p##fastp_ecdh, p##fastp_sign, p##fastp_verify}
DECLARE(copy_)
DECLARE(plain_)
static const build builds[] = {BUILD("stored orders", ), BUILD("second copy", copy_), BUILD("generator's order", plain_)};

/* CPU feature words: backends without routines, words that choose routines, and what detection gives on each core. */
typedef struct { const char *name; unsigned cpu; } word;
#ifdef __x86_64__
enum { M = FASTP_MULX, A = M | FASTP_AVX2, I = M | FASTP_IFMA, T = FASTP_TUNED, S = I | T | FASTP_SPACED, NEEDS = I };
static const word backends[] = {{"mulx", M}, {"avx2", A}, {"ifma", I}, {"ifma wide", I | FASTP_WIDE}, {"ifma128", I | FASTP_NARROW}};
static const word routed[] = {{"mulx routine", M | T}, {"avx2 routine", A | T}, {"ifma routine", I | T | FASTP_PACED},
    {"ifma wide routine", I | A | T | FASTP_WIDE}};
static const word cores[] = {{"Cascade Lake", M | T}, {"Zen 2", A | T | FASTP_PAIRS}, {"Zen 3", A | T}, {"Ice Lake", I | T},
    {"Sapphire Rapids", S | FASTP_PACED}, {"Emerald Rapids", S | FASTP_MIXED}, {"Granite Rapids", S | FASTP_SHORT},
    {"Zen 4", I | A | T}, {"Zen 5", I | A | T | FASTP_WIDE}};
#else
enum { A = FASTP_A64, W = A | FASTP_PAIRS, V = W | FASTP_SVE2, T = FASTP_TUNED, NEEDS = FASTP_SVE2 };
static const word backends[] = {{"neon", A}, {"pairs", W}, {"sve", V}};
static const word routed[] = {{"sve routine", V | T | FASTP_LANES}, {"sve routine", V | T}, {"pairs routine", W | T | FASTP_WIDE}};
static const word cores[] = {{"Neoverse N1", A}, {"Neoverse V1", W | T | FASTP_LANES}, {"Neoverse V2", V | T | FASTP_LANES},
    {"Neoverse N3", V | T}, {"Apple M2", W | T}, {"Apple M4", W | T | FASTP_WIDE}};
#endif
#define NAME(name, bits, code, form, stack) #name,
static const char *const routines[] = {"", ROUTINES_ARM(NAME) ROUTINES_X86(NAME) ROUTINES_OPEN(NAME)};
#define EACH(w, list) for (const word *w = list; w < list + sizeof list / sizeof *list; w++)

enum { KEYGEN, ECDH, SIGN, VERIFY, OPS, INPUTS = 64 };
static const char *const ops[OPS] = {"keygen", "ecdh", "sign", "verify"};
static struct { uint8_t d[66], k[66], digest[64], seed[32], result[OPS][132]; } inputs[INPUTS];
typedef struct { const build *b; fastp_curve *c; int op; } form;
static fastp_work work __attribute__((aligned(64)));
static unsigned detected;
static int bits, fenced;

static int runs(unsigned cpu) { return !(cpu & NEEDS & ~detected); }

static fastp_curve *new_curve(const build *b, unsigned cpu) {
  fastp_curve *c = aligned_alloc(64, (sizeof *c + 63) & ~(size_t)63);
  if (b->init(c, &work, bits, cpu | (detected & (FASTP_DIT | FASTP_SB)))) abort();
  if (!fenced) ((curve *)c)->constants[PACE] &= ~(uint64_t)(PACED | SPACED); /* one fence stands in an order */
  return c;
}

/* perform runs a call on input i. Verification is given the digest of input j. */
static int perform(const form *f, int i, int j, uint8_t *out) {
  const uint8_t *peer = inputs[(i + 1) % INPUTS].result[KEYGEN];
  switch (f->op) {
  case KEYGEN: return f->b->key(f->c, &work, out, inputs[i].d);
  case ECDH: return f->b->ecdh(f->c, &work, out, inputs[i].d, peer, inputs[i].seed);
  case SIGN: return f->b->sign(f->c, &work, out, inputs[i].d, inputs[i].k, inputs[i].digest, 64);
  default: return f->b->verify(f->c, &work, inputs[i].result[KEYGEN], inputs[j].digest, 64, inputs[i].result[SIGN]);
  }
}

static void call(void *f) {
  static int i;
  uint8_t out[132];
  i = (i + 1) % INPUTS;
  if (perform(f, i, i, out)) abort();
}

/* draw makes the inputs, and their results by the portable code. */
static void draw(void) {
  form f = {builds, new_curve(builds, 0), 0};
  for (size_t i = 0; i < sizeof inputs; i++) ((uint8_t *)inputs)[i] = (uint8_t)random();
  for (int i = 0; i < INPUTS; i++) {
    if (bits == 521) inputs[i].d[0] &= 1, inputs[i].k[0] &= 1;
    memset(inputs[i].result, 0, sizeof inputs[i].result);
  }
  for (f.op = KEYGEN; f.op < VERIFY; f.op++)
    for (int i = 0; i < INPUTS; i++)
      if (perform(&f, i, i, inputs[i].result[f.op])) abort();
}

static int wrong(const form *f) {
  int count = 0;
  for (int i = 0; i < INPUTS; i++) {
    uint8_t out[132] = {0};
    count += perform(f, i, i, out) || memcmp(out, inputs[i].result[f->op], 132)
        || (f->op == VERIFY && !perform(f, i, (i + 1) % INPUTS, out));
  }
  return count;
}

/* enter tests a form, or adds it to those that are timed. */
static int testing, failed;
static turn_t *enter(const char *comparison, const char *backend, const char *name, turn_t *base, const build *b,
    fastp_curve *c, int op, const char *how) {
  form *f = malloc(sizeof *f);
  *f = (form){b, c, op};
  if (testing) {
    int n = wrong(f);
    printf("P-%d %s, %s, %s: %d of %d wrong\n", bits, backend, ops[op], name, n, INPUTS);
    failed |= n;
    return 0;
  }
  turn_t *t = turn(comparison, bits, backend, ops[op], name, base, call, f);
  snprintf(t->how, sizeof t->how, "whole call; cpu %u%s%s", (unsigned)((curve *)c)->constants[CPU], *how ? "; " : "", how);
  t->settle = 3000; /* the clock follows the form */
  return t;
}

/* routine returns the routine that an operation runs first. */
static int routine(const fastp_curve *c, int op) {
  static const int byte[OPS] = {2, 3, 2, 6};
  return ((const curve *)c)->constants[CHOICE] >> 8 * byte[op] & 255;
}

static void three(const char *backend, unsigned cpu, int by_routine) {
  static char seen[ROUTINES];
  fastp_curve *c[3];
  if (!runs(cpu)) return;
  for (int i = 0; i < 3; i++) c[i] = new_curve(&builds[i], cpu);
  for (int op = KEYGEN; op < OPS; op++) {
    int r = routine(c[0], op);
    if (by_routine && (!r || seen[r]++)) continue;
    turn_t *base = 0;
    for (int i = 0; i < 3; i++) {
      turn_t *t = enter("orders", backend, builds[i].name, base, &builds[i], c[i], op, by_routine ? routines[r] : "");
      if (i == 0) base = t;
    }
  }
}

static void orders(void) {
  fenced = 0;
  three("detected", detected, 0);
  EACH(w, backends) three(w->name, w->cpu, 0);
  EACH(w, routed) three(w->name, w->cpu, 1);
}

/* On x86-64, cores with IFMA are given the words of such cores only. */
static void others(void) {
  fenced = 1;
  fastp_curve *own = new_curve(builds, detected), *none = new_curve(builds, detected & ~(unsigned)FASTP_TUNED);
  turn_t *base[OPS];
  for (int op = KEYGEN; op < OPS; op++) {
    base[op] = enter("cores", "detected", "this core", 0, builds, own, op, "");
    enter("cores", "detected", "without routines", base[op], builds, none, op, "");
  }
  EACH(w, cores) {
    if (!runs(w->cpu) || (detected & ~w->cpu & FASTP_IFMA) || w->cpu == (detected & ~(unsigned)(FASTP_DIT | FASTP_SB))) continue;
    fastp_curve *c = new_curve(builds, w->cpu);
    for (int op = KEYGEN; op < OPS; op++) enter("cores", "detected", w->name, base[op], builds, c, op, "");
  }
}

int main(int argc, char **argv) {
  if (argc != 2) return 2;
  testing = !strcmp(argv[1], "test");
  detected = fastp_cpu() | (getenv("BITS") ? (unsigned)atoi(getenv("BITS")) : 0);
  srandom((unsigned)now());
  for (bits = 384; bits <= 521; bits += 137) {
    draw();
    if (testing || !strcmp(argv[1], "orders")) orders();
    if (testing || !strcmp(argv[1], "cores")) others();
    if (!testing) turns();
  }
  return failed != 0;
}
