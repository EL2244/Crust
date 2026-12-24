/* The portable machine, for fields that keep an element in LIMBS consecutive words. A file defines LIMBS, mul, sqr,
 * add, sub, negate, set, get and canonical on single elements, and then includes this. The fields mulx and
 * words, which are assembly, share its tables, but for the secret ones on P-384. */

typedef uint64_t two __attribute__((vector_size(16), aligned(8), may_alias)); /* two words side by side */
typedef uint32_t quad __attribute__((vector_size(16)));
#if defined(__x86_64__)
#define VECTOR "+x"
#elif defined(__aarch64__)
#define VECTOR "+w"
#else
#define VECTOR "+m"
typedef char lanes[sizeof((quad){0} == (quad){0}) == 16 ? 1 : -1]; /* clang's -faltivec-src-compat=xl gives one bit */
#endif

/* scan sets z to the entry of t that the digit names, and reads all of t. The entries lie in groups of four: limb j of
 * entry i of a group is its word 4j + i. */
static void scan(uint64_t *z, const uint64_t *t, int size, uint64_t digit) {
  uint32_t index = (uint32_t)(digit >> 1);
  quad want = {index, index, index, index}, at = {0, 0, 1, 1};
  two sum[LIMBS] = {{0}};
  for (int i = 0; i < size; i += 4, at += 4) {
    two lo = (two)(at == want), hi = (two)(at + 2 == want);
    __asm__("" : VECTOR(lo), VECTOR(hi)); /* as in opaque */
    UNROLL for (int j = 0; j < LIMBS; j++, t += 4) sum[j] |= (*(const two *)t & lo) | (*(const two *)(t + 2) & hi);
  }
  UNROLL for (int j = 0; j < LIMBS; j++) z[j] = sum[j][0] | sum[j][1];
}

static void flip(uint64_t *z, uint64_t digit) { negate(z, opaque(-(digit & 1))); }

static inline void look_up(uint64_t *x, uint64_t *n, const uint64_t *t, int size, uint64_t digit) {
  scan(x, t, size, digit);
  scan(n, t + LIMBS * size, size, digit);
  flip(n, digit);
}

static inline void copy(uint64_t *z, const uint64_t *x) {
  UNROLL for (int i = 0; i < LIMBS; i++) z[i] = x[i];
}

/* twice is plane_double of formulas.c, n times. */
static void twice(uint64_t *s, int n) {
  uint64_t *eta = s + LIMBS, *t = eta + LIMBS, *h = t + LIMBS, ee[LIMBS], g[LIMBS], u[LIMBS], tt[LIMBS];
  for (int i = 0; i < n; i++) {
    sub(u, h, s), sub(ee, u, t);
    sqr(tt, t), mul(g, s, ee), sqr(u, u), sqr(ee, ee);
    sub(u, g, u);
    mul(s, ee, g), mul(h, tt, u), sqr(t, u), mul(eta, eta, u);
  }
}

/* steps runs a program. It returns 1 if there is something to clear. */
static __attribute__((noinline)) int steps(const uint64_t *pc, uint64_t *w, const uint64_t *tables,
    const uint8_t *in0, const uint8_t *in1, uint8_t *out, uint64_t *status) {
  const uint64_t *loop = pc;
  uint64_t ok = -1;
  for (int turns = 0;;) {
    uint64_t op = *pc++;
    int n = op >> 8 & 255, d = op >> 16 & 65535, a = op >> 32 & 65535, b = op >> 48;
#define EACH for (int i = 0; i < n * LIMBS; i += LIMBS)
    switch ((enum code)(op & 255)) {
    case END: *status = ~ok & 1; return n;
    case CHECK: ok = fastp_check(ok, w + a, w + b); break;
    case LOAD: fastp_set_bytes(w + d, (a ? in1 : in0) + b, n); break;
    case STORE: fastp_store(out + d, w + a, n, ok); break;
    case WADD: fastp_add(w + d, w + a, w + b); break;
    case REDUCE: fastp_reduce(w + d, w + a, w + b); break;
    case WMUL: fastp_mul(w + d, w + a, w + b, n); break;
    case INVERT: fastp_inverse(w + (d & 2047), w + a, w + b, n & 15, d >> 11, n >> 4); break;
    case DIGITS: fastp_digits(w + DIGITS_AT, d, w + a, n, b & 255, b >> 8); break;
    case SET: set(w + d, w + a); break;
    case GET: get(w + d, w + a); break;
    case MUL: EACH mul(w + d + i, w + a + i, w + b + i); break;
    case MULBY: EACH mul(w + d + i, w + a + i, w + b); break;
    case SQR: EACH sqr(w + d + i, w + a + i); break;
    case ADD: EACH add(w + d + i, w + a + i, w + b + i); break;
    case SUB: EACH sub(w + d + i, w + a + i, w + b + i); break;
    case MOV: EACH copy(w + d + i, w + a + i); break;
    case FILL: EACH copy(w + d + i, w + a + b * turns); break;
    case SCAN:
      op = *pc++;
      EACH look_up(w + d + i, w + a + i, tables + (uint32_t)op, (int)(op >> 32), digit(w, b + i / LIMBS));
      break;
    case TWICE: twice(w + d + 4 * LIMBS, n); break;
    case REPEAT: loop = pc, turns = n - 1; break;
    case NEXT:
      if (turns > 0) pc = loop, turns--;
      break;
    default: __builtin_trap();
    }
  }
}

/* The frames of fastp_leave have gaps that nothing clears. They come to lie on this margin, above the secrets. */
static __attribute__((noinline)) int below_margin(const uint64_t *program, uint64_t *memory, const uint64_t *tables,
    const uint8_t *in0, const uint8_t *in1, uint8_t *out, uint64_t *status) {
  char margin[512];
  int clear = steps(program, memory, tables, in0, in1, out, status);
  __asm__("" : : "r"(margin) : "memory");
  return clear;
}

static int run(const uint64_t *program, uint64_t *memory, const uint64_t *tables, const uint8_t *in0,
    const uint8_t *in1, uint8_t *out) {
  uint64_t status, was = fastp_enter(memory[CPU]);
  fastp_leave(was, memory, below_margin(program, memory, tables, in0, in1, out, &status));
  return (int)status;
}

/* put writes an element as the x (half 0) or the n (half LIMBS) of entry at. Public entries lie one after the other,
 * secret ones as all x, then all n, each as scan reads them. */
static __attribute__((noinline)) void put(uint64_t *t, const uint64_t *element, int at, int half, int size, int secret) {
  uint64_t e[LIMBS];
  canonical(e, element);
  for (int j = 0; j < LIMBS; j++)
    t[secret ? half * size + at / 4 * 4 * LIMBS + 4 * j + at % 4 : 2 * LIMBS * at + half + j] = e[j];
}

static void table(uint64_t *memory, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  char margin[512]; /* as in below_margin: what put leaves on the stack lies where the last run clears */
  for (int i = 0; i < x.n; i++) {
    put(t, memory + FIELD_AT + LIMBS * (x.at + i), first + i, 0, size, secret);
    put(t, memory + FIELD_AT + LIMBS * (n.at + i), first + i, LIMBS, size, secret);
  }
  __asm__("" : : "r"(margin) : "memory");
}

/* fetch reads a public entry; size is a power of two, and keeps the index in the table. */
static inline void fetch(uint64_t *x, uint64_t *n, const uint64_t *t, int size, uint64_t digit) {
  const uint64_t *e = t + 2 * LIMBS * (digit >> 1 & (uint64_t)(size - 1));
  copy(x, e);
  copy(n, e + LIMBS);
}

static void pick(uint64_t *memory, vec x, vec n, const uint64_t *t, int size, int first) {
  for (int i = 0; i < x.n; i++) {
    fetch(memory + FIELD_AT + LIMBS * (x.at + i), memory + FIELD_AT + LIMBS * (n.at + i), t, size,
          digit(memory, first + i));
    flip(memory + FIELD_AT + LIMBS * (n.at + i), digit(memory, first + i));
  }
}
