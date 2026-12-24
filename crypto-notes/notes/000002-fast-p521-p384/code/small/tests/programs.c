/* programs CPU prints a hash of each program that the operations run, and of what curves, keys and peers hold, for
 * the test that the Rust has the same.
 * programs CPU with METHOD does so for a method of fastp_init_with.
 * programs CPU list prints the programs that fastp_init writes, one instruction a line.
 * programs 0 layouts prints those of c/layouts.c. */
#define fastp_run_open384 record_open
#include "../c/curve.c"
#undef fastp_run_open384
#include <stdio.h>
#include <stdlib.h>

static machine *real;
static uint64_t seen = ~0ull; /* of PACE: the complete path of a claim asks for code again in Rust alone */

static void print_hash(const uint64_t *w, size_t n) {
  uint64_t hash = 0;
  for (size_t i = 0; i < n; i++) hash = (hash ^ w[i]) * 0x100000001b3 + 1;
  printf("%016llx\n", (unsigned long long)hash);
}

static int record(const uint64_t *p, uint64_t *memory, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1,
                  uint8_t *out) {
  uint64_t hash = 0;
  for (int i = 0, data = 0, end = 0; !end; data = !data && ((p[i] & 255) == SCAN || (p[i] & 255) == CHORD || (p[i] & 255) == CHORDBY), i++)
    hash = (hash ^ p[i]) * 0x100000001b3 + 1, end = !data && (p[i] & 255) == END;
  printf("%016llx\n", (unsigned long long)hash);
  uint64_t found[1 + 3 * SLOT] = {memory[PACE] & seen}; /* the pace and the numbers that it finds */
  memcpy(found + 1, memory + SLOT * T1, sizeof found - 8);
  print_hash(found, sizeof found / 8);
  return real(p, memory, tables, in0, in1, out);
}

#ifdef FASTP_X86
machine fastp_run_open384;
int record_open(const uint64_t *p, uint64_t *memory, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) {
  machine *was = real;
  real = fastp_run_open384;
  int status = record(p, memory, tables, in0, in1, out);
  return real = was, status;
}
#endif

/* operand prints a slot by its name, or an element by its number behind a dot. */
static void operand(const curve *c, int word) {
  static const char *const slots[SLOTS] = {[P] = "P", [N] = "N",  [HALF] = "HALF", "RR", "ONE", "ZERO", "HALF_Y",
                                           "OFFSET",  "OFFSET+1", "OFFSET+2", "BARE",    "T0", "T1",  "T2",   "T3", "WORK", "WORK+1", "SQUARE", "ONES"};
  if (word < DIGITS_AT) printf(word % SLOT ? " %s[%d]" : " %s", slots[word / SLOT], word % SLOT);
  else printf(" .%d", (word - FIELD_AT) / field_of(c)->unit);
}

static void list(const curve *c) {
  static const char *const programs[] = {"PUBLIC_KEY", "ECDH",         "ECDH_PREPARED", "SIGN",   "SCALARS",
                                         "PREPARED",   "PREPARED_SUM", "ONCE_BOTH",     "ONCE_BOTH_SUM",
                                         "ONCE_KEY",   "ONCE_G",       "ONCE_G_SUM",    "COMPARE", "ON_CURVE",
                                         "ONCE_COMB",    "ROUTINE_SUM", "POINT_CHECK", "TIMES_KEY", "KEY_BY", "ECDH_BY", "SIGN_BY", "tables of the method"};
  /* the name, then how d, a and b are read: w as a place in memory, n as a number, - not at all */
  static const char *const codes[][2] = {
      {"END", "---"},   {"CHECK", "-ww"},  {"LOAD", "wnn"},   {"STORE", "nw-"}, {"WADD", "www"}, {"REDUCE", "www"},
      {"WMUL", "www"},  {"INVERT", "www"}, {"DIGITS", "nw-"}, {"SET", "ww-"},   {"GET", "ww-"},  {"MUL", "www"},
      {"MULBY", "www"}, {"SQR", "ww-"},    {"ADD", "www"},    {"SUB", "www"},   {"MOV", "ww-"},  {"FILL", "wwn"},
      {"SCAN", "wwn"},  {"REPEAT", "---"}, {"NEXT", "---"},   {"TWICE", "w--"}, {"STEP", "www"}, {"CHORD", "www"}, {"CHORDBY", "www"},
      {"", ""}, {"", ""}, {"", ""},
      {"PLUS", "www"},  {"MINUS", "www"},  {"LESS", "www"},
      {"BASE", "ww-"},  {"TIMES", "www"},
      {"DIVIDE", "www"}, {"PAIR", "www"}, {"ASK", "---"}};
  for (size_t i = 0; i <= (size_t)SIGN_BY + !!c->windows_at; i++) {
    printf("P-%d, %s, %s\n", c->bits, field_of(c)->name, programs[i]);
    for (const uint64_t *pc = c->store + (i > SIGN_BY ? c->windows_at : (uint64_t)c->start[i]);; pc++) {
      enum code code = *pc & 255;
      printf("  %-6s %3d", codes[code][0], (int)(*pc >> 8 & 255));
      for (int j = 0; j < 3; j++) {
        int x = *pc >> 16 * (j + 1) & (code == INVERT && j == 0 ? 2047 : 65535);
        if (codes[code][1][j] == 'w') operand(c, x);
        if (codes[code][1][j] == 'n') printf(" %d", x);
      }
      if (code == DIGITS) printf(", teeth %d to %d", (int)(*pc >> 48 & 255), (int)(*pc >> 56));
      if (code == SCAN) pc++, printf(", %d entries at %d", (int)(*pc >> 32), (int)(uint32_t)*pc);
      if (code == CHORD || code == CHORDBY) pc++;
      printf("\n");
      if (code == END) break;
    }
  }
}

/* batches runs claims s = r + a in all shapes of groups: true ones, a false one, and equal teeth; then all ways to share
 * out compressed points, and single claims with h = 0 and with R = A. */
static void batches(fastp_curve *c, fastp_extra *e, fastp_work *w, fastp_room *space) {
  static const int counts[] = {1, 2, 7, 8, 21, 29, 84, 83, 170};
  static uint8_t claims[170 * 6 * 66], weights[170 * 16], compressed[35 * 67], points[35 * 132];
  size_t size = (size_t)(((curve *)c)->bits + 7) / 8, each = 6 * size;
  seen = ~(uint64_t)COLD;
  for (int i = 0; i < 170 * 16; i++) weights[i] = (uint8_t)(i * i / 7 + 11 * i);
  for (int j = 0; j < 9; j++) {
    int count = counts[j], keys = j % 2 ? count : 1 + count / 3;
    memset(claims, 0, sizeof claims);
    for (int i = 0; i < count; i++) {
      uint8_t *claim = claims + each * (size_t)i, a[66] = {0}, r[66] = {0};
      a[9] = (uint8_t)(3 + i % keys), a[size - 1] = 5, r[20] = (uint8_t)(7 + i), r[size - 1] = (uint8_t)(i / 2);
      fastp_public_key(c, w, claim, a), fastp_public_key(c, w, claim + 2 * size, r);
      for (size_t k = 0; k < size; k++) claim[4 * size + k] = (uint8_t)(a[k] + r[k]);
      claim[each - 1] = 1;
    }
    printf("%d", !fastp_check_claims(c, e, w, space, claims, weights, (size_t)count));
    claims[each * (size_t)count - size - 1] ^= 1;
    printf("%d", !fastp_check_claims(c, e, w, space, claims, weights, (size_t)count));
    claims[each * (size_t)count - size - 1] ^= 1;
    if (count > 2 && count < 30) memcpy(claims, claims + 2 * each, each);
    printf("%d", !fastp_check_claims(c, e, w, space, claims, weights, (size_t)count));
    if (count == 7) claims[2 * each - size - 1] ^= 1, printf("%d", !fastp_check_claims(c, e, w, space, claims, weights, 7));
    printf("1\n");
  }
  for (size_t i = 0; i < 35; i++) {
    compressed[(size + 1) * i] = (uint8_t)(2 + i % 2), memcpy(compressed + (size + 1) * i + 1, claims + each * i, size);
    printf("%d\n", !fastp_decompress(c, e, w, points, compressed, i + 1));
  }
  for (size_t i = 0; i < 7; i++) { /* a number above its modulus, or a key off the curve */
    uint8_t *x = claims + 8 * each + size * (i % 6), was[66];
    const uint64_t *m = ((curve *)c)->constants + SLOT * (i < 4 ? P : N);
    memcpy(was, x, size);
    for (size_t j = 0, carry = 0; j < size; j++, carry >>= 8)
      carry += x[size - 1 - j] + (i < 6 ? m[j / 8] >> j % 8 * 8 & 255 : !j), x[size - 1 - j] = (uint8_t)carry;
    printf("%d", !fastp_check_claims(c, e, w, space, claims, weights, 9));
    printf("%d\n", !fastp_check_claim(c, e, w, claims + 8 * each));
    memcpy(x, was, size);
    fastp_check_point(c, w, claims); /* refusals leave other numbers behind */
  }
  for (size_t i = 1; i < size - 1; i += 3) { /* long quotients: a = 256, h = 2^(8i) + 3 */
    uint8_t one[6 * 66] = {0}, a[66] = {0}, r[66] = {0, 0, 9};
    a[size - 2] = 1, r[size - 1] = (uint8_t)i;
    fastp_public_key(c, w, one, a), fastp_public_key(c, w, one + 2 * size, r);
    memcpy(one + 4 * size, r, size);
    one[each - 1] = 3, one[each - 1 - i] = 1, one[5 * size - 2] += 3, one[5 * size - 2 - i] += 1;
    printf("%d\n", !fastp_check_claim(c, e, w, one));
  }
  uint8_t *claim = claims + 9 * each;
  claim[each - 1] = 0, claim[4 * size + 9] = 0, claim[5 * size - 1] -= 5;
  printf("%d\n", !fastp_check_claim(c, e, w, claim));
  memcpy(claim + 2 * size, claim, 2 * size);
  printf("%d\n", !fastp_check_claim(c, e, w, claim));
  memset(claim + 4 * size, 0, 2 * size);
  printf("%d\n", !fastp_check_claim(c, e, w, claim));
  claim[4 * size + 9] = 12, claim[5 * size - 1] = 5, claim[each - 1] = 1; /* [s]G − [h]A is the point at infinity */
  printf("%d\n", !fastp_check_claim(c, e, w, claim));
  for (uint8_t i = 2; i < 10; i++) {
    uint8_t d[66] = {0, i, i}, k[66] = {0, 1, i}, q[132], rs[132];
    fastp_public_key(c, w, q, d), fastp_sign(c, w, rs, d, k, d, 40);
    printf("%d\n", !fastp_verify_even(c, e, w, q, d, 40, rs));
    fastp_sign(c, w, rs, d, d, d, 0);
    printf("%d\n", !fastp_verify(c, w, q, d, 0, rs));
    q[size + 9] ^= 1;
    printf("%d\n", !fastp_verify(c, w, q, d, 0, rs));
  }
}

int main(int argc, char **argv) {
  static fastp_work work;
  static fastp_curve c;
  static fastp_key k;
  static fastp_peer friend;
  if (argc > 2 && !strcmp(argv[2], "layouts")) {
    curve *any = (curve *)&c;
    for (any->field = 0; any->field <= KIND_NARROW + 1; any->field++)
      for (any->method = 0; any->method <= FASTP_COMB_FOURS; any->method += 256) {
        any->bits = any->field % 2 ? 521 : 384;
        const int *x = fastp_layout(any);
        if (x && x[0]) printf("%d %d %d %d %d\n", any->bits, x[0], x[1], x[2], x[3]);
      }
    return 0;
  }
  printf("%d %d %zu %zu %zu\n", MEMORY, ONCE_WORDS, sizeof((curve *)0)->store / 8, sizeof((key *)0)->tables / 8,
         sizeof((peer *)0)->tables / 8);
  for (int bits = 384; argc > 1 && bits <= 521; bits += 137) {
    memset(&c, 0, sizeof c);
    int method = argc > 3 ? atoi(argv[3]) : 0;
    if (method) fastp_init_with(&c, &work, bits, (unsigned)strtoul(argv[1], 0, 10), method);
    else fastp_init(&c, &work, bits, (unsigned)strtoul(argv[1], 0, 10));
    if (argc == 3) {
      list((curve *)&c);
      continue;
    }
    field f = *field_of((curve *)&c);
    real = f.run, f.run = record, fastp_fields[((curve *)&c)->field] = &f;
    uint8_t d[66], q[132], rs[132], x[66];
    memset(d, 1, 66);
    if (fastp_public_key(&c, &work, q, d) || fastp_ecdh(&c, &work, x, d, q, d) || fastp_sign(&c, &work, rs, d, d, d, 64) ||
        fastp_verify(&c, &work, q, d, 64, rs) || fastp_prepare_key(&c, &work, &k, q) ||
        fastp_prepare_peer(&c, &work, &friend, q, d) || fastp_ecdh_prepared(&c, &work, x, d, &friend) ||
        fastp_verify_prepared(&c, &work, &k, d, 64, rs))
      return 1;
    /* The further calls. */
    static fastp_extra e;
    static fastp_room space;
    static uint8_t claims[9 * 6 * 66], eight[8 * 66], many[8 * 132], weights[9 * 16];
    size_t size = (size_t)(bits + 7) / 8;
    memset(&e, 0, sizeof e), memset(eight, 1, sizeof eight);
    for (int i = 0; i < 9 * 16; i++) weights[i] = (uint8_t)(37 * i + 5);
    if (fastp_extend(&c, &e) || fastp_multiply(&c, &e, &work, many, d, q, d) || fastp_check_point(&c, &work, q) ||
        fastp_public_keys8(&c, &e, &work, many, eight) || fastp_sign8(&c, &e, &work, many, eight, eight, eight, 64) ||
        fastp_verify_even(&c, &e, &work, q, d, 64, rs))
      return 1;
    for (int count = 2; count < 7; count++)
      if (6 % count == 0 && (fastp_multiples(&c, &e, &work, many, q, count) || fastp_verify_multiples(&c, &e, &work, many, count, d, 64, rs)))
        return 1;
    for (size_t i = 0; i < 9; i++) { /* s = r + a, for h = 1 */
      uint8_t *claim = claims + 6 * size * i, k[66] = {0};
      k[size - 1] = (uint8_t)(101 + i), fastp_public_key(&c, &work, claim, k);
      k[size - 2] = (uint8_t)(7 + i), fastp_public_key(&c, &work, claim + 2 * size, k);
      memset(claim + 4 * size, 0, 2 * size);
      claim[6 * size - 1] = 1, claim[5 * size - 2] = (uint8_t)(7 + i), claim[5 * size - 1] = (uint8_t)(202 + 2 * i);
      many[(size + 1) * i] = 2, memcpy(many + (size + 1) * i + 1, claim, size);
    }
    static uint8_t lifted[9 * 132];
    if (fastp_decompress(&c, &e, &work, lifted, many, 9) || fastp_check_claim(&c, &e, &work, claims) ||
        fastp_check_claims(&c, &e, &work, &space, claims, weights, 9))
      return 1;
    if (!method) batches(&c, &e, &work, &space);
    seen = ~0ull;
    print_hash(((extra *)&e)->store, sizeof((extra *)0)->store / 8);
    const curve *made = (curve *)&c;
    const shape *public = &made->shapes[PUBLIC], *secret = &made->shapes[SECRET];
    print_hash(made->constants, SLOT * CONSTANTS);
    print_hash(made->store, (size_t)made->base[PUBLIC]); /* all programs, also those that did not run */
    print_hash(made->store + made->base[PUBLIC], (size_t)public->at[public->count + 1]);
    print_hash(made->store + made->base[SECRET], (size_t)secret->at[secret->count + 1]);
    print_hash(((key *)&k)->tables, (size_t)public->at[public->count + 1]);
    print_hash(((peer *)&friend)->tables, (size_t)secret->at[secret->count + 1]);
  }
}
