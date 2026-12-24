/* The formulas without the machine: formulas.c over the field of p521.c doubles G five times in the slope plane.
 * cc -DFASTP_NO_ASM -Ic examples/direct.c c/formulas.c c/machine.c c/modulus.c (p521.c brings the machine along) */
#include "p521.c"

static uint64_t e[64][LIMBS];
/* comb.h makes macros of mul, add and sub. */
static void (*const product)(uint64_t *, const uint64_t *, const uint64_t *) = mul, (*const sum)(uint64_t *,
    const uint64_t *, const uint64_t *) = add, (*const difference)(uint64_t *, const uint64_t *, const uint64_t *) = sub;

#include "comb.h"

void fastp_mul_vec(frame f, vec d, vec a, vec b) {
  for (int i = 0; (void)f, i < d.n; i++) product(e[d.at + i], e[a.at + i], e[b.at + i % b.n]);
}
void fastp_linear(frame f, enum code code, vec d, vec a, vec b) {
  for (int i = 0; (void)f, i < d.n; i++)
    (code == ADD || code == PLUS ? sum : code == SUB || code > PLUS ? difference : product)(e[d.at + i], e[a.at + i], e[b.at + i]);
}
void fastp_mov(frame f, vec d, vec a) {
  for (int i = 0; (void)f, i < d.n; i++) copy(e[d.at + i], e[a.at + i % a.n]);
}
vec fastp_take(frame *f, int n) {
  f->next += n;
  return (vec){f->next - n, n};
}

static const uint64_t given[4][9] = { /* x and y of G and of 32G */
    {0xf97e7e31c2e5bd66, 0x3348b3c1856a429b, 0xfe1dc127a2ffa8de, 0xa14b5e77efe75928, 0xf828af606b4d3dba,
     0x9c648139053fb521, 0x9e3ecb662395b442, 0x858e06b70404e9cd, 0x00000000000000c6},
    {0x88be94769fd16650, 0x353c7086a272c240, 0xc550b9013fad0761, 0x97ee72995ef42640, 0x17afbd17273e662c,
     0x98f54449579b4468, 0x5c8a5fb42c7d1bd9, 0x39296a789a3bc004, 0x0000000000000118},
    {0x47915ab876e56a9e, 0x9cf7475cd6c5c782, 0x67d69bd6ba5d1f94, 0xea04a35dc73596ec, 0xdba7ecefb9e5ebd6,
     0x3e3e16654e068038, 0x43707af94ba15b34, 0xba3596d20a3a4694, 0x0000000000000166},
    {0x95ca9a9914a156aa, 0xcd98c965ab961636, 0xb74de1c7ea0f36df, 0xe204cdb818cdd6b9, 0xc1df01c65c2dd77d,
     0xff7bd8bf5ff01967, 0x1635e75ff3e08268, 0x7b0ff4d1940ab811, 0x0000000000000047}};

/* differs tells a from 3^k·b, and spoils both. */
static int differs(frame f, vec a, vec b, int k) {
  vec twice = take(&f, 1);
  uint64_t left[9], any = 0;
  while (k--) {
    add(f, twice, b, b);
    add(f, b, twice, b);
    sub(f, b, b, zero); /* carries */
  }
  sub(f, a, a, b);
  get(left, e[a.at]);
  for (int i = 0; i < 9; i++) any |= left[i];
  return any != 0;
}

int main(void) {
  frame f = {0, 2};
  vec p = take(&f, 8), a = take(&f, 3), x = elem(a, 0), n = elem(a, 1), z = elem(p, 1);
  uint64_t left[9];
  e[one.at][0] = 1;
  set(e[x.at], given[0]);
  set(e[n.at], given[1]);
  add(f, n, n, n);
  fastp_plane_enter(f, slice(p, 0, 4), slice(a, 0, 2), elem(a, 2));
  for (int i = 0; i < 5; i++) fastp_plane_double(f, p);
  fastp_plane_leave(f, elem(p, 2), elem(p, 0), z, elem(p, 3)); /* X, N/z², z = 3Z */
  get(left, e[z.at]);
  if (!left[0]) return 1; /* Z is not zero */
  set(e[x.at], given[2]);
  set(e[n.at], given[3]);
  add(f, n, n, n);
  mul(f, n, n, z);
  mul(f, x, x, z);
  mul(f, x, x, z);
  return differs(f, x, elem(p, 2), 2) || differs(f, n, elem(p, 0), 3); /* x·z² = 9X, 2y·z = 27·N/z² */
}
int fastp_chords(frame f) { return (void)f, 0; }
void fastp_chord(frame f, vec x1, vec n1, vec x2, vec n2, vec m, vec w, vec c) { (void)f, (void)x1, (void)n1, (void)x2, (void)n2, (void)m, (void)w, (void)c; }
