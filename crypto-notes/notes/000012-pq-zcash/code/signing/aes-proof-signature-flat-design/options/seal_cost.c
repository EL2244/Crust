// Cycles to seal one leaf on a Cortex-M4, with the kernels of our signers: one hash call for the salt,
// the product of the Hankel matrix Theta with the salt, and one hash call for the seal.
typedef unsigned u32;
typedef unsigned long long u64;
typedef struct { u64 a, b; } L;
void hc(void *out, const void *key, const void *block, u32 lo, u32 hi);   // bit 31 of hi asks for 64 bytes
void mul(L *r, const L *a, const L *b);
#define INPUT ((const L *)0x50030000)            // leaf + y (2), Theta (5), the tape's key (2) and block (4)
#define COUNT(x) (*(volatile u32 *)0x40000004 = (x))
#define MARK(x) (*(volatile u32 *)0x40000000 = (x))
enum { LEAVES = 64 };

static L add(L x, L y) { return (L){x.a ^ y.a, x.b ^ y.b}; }
static L times(L x, L y) { L r; mul(&r, &x, &y); return r; }

// key += Theta * salt, entry by entry: eight products.
static void plain(L key[2], const L theta[5], const L salt[4]) {
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 4; j++) key[i] = add(key[i], times(theta[i + j], salt[j]));
}

// The same in six products: a 2 x 2 Hankel block (t0 t1; t1 t2) times (u, v) is
// (t1 (u + v) + (t0 + t1) u,  t1 (u + v) + (t1 + t2) v).
static void blocks(L key[2], const L theta[5], const L salt[4]) {
  for (int j = 0; j < 4; j += 2) {
    L both = times(theta[j + 1], add(salt[j], salt[j + 1]));
    key[0] = add(key[0], add(both, times(add(theta[j], theta[j + 1]), salt[j])));
    key[1] = add(key[1], add(both, times(add(theta[j + 1], theta[j + 2]), salt[j + 1])));
  }
}

static void seal_all(void (*product)(L *, const L *, const L *), L sum[2]) {
  for (u32 p = 0; p < LEAVES; p++) {
    L salt[4], key[2] = {INPUT[0], INPUT[1]}, digest[2];
    hc(salt, INPUT + 7, INPUT + 9, p, 0x80000004u);
    product(key, INPUT + 2, salt);
    hc(digest, key, salt, p, 15);
    sum[0] = add(sum[0], digest[0]);
    sum[1] = add(sum[1], digest[1]);
  }
}

void __aeabi_memcpy8(void *d, const void *s, u32 n) { for (u32 i = 0; i < n / 4; i++) ((volatile u32 *)d)[i] = ((const u32 *)s)[i]; }
void __aeabi_memclr8(void *d, u32 n) { for (u32 i = 0; i < n / 4; i++) ((volatile u32 *)d)[i] = 0; }

void _start(void) {
  L eight[2] = {{0, 0}, {0, 0}}, six[2] = {{0, 0}, {0, 0}};
  MARK(1);
  seal_all(plain, eight);
  MARK(2);
  seal_all(blocks, six);
  MARK(3);
  COUNT(eight[0].a == six[0].a && eight[0].b == six[0].b && eight[1].a == six[1].a && eight[1].b == six[1].b && eight[0].a);
  MARK(99);
}
