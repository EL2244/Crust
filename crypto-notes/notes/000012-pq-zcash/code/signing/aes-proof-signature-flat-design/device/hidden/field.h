// Arithmetic of the hidden-key signer: K = GF(2^64), L = GF(2^128) over K, and bytes four to a word.
// The kernels are those of shared/aes-signer/device. Secrets enter only masks and products, never an index or a branch.

void mul(L *r, const L *a, const L *b);                      // r = a b
void kma(u64 *r, const u64 *a, const u64 *b);                // r += a b in K
void macc(L *a, const L *w, u32 bits, int n);                // a[i] += w for each set bit i < n
void gath(L *r, const L *t, u32 bits, int n);                // r += t[i] for each set bit i < n
void pm2(L *r, const L *table, const L *x);                  // r = the linear map in table, at a public x
void g64(u64 *x, const u64 *table);                          // x = a linear map of x on 64 bits
void zap(void *p, int bytes);

static const L ZERO = {0, 0}, ONE = {1, 0}, ZGEN = {0, 1};
static inline void add(L *r, const L *a) { r->a ^= a->a; r->b ^= a->b; }
static inline L sum(const L *a, const L *b) { L r = {a->a ^ b->a, a->b ^ b->b}; return r; }
static void mul_add(L *r, const L *a, const L *b) { L t; mul(&t, a, b); add(r, &t); }
static NI void scale_add(L *r, const L *a, const u64 *k) { kma(&r->a, &a->a, k); kma(&r->b, &a->b, k); }
static NI void scale(L *r, const L *a, const u64 *k) { L t = ZERO; scale_add(&t, a, k); *r = t; }
static u64 embed(u32 s) { L r = ZERO; gath(&r, TO, s, 16); return r.a; }   // low byte + w * high byte

// Square roots, n times over.
static u32 even32(u32 x) {
  x &= 0x55555555; x = (x | x >> 1) & 0x33333333; x = (x | x >> 2) & 0x0f0f0f0f; x = (x | x >> 4) & 0x00ff00ff;
  return (x | x >> 8) & 0xffff;
}
static NI u32 even64(u64 x) { return even32(x) | even32(x >> 32) << 16; }
static NI void root(L *a, int n) {
  while (n--) {
    L e = {even64(a->a), even64(a->b)}, o = {even64(a->a >> 1), even64(a->b >> 1)};
    scale_add(&e, &o, &SQX);
    a->a = e.a; a->b = 0;
    scale_add(a, &SQZ, &e.b);
  }
}
// sum of a[i] times the image of bit i
static NI L from_bits(const L *a, int n) { L r = a[0]; for (int i = 1; i < n; i++) scale_add(&r, a + i, &TO[i].a); return r; }

// Tables of linear maps on L, two input bits to an entry.
static inline u64 times_x32(u64 x) { u64 h = x >> 32; return x << 32 ^ h ^ h << 1 ^ h << 3 ^ h << 4; }
static inline u64 times_x(u64 x, int s) {                    // x X^s, 0 < s < 32
  u32 lo = x, hi = x >> 32, h = hi >> (32 - s);
  return (u64)(hi << s | lo >> (32 - s)) << 32 | (lo << s ^ h ^ h << 1 ^ h << 3 ^ h << 4);
}
#define SLOT(i) (2 * (i) + 1 - ((i) & 1))
static NI void table_add(L *t, const L *q, int j) {          // adds the map x -> q x^(2^j)
  for (int z = 0; z < 2; z++, t += 128) {
    L p = *q;
    if (z) mul(&p, q, ZF + j);
    if (j < 5) FOR(i, 64) { add(t + SLOT(i), &p); p.a = times_x(p.a, 1 << j); p.b = times_x(p.b, 1 << j); }
    else FOR(i, 64) { add(t + SLOT(i), &p); FOR(k, 1 << (j - 5)) { p.a = times_x32(p.a); p.b = times_x32(p.b); } }
  }
}
static NI void table_close(L *t) { FOR(i, 64) t[4 * i + 3] = sum(t + 4 * i + 1, t + 4 * i + 2); }

// Four bytes of GF(256) in a word.
static inline u32 xtime4(u32 a) { return (a & 0x7f7f7f7f) << 1 ^ (a >> 7 & 0x01010101) * 27; }
static NI u32 mul4(u32 a, u32 b) { u32 r = 0; FOR(i, 8) { r ^= a & (b >> i & 0x01010101) * 255; a = xtime4(a); } return r; }
static NI u32 frob4(u32 a, int j) { u32 r = 0; FOR(i, 8) r ^= (a >> i & 0x01010101) * FR[j][i]; return r; }
static inline u32 rotl4(u32 a, int s) { u32 m = (255 >> s) * 0x01010101u; return (a & m) << s | (a & ~m) >> (8 - s); }
static u32 unmix4(u32 x) { return rotl4(x, 1) ^ rotl4(x, 3) ^ rotl4(x, 6); }   // inverse of the S-box's linear map
static NI u32 sbox4(u32 x) {                                 // the S-box without its constant
  u32 x2 = frob4(x, 1), x3 = mul4(x2, x), x12 = frob4(x3, 2), x15 = mul4(x12, x3);
  x = mul4(mul4(frob4(x15, 4), x12), x2);
  return x ^ rotl4(x, 1) ^ rotl4(x, 2) ^ rotl4(x, 3) ^ rotl4(x, 4);
}
static NI u64 pack(const u8 *b) {
  u64 r = 0;
  for (int j = 7; j >= 0; j--) { L t = ZERO; gath(&t, TO, b[j], 8); r = times_x(r, 1) ^ t.a; }
  return r;
}
