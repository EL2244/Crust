// The C side of Oracle.lean: one-block BLAKE2b-512, and with -DCLMUL the product in GF(2^128).
#include <lean/lean.h>
typedef uint64_t u64;
static const u64 IV[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                          0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
static const uint8_t SIGMA[10][16] = {
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
  {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4}, {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
  {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13}, {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
  {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11}, {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
  {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5}, {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}};
static inline u64 ror(u64 x, int n) { return x >> n | x << (64 - n); }
#define MIX(a, b, c, d, x, y) \
  v[a] += v[b] + m[x]; v[d] = ror(v[d] ^ v[a], 32); v[c] += v[d]; v[b] = ror(v[b] ^ v[c], 24); \
  v[a] += v[b] + m[y]; v[d] = ror(v[d] ^ v[a], 16); v[c] += v[d]; v[b] = ror(v[b] ^ v[c], 63);
// BLAKE2b-512 of at most 128 bytes; a salt (s0, s1) is added to the last two words of the initial value
LEAN_EXPORT lean_obj_res note_blake2b(u64 s0, u64 s1, b_lean_obj_arg in) {
  u64 m[16] = {0}, h[8], v[16]; size_t n = lean_sarray_size(in); if (n > 128) lean_internal_panic("BLAKE2b: more than one block");
  __builtin_memcpy(m, lean_sarray_cptr(in), n);
  for (int i = 0; i < 8; i++) h[i] = v[8 + i] = IV[i] ^ (i == 6 ? s0 : i == 7 ? s1 : 0);
  h[0] ^= 0x01010040;
  for (int i = 0; i < 8; i++) v[i] = h[i];
  v[12] ^= n; v[14] = ~v[14];
  for (int r = 0; r < 12; r++) { const uint8_t *s = SIGMA[r % 10];
    MIX(0, 4, 8, 12, s[0], s[1]) MIX(1, 5, 9, 13, s[2], s[3]) MIX(2, 6, 10, 14, s[4], s[5]) MIX(3, 7, 11, 15, s[6], s[7])
    MIX(0, 5, 10, 15, s[8], s[9]) MIX(1, 6, 11, 12, s[10], s[11]) MIX(2, 7, 8, 13, s[12], s[13]) MIX(3, 4, 9, 14, s[14], s[15]) }
  lean_object *o = lean_alloc_sarray(1, 64, 64);
  for (int i = 0; i < 8; i++) h[i] ^= v[i] ^ v[8 + i];
  __builtin_memcpy(lean_sarray_cptr(o), h, 64); return o;
}
static _Thread_local u64 products;
// the products in GF(2^128) that this thread has made (counted with -DCLMUL only)
LEAN_EXPORT u64 note_products(void) { return products; }
#ifdef CLMUL
typedef long long v2 __attribute__((vector_size(16)));
#define CL(a, b, k) __builtin_ia32_pclmulqdq128(a, b, k)
static inline v2 product(v2 a, v2 b) {
  v2 f = {0x87, 0}, l = CL(a, b, 0), h = CL(a, b, 0x11), m = CL(a, b, 1) ^ CL(a, b, 0x10), t = CL(h, f, 1);
  m ^= t; v2 w = {h[0] ^ m[1], 0}, u = CL(w, f, 0); return (v2){l[0] ^ u[0], l[1] ^ m[0] ^ u[1]};
}
static inline v2 get(b_lean_obj_arg x) { return (v2){lean_ctor_get_uint64(x, 0), lean_ctor_get_uint64(x, 8)}; }
static inline lean_object *put(lean_object *o, v2 a) { lean_ctor_set_uint64(o, 0, a[0]); lean_ctor_set_uint64(o, 8, a[1]); return o; }
// Before first use: the same values as the compiled mulK on all pairs of basis elements and on dense inputs, and the same ownership
lean_object *l_ByteValidator_HoleProducts_mulK_unused(lean_object *, lean_object *);
static void compare(void) {
  v2 dense = {IV[0], IV[1]};
  for (int i = 0; i < 128 * 128 + 4096; i++) {
    v2 a = {0, 0}, b = {0, 0};
    if (i < 128 * 128) a[i >> 13] = 1ULL << (i >> 7 & 63), b[i >> 6 & 1] = 1ULL << (i & 63);
    else a = dense, b = ~dense + i, dense = product(a, b) + i;
    lean_object *x = put(lean_alloc_ctor(0, 0, 16), a), *y = put(lean_alloc_ctor(0, 0, 16), b); lean_inc(x); lean_inc(y);
    lean_object *z = l_ByteValidator_HoleProducts_mulK_unused(x, y); v2 d = get(z) ^ product(a, b);
    if (d[0] | d[1] || lean_is_exclusive(x) || !lean_is_exclusive(y)) lean_internal_panic("the native product differs from mulK");
    lean_dec(x); lean_dec(x); lean_dec(y); lean_dec(z);
  }
}
LEAN_EXPORT lean_obj_res l_ByteValidator_HoleProducts_mulK(b_lean_obj_arg x, lean_obj_arg y) {      // borrows x and owns y
  static int compared;
  if (!__atomic_load_n(&compared, __ATOMIC_RELAXED) && !__atomic_exchange_n(&compared, 1, __ATOMIC_RELAXED)) compare();
  v2 z = product(get(x), get(y)); products++;
  if (!lean_is_exclusive(y)) lean_dec(y), y = lean_alloc_ctor(0, 0, 16);
  return put(y, z);
}
#endif
