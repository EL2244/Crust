/* Words of at most 128 bits, held as Lean's natural numbers. The first argument is the width. */
#include <lean/lean.h>
typedef unsigned __int128 fu;
typedef __int128 fi;
typedef b_lean_obj_arg fo;
typedef struct { lean_object head; int room, size; uint64_t *limbs; uint64_t own[2]; } fbig;
#define FN static inline __attribute__((always_inline))
FN fu fmask(size_t w) { return w >= 128 ? ~(fu)0 : ((fu)1 << w) - 1; }
FN fu fread(fo a) {
  fbig *z = (fbig *)a;
  int n = z->size < 0 ? -z->size : z->size;
  return n > 1 ? z->limbs[0] | (fu)z->limbs[1] << 64 : n ? z->limbs[0] : 0;
}
FN fu fget(size_t w, fo a) { return w < 63 || LEAN_LIKELY(lean_is_scalar(a)) ? lean_unbox(a) : fread(a); }
/* A large number holds its limbs itself. GMP frees no limbs of a number whose room is zero. */
__attribute__((weak)) __thread fbig *fspare;
FN lean_object *flarge(fu v, int sign) {
  fbig *z = fspare;
  if (LEAN_LIKELY(z != 0)) fspare = (fbig *)z->own[0], z->head.m_rc = 1;
  else z = (fbig *)lean_alloc_small_object(sizeof(fbig)), lean_set_st_header(&z->head, LeanMPZ, 0);
  z->own[0] = (uint64_t)v, z->own[1] = (uint64_t)(v >> 64);
  z->room = 0, z->size = sign * (z->own[1] ? 2 : 1), z->limbs = z->own;
  return &z->head;
}
/* Such a number is kept for the next one when it is dropped. */
FN void fdrop(lean_object *o) {
  if (!lean_is_scalar(o) && o->m_rc == 1 && o->m_tag == LeanMPZ && ((fbig *)o)->limbs == ((fbig *)o)->own)
    ((fbig *)o)->own[0] = (uint64_t)fspare, fspare = (fbig *)o;
  else lean_dec(o);
}
#define lean_dec fdrop
/* The same for the element that a write replaces. */
FN lean_object *fast_set(lean_object *a, fo i, lean_object *x) {
  if (lean_is_exclusive(a)) fdrop(lean_array_get_core(a, lean_unbox(i))), lean_array_set_core(a, lean_unbox(i), lean_box(0));
  return lean_array_fset(a, i, x);
}
#define lean_array_fset fast_set
FN lean_object *fput(size_t w, fu v) {
  v &= fmask(w);
  return w < 63 || LEAN_LIKELY(v <= LEAN_MAX_SMALL_NAT) ? lean_box((size_t)v) : flarge(v, 1);
}
FN fi fsign(size_t w, fo a) { return (fi)(fget(w, a) << (128 - w)) >> (128 - w); }
FN int ffits(size_t w, fi v) { return w >= 128 || (v >= -((fi)1 << (w - 1)) && v < (fi)1 << (w - 1)); }
#define W lean_unbox(w)
#define OP(name, e) FN lean_object *name(fo w, fo a, fo b) { fu x = fget(W, a), y = fget(W, b); return fput(W, e); }
OP(fast_add, x + y) OP(fast_sub, x - y) OP(fast_and, x & y) OP(fast_or, x | y) OP(fast_xor, x ^ y)
OP(fast_mul, W <= 64 ? (fu)((uint64_t)x * (uint64_t)y) : x * y)
OP(fast_div, W <= 64 ? (fu)((uint64_t)x / (uint64_t)y) : x / y)
OP(fast_rem, W <= 64 ? (fu)((uint64_t)x % (uint64_t)y) : x % y)
FN lean_object *fast_not(fo w, fo a) { return fput(W, ~fget(W, a)); }
FN lean_object *fast_shl(fo w, fo a, fo s) { return fput(W, fget(W, a) << lean_unbox(s)); }
FN lean_object *fast_shr(fo w, fo a, fo s) { return fput(W, fget(W, a) >> lean_unbox(s)); }
FN lean_object *fast_sar(fo w, fo a, fo s) { return fput(W, (fu)(fsign(W, a) >> lean_unbox(s))); }
FN lean_object *fast_rotl(fo w, fo a, fo s) {
  size_t k = lean_unbox(s) % W;
  fu x = fget(W, a);
  return fput(W, k ? x << k | x >> (W - k) : x);
}
FN lean_object *fast_cut(fo v, fo w, fo a) { return fput(W, fget(lean_unbox(v), a)); }
FN lean_object *fast_widen(fo v, fo w, fo a) { return fput(W, (fu)fsign(lean_unbox(v), a)); }
FN uint8_t fast_eq(fo w, fo a, fo b) { return fget(W, a) == fget(W, b); }
FN uint8_t fast_lt(fo w, fo a, fo b) { return fget(W, a) < fget(W, b); }
FN uint8_t fast_slt(fo w, fo a, fo b) { return fsign(W, a) < fsign(W, b); }
#define OK(name, T, get, op, test) FN uint8_t name(fo w, fo a, fo b) { T r; return !op(get(W, a), get(W, b), &r) && (test); }
OK(fast_add_ok, fu, fget, __builtin_add_overflow, r <= fmask(W))
OK(fast_mul_ok, fu, fget, __builtin_mul_overflow, r <= fmask(W))
OK(fast_sadd_ok, fi, fsign, __builtin_add_overflow, ffits(W, r))
OK(fast_ssub_ok, fi, fsign, __builtin_sub_overflow, ffits(W, r))
OK(fast_smul_ok, fi, fsign, __builtin_mul_overflow, ffits(W, r))
FN lean_object *fast_sdiv(fo w, fo a, fo b) {
  fi x = fsign(W, a), y = fsign(W, b);
  return fput(W, y == -1 ? -(fu)x : W <= 64 ? (fu)(fi)((int64_t)x / (int64_t)y) : (fu)(x / y));
}
FN lean_object *fast_srem(fo w, fo a, fo b) {
  fi x = fsign(W, a), y = fsign(W, b);
  return fput(W, y == -1 ? 0 : W <= 64 ? (fu)(fi)((int64_t)x % (int64_t)y) : (fu)(x % y));
}
FN uint8_t fast_fits(fo w, fo n) { return lean_is_scalar(n) ? lean_unbox(n) <= fmask(W) : ((fbig *)n)->size <= 2 && fread(n) <= fmask(W); }
FN lean_object *fast_to_int(fo w, fo a) {
  fi x = fsign(W, a);
  if (W <= 32 || (x >= LEAN_MIN_SMALL_INT && x <= LEAN_MAX_SMALL_INT)) return lean_int64_to_int((int64_t)x);
  return x < 0 ? flarge(-(fu)x, -1) : flarge((fu)x, 1);
}
FN lean_object *fast_of_int(fo w, fo n) {
  if (lean_is_scalar(n)) return fput(W, (fu)(fi)lean_scalar_to_int64(n));
  return fput(W, ((fbig *)n)->size < 0 ? -fread(n) : fread(n));
}
/* A copy of a part of an array. */
static inline lean_object *fast_part(fo a, fo from, fo count) {
  size_t f = lean_unbox(from), n = lean_unbox(count);
  lean_object *r = lean_alloc_array(n, n);
  for (size_t i = 0; i < n; i++) {
    lean_object *x = lean_array_get_core(a, f + i);
    lean_inc(x);
    lean_array_set_core(r, i, x);
  }
  return r;
}
/* A slice holds an array, a start, a length and the count of the slices that have lent it their array. It is written in
   place if nothing else holds the array. */
#define ARR(s) lean_ctor_get(s, 0)
#define NUM(s, k) lean_unbox(lean_ctor_get(s, k))
FN lean_object *fslice(lean_object *a, size_t off, size_t len, size_t lent) {
  lean_object *s = lean_alloc_ctor(0, 4, 0);
  lean_ctor_set(s, 0, a), lean_ctor_set(s, 1, lean_box(off)), lean_ctor_set(s, 2, lean_box(len)), lean_ctor_set(s, 3, lean_box(lent));
  return s;
}
FN int fsole(fo s) { return s->m_rc == 1 && (size_t)ARR(s)->m_rc == 1 + NUM(s, 3); }
static lean_object *fcopy(lean_object *s) {
  lean_object *r = fslice(fast_part(ARR(s), lean_ctor_get(s, 1), lean_ctor_get(s, 2)), 0, NUM(s, 2), 0);
  lean_dec_ref(s);
  return r;
}
FN lean_object *fast_own(lean_object *s) { return LEAN_LIKELY(fsole(s)) ? s : fcopy(s); }
FN lean_object *fast_put(lean_object *s, fo i, lean_object *x) {
  s = fast_own(s);
  lean_object **p = lean_array_cptr(ARR(s)) + NUM(s, 1) + lean_unbox(i);
  fdrop(*p);
  *p = x;
  return s;
}
FN lean_object *fast_lend(fo s, fo at, fo count, fo more) {
  lean_inc_ref(ARR(s));
  return fslice(ARR(s), NUM(s, 1) + lean_unbox(at), lean_unbox(count), NUM(s, 3) + lean_unbox(more));
}
/* Writes t into s from the place at, unless t lies there already. */
static inline lean_object *fast_back(lean_object *s, fo at, fo count, lean_object *t) {
  size_t n = lean_unbox(count) < NUM(t, 2) ? lean_unbox(count) : NUM(t, 2);
  if (ARR(t) != ARR(s) || NUM(t, 1) != NUM(s, 1) + lean_unbox(at)) {
    s = fast_own(s);
    lean_object **to = lean_array_cptr(ARR(s)) + NUM(s, 1) + lean_unbox(at), **from = lean_array_cptr(ARR(t)) + NUM(t, 1);
    for (size_t i = 0; i < n; i++) lean_inc(from[i]), fdrop(to[i]), to[i] = from[i];
  }
  lean_dec_ref(t);
  return s;
}
FN lean_object *fast_refill(lean_object *s, lean_object *t) {
  if (NUM(s, 3) && fsole(s)) return fast_back(s, lean_box(0), lean_ctor_get(s, 2), t);
  lean_dec_ref(s);
  return t;
}
FN lean_object *fast_push(lean_object *s, lean_object *x) {
  if (!(s->m_rc == 1 && NUM(s, 2) == lean_array_size(ARR(s)))) s = fcopy(s);
  lean_ctor_set(s, 0, lean_array_push(ARR(s), x)), lean_ctor_set(s, 2, lean_box(NUM(s, 2) + 1));
  return s;
}
/* The last rounds of Keccak-p[1600] (FIPS 202, sections 3.2 and 3.3), for keccak.txt. Lane (x, y) is s[x + 5 y]. */
#define EACH(i) _Pragma("GCC unroll 5") for (int i = 0; i < 5; i++)
static lean_object *fast_keccak(lean_object *a, fo rounds) {
  static const unsigned char rho[5][5] = { /* [y][x] */
    {0, 1, 62, 28, 27}, {36, 44, 6, 55, 20}, {3, 10, 43, 25, 39}, {41, 45, 15, 21, 8}, {18, 2, 61, 56, 14}};
  static const uint64_t rc[24] = {
    0x0000000000000001u, 0x0000000000008082u, 0x800000000000808au, 0x8000000080008000u,
    0x000000000000808bu, 0x0000000080000001u, 0x8000000080008081u, 0x8000000000008009u,
    0x000000000000008au, 0x0000000000000088u, 0x0000000080008009u, 0x000000008000000au,
    0x000000008000808bu, 0x800000000000008bu, 0x8000000000008089u, 0x8000000000008003u,
    0x8000000000008002u, 0x8000000000000080u, 0x000000000000800au, 0x800000008000000au,
    0x8000000080008081u, 0x8000000000008080u, 0x0000000080000001u, 0x8000000080008008u,
  };
  size_t n = lean_unbox(rounds);
  uint64_t s[25];
  for (int i = 0; i < 25; i++) s[i] = (uint64_t)fget(64, lean_array_get_core(a, i));
  for (int i = n < 24 ? 24 - n : 0; i < 24; i++) {
    uint64_t b[25], c[5], d[5];
    EACH(x) c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
    EACH(x) d[x] = c[(x + 4) % 5] ^ (c[(x + 1) % 5] << 1 | c[(x + 1) % 5] >> 63);
    EACH(y) EACH(x) { /* theta, rho, pi */
      int u = (x + 3 * y) % 5, k = rho[x][u];
      uint64_t v = s[u + 5 * x] ^ d[u];
      b[x + 5 * y] = v << k | v >> (-k & 63);
    }
    EACH(y) EACH(x) s[x + 5 * y] = b[x + 5 * y] ^ (~b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]); /* chi */
    s[0] ^= rc[i]; /* iota */
  }
  for (int i = 0; i < 25; i++) a = fast_set(a, lean_box(i), fput(64, s[i]));
  return a;
}
#undef EACH
#undef W
