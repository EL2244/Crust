// row.h: parameters, wire format and field kernels of the row proof (Section D) for the 52-call path statement.
// Build with -DNCALL=438, and -DHR=24 for SHAKE256 in place of TurboSHAKE256.
#include "params.h"
#include "field8.h"
#include "blake3.h"

// ---- parameters (Section G)
enum { RM = 256, RK = 512, RR = 93, RT = 16, RDEP = 12, ROWS = 376, LANES = 156, SLOTS = 180, CALLS = 52, GROUPS = 13, GRIND4 = 16,
       GLEN = RK + RR, ZLEN = RK + 256, PLEN = 2 * RM - 1, RG = ROWS / 8 };
// Rows. Lane l = 13 r + G holds calls 4G .. 4G+3 before the quadratic map of round r.
enum { R_Q = 0, R_LANE = 192, R_N1 = 348, R_N2, R_M1, R_M2, R_OUT = 352, R_M3 = 365, R_MP, R_PAD8, R_PAD = 368 };
// Component c = 2u + p. Components 0..24 are Keccak's lanes, 25 is the selector, 26 the sum of the children, 30 and 31 the tail.
enum { C_SEL = 25, C_SUM = 26, GATES = 26 };
#define MUX(c) (13 * ((c) & 3) + ((c) >> 2))      // the lane whose last gate selects the child of call c
// Wire: x | stub | key | nonces | g | P | z1 z2 z3 | leaves | siblings
enum { W_X = 0, W_STUB = 32, REC = 160, W_KEY = 160, W_NONCE = 192, W_G = 216, W_P = W_G + 8 * GLEN, W_Z = W_P + 16 * PLEN,
       W_LEAF = W_Z + 6 * ZLEN, LEAF = 32 + 2 * ROWS + 8, W_SIB = W_LEAF + RT * LEAF, RWIRE = W_SIB + RT * RDEP * 64 };
// The calls of Check
#define BLK(n) (((n) + 1) / 136 + 1)
enum { K_LEAF = 0, K_NODE = RT * BLK(LEAF), K_TOP = K_NODE + RT * RDEP, K_G = K_TOP + RT - 1, K_P = K_G + BLK(8 * GLEN),
       K_Z = K_P + BLK(16 * PLEN), K_CHAIN = K_Z + BLK(6 * ZLEN), K_END = K_CHAIN + 4 };
_Static_assert(K_END == NCALL, "build with -DNCALL=438");
enum { H_LEAF = 0x51, H_NODE, H_TOP, H_G, H_P, H_Z, H_CHAIN, H_PATH };      // role bytes
#define BQ(x) _mm512_set1_epi64(x)
#define BB(x) _mm512_set1_epi8(x)
#define BF(x) _mm512_broadcast_i32x4(x)
#define GMU(a, b) _mm512_gf2p8mul_epi8(a, b)
#define AL __attribute__((aligned(64)))
AI F ld(const void* p) { return _mm_loadu_si128(p); }
AI F xp(int i) { return uf((u128)1 << i); }
AI int bit(const void* p, int i) { return ((const u8*)p)[i >> 3] >> (i & 7) & 1; }

// Tests alter the hash for one role, in wallets and aggregator alike. odd = 256 kind + role. Kind 1 sets a capacity bit before the first call,
// 2 flips it between calls, 3 changes the role byte, and 4 flips a bit of each child. Kinds 5 to 8 flip a bit of a link: id, the link before, rt_1, rt_3.
static int odd;
#define ODD(kind, role) (u64)(odd == 256 * (kind) + (role))
#define ODD_LINK(r, l) ((l) == 4 ? !(r) && ODD(5, H_CHAIN) : (l) == 7 ? (r) == 1 && ODD(6, H_CHAIN) : (l) == 8 && ((r) ? (r) == 2 && ODD(8, H_CHAIN) : ODD(7, H_CHAIN)))

// ---- the hash h: message, role byte, 0x1F ... 0x80, at rate 136
static void h64(int role, const void* msg, size_t n, u8* out) {
  u64 s[25] = {0}, w[17]; const u8* m = msg; s[24] = ODD(1, role); s[0] = s[8] = ODD(4, role);
  for (; n >= 136; m += 136, n -= 136) { memcpy(w, m, 136); for (int i = 0; i < 17; i++) s[i] ^= w[i]; kp(s, HR); s[24] ^= ODD(2, role); }
  u8* b = (u8*)s; for (size_t i = 0; i < n; i++) b[i] ^= m[i];
  if (role >= 0) { b[n++] ^= role ^ ODD(3, role) << 5; if (n == 136) kp(s, HR), n = 0; }
  b[n] ^= 0x1f; b[135] ^= 0x80; kp(s, HR); memcpy(out, s, 64);
}
// Eight strings of nl lanes at once. in, out (may be null) receive the inputs and outputs of the calls.
AI void h64x8(int role, const V* m, int nl, V* in, V* out, V* digest) {
  V A[25]; U_ for (int i = 0; i < 25; i++) A[i] = ZE;
  A[24] = BQ(ODD(1, role)); A[0] = A[8] = BQ(ODD(4, role));
  for (;; m += 17, nl -= 17) {
    int last = nl < 17;
    if (!last) { U_ for (int i = 0; i < 17; i++) A[i] = vx(A[i], m[i]); }
    else { for (int i = 0; i < nl; i++) A[i] = vx(A[i], m[i]); A[nl] = vx(A[nl], BQ(0x1f00 | (role ^ ODD(3, role) << 5))); A[16] = vx(A[16], BQ(1ULL << 63)); }
    if (in) { U_ for (int i = 0; i < 25; i++) _mm512_stream_si512(in + i, A[i]); in += 25; }
    kp8(A, HR);
    if (out) { U_ for (int i = 0; i < 25; i++) _mm512_stream_si512(out + i, A[i]); out += 25; }
    if (last) break;
    A[24] = vx(A[24], BQ(ODD(2, role)));
  }
  U_ for (int i = 0; i < 8; i++) digest[i] = A[i];
}
#define CHAIN_PAD ((u64)H_CHAIN << 48 | 0x9fULL << 56)      // lane 16 of a link, above the 6-byte nonce

// ---- B = GF(2^16) as GF(256)[W]/(W^2 + W + nu). Bit u of a symbol is the coefficient of e_u = beta_u.
// TB[16 v + u] = eps_v e_u is a basis of F. The first 64 elements span K64.
static F TB[128]; static LM to_tower, from_tower, frob64;
static u16 LG[65536], EX[131072], PT[65536], CLS[65536], DUAL[16], TRM; static u8 NU;
static V PMR, VNU;
AI u16 bmul(u16 a, u16 b) { return a && b ? EX[LG[a] + LG[b]] : 0; }
AI u16 binv(u16 a) { return EX[65535 - LG[a]]; }
AI F emb(u64 a) { return lm_ap(&from_tower, _mm_cvtsi64_si128(a)); }      // an element of B or K64
AI int in_k64(F a) { return fe(lm_ap(&frob64, a), a); }
typedef struct { V l, h, s; } B3;                                          // 64 symbols: low bytes, high bytes, their sum
AI B3 b3of(V l, V h) { return (B3){l, h, vx(l, h)}; }
AI B3 b3mul(B3 a, B3 b) { V m0 = GMU(a.l, b.l); return b3of(vx(m0, GMU(GMU(a.h, b.h), VNU)), vx(m0, GMU(a.s, b.s))); }
AI B3 b3const(u16 a) { return b3of(BB(a), BB(a >> 8)); }
// Eight symbols, each repeated through a 64-bit word
AI B3 b3words(const u16* a) { V x = _mm512_cvtepu16_epi64(ld(a)), k = _mm512_set4_epi32(0x08080808, 0x08080808, 0, 0); return b3of(_mm512_shuffle_epi8(x, k), _mm512_shuffle_epi8(x, vx(k, BB(1)))); }
#define FIN(m0, m1, m2, lo, hi) { lo = vx(m0, GMU(m2, VNU)); hi = vx(m0, m1); }      // products of low, sum and high bytes to a symbol

// ---- F2-linear maps into F. An E holds eight elements. PB turns it into planes: word b of the result has byte b of all eight.
typedef struct { V m[16][2]; } Map;             // word o of m[b][h]: the matrix from input byte b to output byte 8h + o
#define TRN(x) AF(BQ(0x0102040810204080ULL), x)      // eight columns, last first, to a matrix
AI E load8(const F* a) { V x = VL(a), y = VL(a + 4); return (E){_mm512_permutex2var_epi64(x, _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), y), _mm512_permutex2var_epi64(x, _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15), y)}; }
AI void store8(F* a, E e) { VS(a, _mm512_permutex2var_epi64(e.l, _mm512_setr_epi64(0, 8, 1, 9, 2, 10, 3, 11), e.h)); VS(a + 4, _mm512_permutex2var_epi64(e.l, _mm512_setr_epi64(4, 12, 5, 13, 6, 14, 7, 15), e.h)); }
AI E planes(E a) { return (E){PB(a.l), PB(a.h)}; }
AI void map_byte(Map* M, int b, E images) { M->m[b][0] = TRN(_mm512_permutexvar_epi8(PMR, images.l)); M->m[b][1] = TRN(_mm512_permutexvar_epi8(PMR, images.h)); }
static void map_images(Map* M, const F* im, int bytes) { for (int b = 0; b < bytes; b++) map_byte(M, b, load8(im + 8 * b)); }
// Bit i of the output is the parity of rows[i] and the input
static void map_rows(Map* M, const F* rows) {
  for (int h = 0; h < 2; h++) { V a[8], b[8];
    U_ for (int o = 0; o < 8; o++) { E r = load8(rows + 64 * h + 8 * o); a[o] = _mm512_permutexvar_epi8(PMR, r.l); b[o] = _mm512_permutexvar_epi8(PMR, r.h); }
    t8(a); t8(b); U_ for (int i = 0; i < 8; i++) M->m[i][h] = a[i], M->m[8 + i][h] = b[i]; }
}
// Planes in memory to planes
AI E map_planes(const Map* M, const u64* x, const int bytes) {
  V l = ZE, h = ZE;
  U_ for (int b = 0; b < bytes; b += 2) { V p = BQ(x[b]), q = BQ(x[b + 1]); l = vx3(l, AF(p, M->m[b][0]), AF(q, M->m[b + 1][0])); h = vx3(h, AF(p, M->m[b][1]), AF(q, M->m[b + 1][1])); }
  return (E){l, h};
}
AI E map_to_planes(const Map* M, E a) { E AL p = planes(a); return map_planes(M, (u64*)&p, 16); }
AI E map8(const Map* M, E a) { return planes(map_to_planes(M, a)); }
// Word i of the result is the sum of the eight words of a[i]
AI V sum_words(const V* a) { V b[4], c[2];
  U_ for (int i = 0; i < 4; i++) b[i] = vx(UL(a[2 * i], a[2 * i + 1]), UH(a[2 * i], a[2 * i + 1]));
  U_ for (int i = 0; i < 2; i++) c[i] = vx(_mm512_shuffle_i64x2(b[2 * i], b[2 * i + 1], 0x88), _mm512_shuffle_i64x2(b[2 * i], b[2 * i + 1], 0xdd));
  return vx(_mm512_shuffle_i64x2(c[0], c[1], 0x88), _mm512_shuffle_i64x2(c[0], c[1], 0xdd)); }
static Map Tower, Gram;      // tower coordinates to F; a to the row of y -> Tr(a y)
static V KM[8];              // byte 8a + b of the matrix of multiplication by an element of K64 is the sum of its bytes times KM
// o[i] = c a^i for i < n, n a multiple of 4
static void powers(F a, F c, int n, F* o) { F a2 = fs(a), a4 = fs(a2); o[0] = c; o[1] = fm(c, a); o[2] = fm(c, a2); o[3] = fm(o[1], a2);
  if (n > 4) VS(o + 4, vm(VL(o), BF(a4))); V s = BF(fs(a4)); for (int i = 8; i < n; i += 4) VS(o + i, vm(VL(o + i - 8), s)); }
// 1 + a + ... + a^(2^k - 1)
static F geom(F a, int k) { F r = F1; for (; k--; a = fs(a)) r = fm(r, fx(F1, a)); return r; }
// Coefficients on X^i to coefficients on the basis of the additive FFT, and back: divisions by s_k, which has binary coefficients
#define TO_NOVEL(a, m, XOR) for (int k_ = (m) - 1; k_ > 0; k_--) for (int s_ = 0; s_ < 1 << (m); s_ += 2 << k_) for (int i_ = s_ + (2 << k_) - 1; i_ >= s_ + (1 << k_); i_--) \
  for (int j_ = (k_ - 1) & k_;; j_ = (j_ - 1) & k_) { int t_ = i_ - (1 << k_) + (1 << j_); a[t_] = XOR(a[t_], a[i_]); if (!j_) break; }
#define FROM_NOVEL(a, m, XOR) for (int k_ = 1; k_ < (m); k_++) for (int s_ = 0; s_ < 1 << (m); s_ += 2 << k_) for (int i_ = s_ + (1 << k_); i_ < s_ + (2 << k_); i_++) \
  for (int j_ = (k_ - 1) & k_;; j_ = (j_ - 1) & k_) { int t_ = i_ - (1 << k_) + (1 << j_); a[t_] = XOR(a[t_], a[i_]); if (!j_) break; }

// ---- the linear layer of Keccak and its inverse
static void lin(const u64* a, u64* b) { u64 c[5]; for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
  for (int x = 0; x < 5; x++) { u64 d = c[(x + 4) % 5] ^ rol(c[(x + 1) % 5], 1); for (int y = 0; y < 5; y++) b[PIx(x, y)] = rol(a[x + 5 * y] ^ d, RHO[x + 5 * y]); } }
static void lin_inv(const u64* b, u64* a) { u64 c[5] = {0}, d[5];
  for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++) c[x] ^= a[x + 5 * y] = rol(b[PIx(x, y)], (64 - RHO[x + 5 * y]) & 63);
  for (int i = 0; i < 7; i++) { int s = i < 6 ? (1 << i) % 5 : 2, r = i < 6 ? 1 << i : 0; for (int x = 0; x < 5; x++) d[x] = c[x] ^ c[(x + 5 - s) % 5] ^ rol(c[(x + s) % 5], r); memcpy(c, d, 40); }
  for (int i = 0; i < 25; i++) a[i] ^= c[(i % 5 + 4) % 5] ^ rol(c[(i % 5 + 1) % 5], 1); }
#define NEXT(g, k) ((g) / 5 * 5 + ((g) + (k)) % 5)      // the lane k places on in the same row of five

static void field_init(void) {
  f_init(); u8 p[2][64]; for (int i = 0; i < 64; i++) p[0][i] = i % 8 * 8 + i / 8, p[1][i] = (7 - i % 8) * 8 + i / 8;
  PM = VL(p[0]); PMR = VL(p[1]); NU = W8[128]; VNU = BB(NU);
  F c[128], inv[128], g = fx(xp(1), fsn(xp(1), 64)), e = F1;
  for (int v = 0; v < 4; v++, e = fm(e, g)) for (int u = 0; u < 16; u++) { TB[16 * v + u] = fm(e, fm(IO[1 << (u & 7)], u > 7 ? CB[8] : F1)); TB[64 + 16 * v + u] = fm(TB[16 * v + u], xp(1)); }
  if (!lm_inv(TB, inv)) abort(); lm_make(&from_tower, TB); lm_make(&to_tower, inv); map_images(&Tower, TB, 16);
  for (int i = 0; i < 128; i++) c[i] = fsn(xp(i), 64); lm_make(&frob64, c);
  for (int i = 0; i < 65536; i++) PT[i] = lm_ap(&to_tower, WF[i])[0];
  for (int a = 256;; a++) { F x = F1; int i = 0; do { u16 t = lm_ap(&to_tower, x)[0]; EX[i] = EX[i + 65535] = t; LG[t] = i++; x = fm(x, WF[a]); } while (!fe(x, F1)); if (i == 65535) break; }
  for (int i = 1; i < 65536; i++) { u32 l = LG[PT[i]], m = l; for (int k = 0; k < 15; k++) { l = 2 * l % 65535; if (l < m) m = l; } CLS[i] = m; }
  for (int u = 0; u < 16; u++) { u16 s = 0, y = 1 << u; for (int i = 0; i < 16; i++) s ^= y, y = bmul(y, y); TRM |= s << u; }
  for (int a = 1; a < 65536; a++) { int m = 0; for (int u = 0; u < 16; u++) m |= __builtin_parity(bmul(a, 1 << u) & TRM) << u; if (!(m & (m - 1))) DUAL[__builtin_ctz(m)] = a; }
  u8 tr[255]; for (int i = 0; i < 255; i++) { F y = fm(xp(i / 2), xp(i - i / 2)), s = F0; for (int k = 0; k < 128; k++) s = fx(s, y), y = fs(y); tr[i] = s[0]; }
  for (int i = 0; i < 128; i++) { u128 r = 0; for (int k = 0; k < 128; k++) r |= (u128)tr[i + k] << k; c[i] = uf(r); } map_images(&Gram, c, 16);
  for (int k = 0; k < 8; k++) for (int b = 0; b < 8; b++) { u64 y = lm_ap(&to_tower, fm(TB[8 * k], TB[8 * b]))[0]; for (int a = 0; a < 8; a++) ((u8*)(KM + k))[8 * a + b] = y >> 8 * a; }
  u64 a[25], b[25], d[25]; for (int i = 0; i < 25; i++) a[i] = RC[i % 24] * (2 * i + 1); lin(a, b); lin_inv(b, d); if (memcmp(a, d, 200)) abort();
  u8 o[64]; h64(-1, 0, 0, o);      // the empty string under TurboSHAKE256 and SHAKE256
  if (memcmp(o, HR == 12 ? "\x36\x7a\x32\x9d\xaf\xea\x87\x1c" : "\x46\xb9\xdd\x2b\x0b\xa8\x8d\x13", 8)) puts("hash self-test fails"), abort();
}
