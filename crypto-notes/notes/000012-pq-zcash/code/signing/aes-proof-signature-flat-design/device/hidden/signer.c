// The hidden-key signer of Section S1 in aes-proof-signature-hiding (formats 3, 4 and, with -DP4=1, 7, 8) on a Cortex-M4, from the seed and the host's word sigma. Test code.
// It computes the commitment itself (part 9, with om = rest = 0), signs in two passes, compares them, wipes, checks the staged bytes and sends.
// -DTESTS=1 adds the self-tests of Section S11; -DSTREAM=1 recomputes the weights of the last claim to save memory.
// Build with -DFRAME -DWALLET and shared/aes-signer/device/wallet.c, on kernels32.s (P5) or kernels24.s (P4).
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned u32; typedef unsigned long long u64;
typedef struct { u64 a, b; } L; typedef volatile u32 vu;
#include "tables32.h"
#include "unpack.h"
#ifndef KAT
#define KAT 0
#endif
#ifndef KM
#define KM 4
#endif
#ifndef FIXC   // trace test: the challenges and the public multipliers mu are fixed, and one public operand is replaced by a challenge
#define FIXC 0
#endif
#ifdef FAST
enum { FMT = 4 + 4 * P4, N = 1536, HT = 6, HB = 11, LO = 20, G1 = 0, GR = 1, CAP = 110, CUT = 50300 };
#else
enum { FMT = 3 + 4 * P4, N = 3072, HT = 7, HB = 12, LO = 17, G1 = 10, GR = 2, CAP = 113, CUT = 70000 };
#endif
enum {
  CLAIMS = 5 - P4, GATES = P4 ? 1088 : 1536, USED = P4 ? 1067 : 1532, WIRES = P4 ? 1136 : 1600,
  EARLY_GATES = P4 ? 896 : 1344, KEY_GATES = P4 ? 960 : 1408, FORK_GATES = P4 ? 1052 : 1512,
  ETA = 6, D1 = 16 + LO, ROWS = P4 ? 15 : 19, NC = ROWS + 2, NR = NC + ETA,
  WIDTH = P4 ? 24 : 32,                       // words in a column, as the kernels hold it
  STMT = 36 + 4 * (CLAIMS - 1),               // 32-bit words of (gid, c, mu, m)
  PACKS = (USED + 3) / 4, VARS = WIRES + 81, SYMS = WIRES / 8 + 11, CELLS = 16 * (ROWS + 2),
  ML = 32 + 8 * ETA * D1 + 16 * (34 + D1) + (G1 ? 3 : 0) + 18, LEN = ML + 8 * ROWS * LO + 32 * CAP,
  T_GID = 0, T_KEY, T_SID, T_KC, T_RND, T_LEAF, T_NODE, T_ROOT, T_ABS, T_COIN, T_PIN, T_DER, T_NU, T_PAD
};
#define FOR(i, n) for (int i = 0; i < (int)(n); i++)
#define NI __attribute__((noinline))
#define AD(tag, e, i) (14u << 22 | (tag) << 16 | (e) << 8 | (i))
#define WIDE 0x80000000u
#include "frame.h"

static const u32 ZW[16];
static void cpb(void *d, const void *s, u32 n) { FOR(i, n) ((volatile u8 *)d)[i] = ((u8 *)s)[i]; }
static NI void cpw(void *d, const void *s, u32 n) { FOR(i, n) ((vu *)d)[i] = ((u32 *)s)[i]; }
static NI void clr(void *p, int n) { FOR(i, n / 4) ((vu *)p)[i] = 0; }
void hc(void *o, const void *key, const void *block, u32 lo, u32 hi), fft0(u32 *), fft1(u32 *), cvt(const void *, void *),
     bfm(u32 *x, u32 *y, const u32 *t, u32 *table), x16(void *a, const void *b), cpy(void *d, const void *s, int n);
extern void (*const SH[15])(u32 *, int);
#define hash(o, key, block, lo, hi) hc(o, key, block, (lo) | FMT << 24, hi)
static NI void chain(u32 a, u32 *state, const u32 *w, int n) {
  for (; n > 0; n -= 16, w += 16) { u32 b[16]; clr(b, 64); cpw(b, w, n < 16 ? n : 16); hash(state, state, b, 0, a++); }
}
#include "field.h"
#include "relation.h"

// Public once released: the statement, sid and the key; the build name, the root, the last call's key and block, the nonce and the positions.
typedef struct { u32 stmt[STMT], sid_[8], key[8], bid[8], root[8], pre[24], n; u16 J[LO + 1]; } Record;
static Record Q[2 + !!KAT] XB, *q_;
static struct { u32 zc[8], kc[16], h_[16], wire_[WIRES / 4], input_[4 * SYMS - WIRES / 4 > GATES / 4 && STREAM ? 4 * SYMS - WIRES / 4 : GATES / 4]; L W_[26], f_[11]; } S_ XB;
static struct { u8 slack[P4 ? 4096 - 8 * WIDTH * LO : 0]; u64 c_[D1][WIDTH]; } C_ XB;   // coefficient i of row r; the low coefficients double as a table of 4 kB
static u8 stage[ML + 3 & ~3] XB __attribute__((aligned(4)));
static union {
  struct { u32 col[LO][2 * ROWS], nd[CAP][8], rest[LO][16], w[16][2 * WIDTH], T[256], st[HT + 2][8], y[64]; } t;
  L l[STREAM ? 947 : VARS + 512 + 43];
} U XU;
static u32 op, rd, lane, columns, kat, acc, mid[16];
u32 out; vu bad[2];
#define h S_.h_
#define wire S_.wire_
#define input S_.input_
#define W S_.W_
#define f S_.f_
#define c C_.c_
#define sid q_->sid_
#define TABLE ((L *)&C_)
#define CELL(s) c[LO + ((s) & 15)][(s) >> 4]
#define PUB ((u64 *)q_->stmt + 4)
#define MU ((L *)q_->stmt + 7)
#define refuse() (bad[0] = bad[1] = 1)

static NI void same(const void *a, const void *b, int n) {
  FOR(i, n) if (((vu *)a)[i] != ((vu *)b)[i]) bad[0] = 1;
  while (n--) if (((vu *)b)[n] ^ ((vu *)a)[n]) bad[1] = 1;
}

// ---- keys, the commitment and the tape
static void keys(u32 *o, const u32 *seed, int i) { u32 b[16]; clr(b, 64); cpw(b, NETP, 8); b[8] = 1; b[10] = IDX; hc(o, seed, b, 0, AD(T_KEY, 0, i)); }
void lskey(u32 *pk, const u32 *seed, u32 *w) { keys(w, seed, 0); aes(w, 0, ZW, (u64 *)(w + 60), 0, 0); cpw(pk, w + 60, 8); clr(w, 272); }

static NI void fill(int n) { u64 t[8]; FOR(r, NR) FOR(i, n) { if (i % 8 == 0) hash(t, S_.zc, S_.kc, i / 8, AD(T_RND, r, 0) | WIDE); c[i][r] = t[i % 8]; } }

// Inputs of the two lanes and of the known answer: seed, key, message, build name, sigma, noise
static const u32 *const INPUTS[2 + !!KAT][6] = {
  {SEEDP(0), KEYP(0), MSGP(0), Q[0].bid, REQP(0), NOISEP}, {SEEDP(1), KEYP(1), MSGP(1), Q[1].bid, REQP(1), NOISEP},
#if KAT
  {TW[3], Q[2].key, TW[KM % 12] + KM / 12, TW[10] + 1, TW[11] + 2, TW[9] + 3}
#endif
};
static NI void commit(const u32 *const *in) {
  static const u64 SET[8] = {1, 2 + P4, N | 16 << 16 | (u64)LO << 32 | (u64)ETA << 48, G1 | GR << 16 | (u64)CAP << 32 | 7ull << 48, HT}, ID[8] = {2 + P4};
  u32 *w = (u32 *)U.l, *key = w + 96, *s = key + 64, *gid = q_->stmt, *m = gid + STMT - 8, *secret = wire + GATES / 4;
  L *e = (L *)q_->key, *g = (L *)PUB, *mu = MU, *u = U.l + 64, *nu = u + 12; u64 d[2] = {0, 0};
  keys(key, in[0], 0); keys(S_.zc, in[0], 1); cpw(secret, key, 8);
  aes(key, 0, ZW, &e->a, input, wire); same(e, in[1], 8); cpw(m, in[2], 8);
  hash(gid, NETP, SET, 0, AD(T_GID, 0, 0));
  cpw(w, e, 8); cpw(w + 8, m, 8); hash(s, in[4], w, 0, AD(T_DER, 0, 0) | WIDE);        // (s, rho)
  if (P4) { cpw(d, m, 4); FOR(i, 2) g64(d + i, UNPACK); }
  cpw(key, s + 8, 8); cpw(secret + 8, key, KEY_WORDS(1)); aes(key, 1, (u32 *)d, &g->a, input, wire);
  FOR(i, 3) hc(nu + 4 * i, NETP, ID, i, AD(T_NU, 0, 0) | WIDE);
  FOR(i, 5) hash(u + 2 * i, s, ZW, i, AD(T_PAD, 0, 0));
  FOR(j, CLAIMS) add(u + j, g + j);
  FOR(j, 5) FOR(i, CLAIMS) mul_add(u + CLAIMS + j, nu + i + j, g + i);
  if (P4) cpw(u + 9, m, 4), cpw(g + 4, m, 4);
  cpw(s, gid, 8); chain(AD(T_PIN, 0, 0), s, (u32 *)u, 32); clr(u + 10, 32); hash(w, s, u + 8, 0, AD(T_PIN, 0, 2) | WIDE); cpw(mu, FIXC ? TW[5] : w, 4 * (CLAIMS - 1));
  FOR(j, CLAIMS) if (j < 2) add(g + j, e + j); else mul_add(g + j, mu + j - 2, e), mul_add(g + j, mu + j - 1, e + 1);
  cpw(sid, gid, 8); chain(AD(T_SID, 0, 0), sid, gid + 8, STMT - 8);
  cpw(w, in[3], 8); cpw(w + 8, gid, STMT); hash(w + 8 + STMT, in[4], ZW, 0, AD(T_DER, 1, 0)); cpw(w + 16 + STMT, in[5], 8); cpw(w + 24 + STMT, secret, 8 + KEY_WORDS(1));
  cpw(S_.kc, S_.zc, 8); chain(AD(T_KC, 0, 0), S_.kc, w, 32 + STMT + KEY_WORDS(1)); cpw(S_.kc + 8, sid, 8);
  fill(D1); FOR(i, WIRES / 8) CELL(96 + i) = pack((u8 *)wire + 8 * i);
}

// ---- the transcript
static void emit(const void *p, int n) { if (lane) cpb(stage + op, p, n); op += n; }
static NI void absorb(const void *m, int n, u32 *b) {   // n words; b gets the key and the block of the last call
  cpw(b, h, 8); chain(AD(T_ABS, rd, 0), b, m, n / 16 * 16); clr(b + 8, 64); cpw(b + 8, (u32 *)m + n / 16 * 16, n % 16);
}
// One round: the message of n words, the least nonce with g zero bits (short searches run a fixed count), and `words` words of challenge, with room for whole blocks.
static NI void round_(const void *m, int n, int g, void *coin, int words) {
  u32 b[24], x = 0, *p = b + 8 + n % 16;
  if (rd) emit(m, 4 * n);
  absorb(m, n, b); if (FIXC) clr(b, 96);
  if (g) {
    u32 found = 0, fixed = !rd ? 0 : g > 3 ? 430 : g > 1 ? 208 : 40, nonzero = rd > 16;
    for (*p = 0; *p < fixed || !found && *p < (!rd ? 28 << G1 : g > 1 ? 999 : 256); ++*p) {
      hash(h, b, b + 8, 0, AD(T_COIN, rd, 0));
      u32 y = h[6] << (32 - g), o = h[0] | h[1] | h[2] | h[3] | !nonzero;
      y = ~found & ~-((y | -y) >> 31) & -((o | -o) >> 31); x |= *p & y; found |= y;
    }
    if (!found) refuse();
    emit(&x, !rd ? 3 : g > 1 ? 2 : 1);
  }
  *p = x; hash(h, b, b + 8, 0, AD(T_COIN, rd, 0) | WIDE); cpw(coin, h, 4);
  if (words > 4) { cpw((u32 *)coin + 4, h + 8, 8); for (int i = 12, j = 1; i < words; i += 16) hash((u32 *)coin + i, b, b + 8, j++, AD(T_COIN, rd, 0) | WIDE); }
  rd++;
}

// ---- the tree
static void leaf(u32 *o, const u32 *y, int p) { hash(o, sid, y, p, AD(T_LEAF, 0, 0)); FOR(i, WIDTH / 8 - 1) hash(o, o, y + 16 + 16 * i, p, AD(T_LEAF, 0, i + 1)); }
#define SIBLINGS(hit, siblings) \
  static int hit(const u16 *J, int v, int p) { FOR(i, LO) if (J[i] >> v == p) return i + 1; return 0; } \
  static int siblings(const u16 *J, u8 *o) { int n = 0, t = N >> HT; \
    FOR(v, HT + 1) { o[v] = n; FOR(i, LO) if (hit(J, v, J[i] >> v) == i + 1) { if (v < HT) n += !hit(J, v, J[i] >> v ^ 1); else t--; } } return n + t; }
SIBLINGS(hit, siblings)
static void shift(int q) {   // c(X) -> c(X + x_(32 q))
  u32 t[16];
  if (q) FOR(i, 6) {
    int general = i > 4 || q > 7 || q & q + 1;
    if (general) { clr(t, 64); for (u32 x = 32 * q >> i; x; x &= x - 1) x16(t, TW[__builtin_ctz(x)]); }
    for (int b = 0; b + (1 << i) < D1; b += 2 << i) {
      int n = D1 - b - (1 << i); if (n > 1 << i) n = 1 << i;
      if (!general) SH[5 * (31 - __builtin_clz(q)) + i]((u32 *)c[b], 8 * n - P4);
      else FOR(e, n) bfm((u32 *)c[b + e], (u32 *)c[b + e + (1 << i)], t, U.t.T);
    }
  }
}
// Lane A computes the root. Lane B also keeps the opened columns and their siblings.
static NI void tree(void) {
  enum { B = WIDTH / 8 };
  u32 (*w)[2 * WIDTH] = U.t.w, (*st)[8] = U.t.st, *y = U.t.y; u8 o[HT + 1]; const u16 *J = q_->J;
  zap(&U, sizeof U); if (lane) siblings(J, o);
  FOR(i, D1) {   // to bit planes
    clr(y, 8 * WIDTH);
    FOR(r, NR) { g64(c[i] + r, INV); u32 a = c[i][r], b = c[i][r] >> 32;
      FOR(k, 8) y[B * k + r / 8] |= (a >> 4 * k & 15) << 4 * (r & 7), y[WIDTH + B * k + r / 8] |= (b >> 4 * k & 15) << 4 * (r & 7); }
    cpy(c[i], y, 1);
  }
  int sp = 0, last = 0; cpw(q_->root, sid, 8); MK(22);
  FOR(cs, columns / 16) {
    if (cs & 1) { cpy(w, c, 16); FOR(e, 16 * B) x16(*w + 16 * e, c[16] + 8 * e); fft1(*w); }
    else { shift(cs / 2 ^ last); last = cs / 2; cpy(w, c, 16); fft0(*w); }
    int any = lane && hit(J, 4, cs);
    FOR(e, 16) {
      int p = 16 * cs + e, v = 0, j; cvt(w[e], y);
      if (any && (j = hit(J, 0, p))) cpw(U.t.col[j - 1], y, 2 * ROWS), cpw(U.t.rest[j - 1], y + 2 * ROWS, 16);
      leaf(st[sp++], y, p);
      for (; p & 1; p >>= 1, v++) {
        sp--;
        if (lane && (any || v > 3)) { int a = !hit(J, v, p - 1), b = !hit(J, v, p);
          if (a && (!b || v == HT)) cpw(U.t.nd[o[v]++], st[sp - 1], 8);
          if (b && (!a || v == HT)) cpw(U.t.nd[o[v]++], st[sp], 8); }
        if (v == HT) { hash(q_->root, q_->root, st, 0, AD(T_ROOT, 0, p >> 1)); sp = 0; break; }
        hash(st[sp - 1], sid, st[sp - 1], p >> 1, AD(T_NODE, v + 1, 0));
      }
    }
  }
  if (!lane) { shift(last); FOR(i, D1) cvt(c[i], y), cpy(c[i], y, 1); }   // back to coefficients
}

// ---- rounds 0 to 10: the degree test and the check of the gates
static int pad_cell(int q) { return 1 + q + (q > 14) * 17; }
static NI L pad(int q) { int s = pad_cell(q); L r = {CELL(s), CELL(s + 16)}; return r; }
static L mask(int i) { L r = {c[i][ROWS], c[i][ROWS + 1]}; return r; }
static void three(L *a, L *b, L *g, const L *T, int p) {   // the three factors of four gates, under the weights in T
  u32 x = input[p], y = unmix4(wire[p]);
  FOR(q, 4) { gath(a, T + 32 * q, x, 8); gath(b, T + 32 * q + 8, y, 8); gath(g, T + 32 * q + 16, (x & 255) | y << 8, 16); x >>= 8; y >>= 8; }
}
static NI void three_pair(L *o, const L *T, int j) { zap(o, 96); FOR(z, 2) three(o + z, o + 2 + z, o + 4 + z, T, 2 * j + z); }
static NI void gates(L *A4, L *E4, L *chi) {
  enum { STRIDE = STREAM ? GATES / 8 + 1 : GATES / 4 };
  L *A = U.l, *B = A + STRIDE, *C = B + STRIDE, *E = STREAM ? TABLE : C + STRIDE, *T = C + STRIDE + 512 * !STREAM, *tu = T + 128, *six = tu + 11, e2[2], m[3], *pw = W + 9;
  u64 *G = (u64 *)A, *R = G + 32;
  round_(q_->stmt, STMT, G1, G, 2 * (NC + ETA - 1));
  FOR(e, ETA) FOR(i, D1) { u64 *r = R + e * D1 + i; *r = c[i][NC + e]; FOR(k, NC) kma(r, G + e + k, c[i] + k); }
  MK(4); round_(R, 2 * ETA * D1, 4, tu, 36);
  E[0] = ONE;
  FOR(v, 9 - STREAM) for (int j = (1 << v) - 1; j >= 0; j--) { L p = E[j]; mul(E + 2 * j + 1, &p, tu + 8 - v); E[2 * j] = sum(E + 2 * j + 1, &p); }
  clr(T, 768);
  FOR(p, PACKS) {
    if (STREAM && ~p & 1) mul(e2 + 1, E + p / 2, tu), *e2 = sum(e2 + 1, E + p / 2);
    u32 x = input[p], y = unmix4(wire[p]), v[3] = {x, frob4(y, 7), frob4(y, 1)}, k[3], o[2];
    FOR(q, 3) { u32 a = v[q], b = a ^ a >> 8, w = mul4(b >> 16 & 255, OMG), u = (a >> 8 ^ a >> 24) & 255;
      k[q] = ((b ^ b >> 16) & 255) | (u ^ w) << 8 | ((u ^ w ^ b >> 16) & 255) << 16; }
    FOR(q, 2) o[q] = mul4(k[q + 1], (k[0] & 255) * 0x10101) ^ mul4(k[q + 1] << 8, (k[0] >> 8 & 255) * 0x10100) ^ mul4(k[q + 1] << 16, k[0] & 0xff0000);
    FOR(q, 3) macc(T + 16 * q, STREAM ? e2 + p % 2 : E + p, (o[0] >> (16 - 8 * q) & 255) | (o[1] >> (16 - 8 * q) & 255) << 8, 16);
  }
  FOR(q, 3) { m[q] = from_bits(T + 16 * q, 16); L x = pad(9 + q); add(m + q, &x); }
  { L r, r2, r3, o; round_(m, 12, 3, &r, 4);
    mul(&r2, &r, &r); mul(&r3, &r2, &r); mul(pw, &r2, &r2); add(pw, &r); mul(pw + 1, pw, &r); mul(pw + 2, pw, &r2); add(&r2, &r);
    f[0] = sum(&r3, &ONE); f[1] = sum(&r3, &r2); scale(&o, &r2, PT + 2); add(&o, &r); f[2] = sum(&r3, &o); f[3] = sum(f + 2, &r2); }
  FOR(i, 8) { u64 x = embed(FR[7][i] | FR[1][i] << 8), y = embed(FR[7][i]);
    FOR(q, 4) { L *t = T + 32 * q + i; scale(t, f + q, &TO[i].a); scale(t + 8, f + q, &x); scale(t + 16, f + q, &y); scale(t + 24, f + q, &TO[8 + i].a); } }
  if (!STREAM) { zap(A, 48 * STRIDE); FOR(p, PACKS) three(A + p, B + p, C + p, T, p); }
  FOR(i, 7) {
    int q = (PACKS + (2 << i) - 1) >> (i + 1), fresh = STREAM && !i; L s = ZERO, *cc = f + 4 + i;
    m[0] = pad(12 + 2 * i); m[1] = pad(13 + 2 * i);
    if (!fresh) FOR(j, 192 >> i) E[j] = sum(E + 2 * j, E + 2 * j + 1);
    FOR(j, q) {
      L *a = A + 2 * j, *b = B + 2 * j, *g = C + 2 * j, x, y;
      if (fresh) three_pair(a = six, T, j), b = a + 2, g = a + 4;
      y = sum(g, g + 1); mul_add(&y, a, b); mul_add(&y, a + 1, b + 1); mul_add(m, E + j, &y);
      add(a + 1, a); add(b + 1, b); add(g + 1, g); mul(&x, a + 1, b + 1); mul_add(&s, E + j, &x);
    }
    add(m, &s); add(m + 1, &s); round_(m, 8, 1, cc, 4);
    pw[3 + 2 * i] = sum(tu + i, cc); mul(&s, cc, cc); pw[4 + 2 * i] = sum(tu + i, &s);
    FOR(j, q) {
      if (fresh) three_pair(six, T, j);
      FOR(z, 3) { L *a = fresh ? six + 2 * z : A + STRIDE * z + 2 * j; if (fresh) add(a + 1, a); mul(&s, cc, a + 1); A[STRIDE * z + j] = sum(&s, a); }
    }
    FOR(z, 3) A[STRIDE * z + q] = ZERO;
  }
  m[0] = ZERO;
  FOR(q, 6) { L x = pad(3 + q); FOR(j, 1 << q) mul(&x, &x, &x); add(m, &x); }
  FOR(q, 3) { L x = pad(q); mul_add(m, &x, B + q); A4[q] = A[q]; E4[q] = E[q]; }
  FOR(j, 16) { L x = mask(LO + j); add(m, &x); scale_add(m, (L *)(c[LO + j] + 4), PT + j); }
  round_(m, 4, 0, chi, 4); FOR(j, 17) mul(pw + j, pw + j, chi);
}

// ---- rounds 11 to 21: the descent, the sumcheck over columns and the last polynomial
#if STREAM
// Memory: two tables, the sweep, 64 low and 8 high factors of a gate's weight, and the challenges.
#define ON_INPUT U.l
#define LAST (U.l + 256)
#define SWEEP ((struct sweep *)(U.l + 512))
#define LA (U.l + 826)
#define TAU (U.l + 898)
#define SUMS ((L *)wire)
static int slab, second;
static void weights(L *la) {
  FOR(i, 4) la[i] = f[i];
  la[64] = ONE;
  FOR(i, 7) { int n = i < 4 ? 4 << i : 1 << i - 4; L *a = la + (i < 4 ? 0 : 64); FOR(j, n) { mul(a + j + n, a + j, f + 4 + i); add(a + j, a + j + n); } }
}
#else
#define LA (U.l + VARS)
#define SWEEP ((struct sweep *)LA)
#define TAU (LA + 512)
static void weights(L *la) { FOR(i, 4) la[i] = f[i]; FOR(i, 7) FOR(j, 4 << i) { mul(la + j + (4 << i), la + j, f + 4 + i); add(la + j, la + j + (4 << i)); } }
#endif
#define NU (TAU + 8)
#define COIN (TAU + 32)
// Adds the weight w times byte u of (wires, public bytes, 1) into 64 sums, one for each bit of a word
static void bucket(L *sums, int u, const L *w) {
  u64 y = 0; kma(&y, DU + u % 8, u < WIRES ? &CELL(96 + u / 8) : u < WIRES + 80 ? PUB + (u - WIRES) / 8 : &ONE.a);
  macc(sums, w, y, 32); macc(sums + 32, w, y >> 32, 32);
}
static void output_table(L *T, int s) { zap(T, 4096); FOR(j, 8) table_add(T, NU + 8 * s + j, 7 - j); table_close(T); }
static void input_table(L *T, const L *ce, const L *n7) { zap(T, 4096); table_add(T, ce, 7); table_add(T, n7, 0); table_close(T); }
#if STREAM
static NI void weigh(int u, const L *w) { if (second) { L x; pm2(&x, LAST, w); scale_add(SUMS + u / 8, &x, DU + u % 8); } else bucket(SUMS, u, w); }
static NI void gate(int u, const L *o, L *x, L *k) {
  if (slab != u >> 9) { slab = u >> 9; output_table(TABLE, slab); input_table(ON_INPUT, COIN + 11 + slab, COIN + 14 + slab); }
  L l, y; mul(&l, LA + (u & 63), LA + 64 + (u >> 6 & 7)); pm2(&y, TABLE, &l); add(&y, o); add(&SWEEP->outputs, o); weigh(u, &y); pm2(x, ON_INPUT, &l); add(k, x);
}
static void pass(int which) { second = which; slab = -1; zap(SUMS, 16 * SYMS); sweep(SWEEP, COIN + 4, MU); }
#else
static void weigh(int u, const L *w) { add(U.l + u, w); }
static NI void gate(int u, const L *o, L *x, L *k) { *x = U.l[u]; U.l[u] = *o; add(&SWEEP->outputs, o); add(k, x); }
#endif
static NI void descend(L *m, int q, L *cc) {
  int b = 1 << q % 3; L *tau = TAU; m[3] = pad(3 + q);
  for (int j = b; j < 8; j += 2 * b) root(tau + j, 1 << q), add(m + 3, tau + j);
  round_(q ? m + 3 : m, q ? 4 : 16, 0, cc, q == 2 ? 16 + 4 * CLAIMS : 4); W[3 + q] = *cc;
  for (int j = 3 * b; j < 8; j += 2 * b) mul_add(tau + j - b, cc, tau + j);
}
static NI void middle(void) {
  L m[4], chi, x, *S = U.l, *la = LA, *tau = TAU, (*nu)[8] = (void *)NU, *cc = COIN, *T = TABLE;
#if STREAM
  L *ce = COIN + 11, *n7 = ce + 3;
#else
  L ce[3], n7[3];
#endif
  op = rd = 0; cpw(h, q_[-lane].root, 8); emit(h, 32); gates(m, ce, &chi); MK(5); weights(la); clr(tau, 128);
  FOR(s, 3) {
    mul(ce + s, ce + s, &chi); mul(m + s, m + s, ce + s); x = pad(s); add(m + s, &x); n7[s] = ce[s];
    FOR(j, 8) scale(nu[s] + j, FIXC ? &chi : m + s, DB + j), scale_add(nu[s] + j, ce + s, DA + j);
    clr(T, 256);
#define BYTES(u) (((u8 *)wire)[u] | ((u8 *)input)[u] << 8)
    if (STREAM) for (int z = 0; z < 8 && 512 * s + 64 * z < GATES; z++) { zap(S, 256); FOR(i, 64) macc(S, la + i, BYTES(512 * s + 64 * z + i), 16); FOR(i, 16) mul_add(T + i, S + i, la + 64 + z); }
    else for (int u = 512 * s; u < 512 * s + 512 && u < USED; u++) macc(T, la + (u & 511), BYTES(u), 16);
    for (int j = 1; j < 9; j++) { clr(S, 128); FOR(i, 8) macc(S, T + i + (j & 8), FR[j - j / 8][i], 8); x = from_bits(S, 8); mul_add(tau + j - j / 8, j < 8 ? nu[s] + j : ce + s, &x); }
  }
  FOR(q, 3) { int b = 1 << q; descend(m, q, cc);
    FOR(s, 3) { FOR(j, 8) if (j & b) root(nu[s] + j, b), mul(nu[s] + j, nu[s] + j, cc); root(n7 + s, b); mul(n7 + s, n7 + s, cc); } }
  FOR(i, 11) root(f + i, 7);
  weights(la); FOR(s, 3) { W[s] = cc[1 + s]; mul(ce + s, ce + s, W + s); }
#if STREAM
  MK(6); pass(0); T = SUMS;
#else
  FOR(s, 3) { input_table(T, ce + s, n7 + s); for (int u = 512 * s; u < 512 * s + 512 && u < USED; u++) pm2(S + u, T, la + (u & 511)); }
  clr(S + USED, 16 * (VARS - USED)); sweep(SWEEP, cc + 4, MU); weights(la);
  FOR(s, 3) { output_table(T, s); for (int u = 512 * s; u < 512 * s + 512 && u < GATES; u++) pm2(&x, T, la + (u & 511)), add(S + u, &x); }
  MK(6); zap(T, 1024); FOR(u, VARS) bucket(T, u, S + u);
#endif
  for (int j = 1; j < 8; j++) { x = T[63]; for (int i = 62; i >= 0; i--) { L y = T[i]; scale_add(&y, &x, X8 + j); x = y; } tau[j] = x; }
  L *n = *nu;
#if STREAM
  n = SWEEP->key; cc = n + 8; T = LAST;
#endif
  *n = ONE;
  FOR(q, 3) { descend(m, 3 + q, cc); FOR(j, 1 << q) { x = n[j]; if (j) root(&x, 8 << q); mul(n + j + (1 << q), &x, cc); } }
  zap(T, 4096); table_add(T, n, 0);
  for (int j = 1; j < 8; j++) FOR(z, 2) { x = n[j]; if (z) mul(&x, &x, Z8 + j); FOR(i, 64) { add(T + 128 * z + SLOT(i), &x); scale(&x, &x, X8 + 8 - j); } }
  table_close(T);
#if STREAM
  pass(1); la = SUMS;
#else
  FOR(s, SYMS) { L y = ZERO; FOR(j, s < SYMS - 1 ? 8 : 1) pm2(&x, T, S + 8 * s + j), scale_add(&y, &x, DU + j); la[s] = y; }
#endif
  MK(7);
  L *a = S, *t = S + CELLS; zap(a, 32 * CELLS);
  FOR(i, WIRES / 8) a[96 + i] = la[i];
  FOR(i, 11) a[CELLS - 16 + i] = la[WIRES / 8 + i], t[CELLS - 16 + i].a = i < 10 ? PUB[i] : 1;
  FOR(q, 26) a[pad_cell(q)] = W[q], mul(a + pad_cell(q) + 16, W + q, &ZGEN);
  FOR(j, 16) a[64 + j].a = a[80 + j].b = PT[j], a[CELLS - 32 + j].a = 1, t[CELLS - 32 + j] = mask(LO + j);
  FOR(s, CELLS - 32) t[s].a = CELL(s);
  FOR(s, 4) {
    m[0] = m[1] = ZERO;
    FOR(j, CELLS / 2 >> s) { mul_add(m, a + 2 * j, t + 2 * j); add(a + 2 * j + 1, a + 2 * j); add(t + 2 * j + 1, t + 2 * j); mul_add(m + 1, a + 2 * j + 1, t + 2 * j + 1); }
    round_(m, 8, 1, &chi, 4);
    FOR(z, s < 3 ? 2 : 1) FOR(j, CELLS / 2 >> s) { L *p = a + CELLS * z; mul(&x, &chi, p + 2 * j + 1); p[j] = sum(&x, p + 2 * j); }
  }
  fill(LO);
  FOR(i, D1 - 1) { t[i] = mask(i); FOR(r, ROWS) scale_add(t + i, a + r, c[i] + r); }
  emit(t, 16 * (D1 - 1)); absorb(t, 4 * (D1 - 1), q_->pre); if (FIXC) clr(q_->pre, 96);
}

// ---- the positions. With the self-tests, the second search has a text of its own.
#define SEARCH(positions, find, hit, siblings) \
  static NI int positions(Record *q) { u32 o[16]; u8 z[HT + 1]; q->pre[8 + 4 * (D1 - 1) % 16] = q->n; \
    hash(o, q->pre, q->pre + 8, 0, AD(T_COIN, 21, 0) | WIDE); if (o[6] << (32 - GR)) return 0; \
    cpw(o + 4, o + 8, 8); FOR(i, LO) q->J[i] = -1; \
    FOR(i, LO) { u32 x = ((u64 *)o)[i / (64 / HB)] >> HB * (i % (64 / HB)) & ((1 << HB) - 1); if (x >= N || hit(q->J, 0, x)) return 0; q->J[i] = x; } \
    u32 t = siblings(q->J, z); acc = acc * 31 + t; return t <= CAP; } \
  static NI void find(Record *q) { for (q->n = 0; !positions(q);) if (++q->n > CUT) { refuse(); break; } }
SEARCH(positions, find, hit, siblings)
#if TESTS
SIBLINGS(hit2, siblings2)
SEARCH(positions2, find2, hit2, siblings2)
#else
#define find2 find
#endif

// ---- wipes, self-tests and the check before sending
static NI void march(void *p, int n) {   // clears and tests
  for (u32 w = -1;; w = 0) { FOR(i, n / 4) ((vu *)p)[i] = w; FOR(i, n / 4) if (((vu *)p)[i] != w) refuse(); if (!w) break; }
}
static NI void wipe(int all) {
  void (*g)(void *, int) = all > 1 ? march : zap; g(&C_, sizeof C_); g(&S_, sizeof S_);
  if (all) g(&U, sizeof U); else g(U.t.w, (u8 *)(&U + 1) - (u8 *)U.t.w);
  vu z;
#ifndef NOSW   // stack measurement only
  for (u32 w = -TESTS;; w = 0) { for (vu *p = _slo; p < &z - 1;) *p++ = w; if (TESTS) for (vu *p = _slo; p < &z - 1;) if (*p++ != w) refuse(); if (!w) break; }
#endif
}
// The name of the build: a chain of keyed calls over the image up to e, compared with the stored digest or with the first run
static NI void image(u32 *w, const u32 *e) {
  MK(20);
#if TESTS
  static const u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
  cpw(w, IV, 8);
  for (const u32 *p = IMG0; p < e; p += 16) { hc(w, w, p, 0, 0); if (p + 16 == IMGS && e == IMG1) cpw(mid, w, 8); }
  if (e == IMG1) same(w, DIGP, 4); else same(w, mid, 8);
#else
  cpw(w, wallet_image(), 8);
#endif
  MK(21);
}
// Replays the hash chain, the nonces and the paths from the staged bytes, against lane A's record
static NI void check(void) {
  static const u8 WORDS[21] = {STMT, 0, 12, 8, 8, 8, 8, 8, 8, 8, 4, 16, 4, 4, 4, 4, 4, 8, 8, 8, 8};
  u32 *m = *U.t.w, (*a)[8] = (void *)c, (*t)[8] = a + 32, *n = *U.t.nd, b[24]; u16 J[LO]; Record *r = (Record *)U.t.T; const u8 *p = stage + 32;
  q_ = Q; FOR(i, 2) same(Q->key, KEYP(i), 8), same(Q->stmt + STMT - 8, MSGP(i), 8);
  cpb(h, stage, 32); same(h, Q->root, 8); same(h, Q[1].root, 8);
  for (rd = 0; rd < 21; rd++) {
    int k = rd == 1 ? 2 * ETA * D1 : WORDS[rd], nb = rd ? rd < 3 ? 2 : k == 8 : G1 ? 3 : 0;
    if (rd) cpb(m, p, 4 * k), p += 4 * k; else cpw(m, Q->stmt, k);
    absorb(m, k, b); u32 *y = b + 8 + k % 16; cpb(y, p, nb); p += nb; u32 e = *y;
    for (*y = TESTS ? 0 : e; *y <= e; ++*y) {   // the nonce is good and, with the self-tests, least
      hash(h, b, b + 8, 0, AD(T_COIN, rd, 0));
      if (!FIXC && !(h[6] & (nb > 2 ? (1 << G1) - 1 : rd == 1 ? 15 : nb > 1 ? 7 : nb)) != (*y == e)) refuse(), e = 0;
    }
  }
  cpb(m, p, 16 * (D1 - 1)); absorb(m, 4 * (D1 - 1), r->pre); cpb(&r->n, stage + ML - 3, 3); if (FIXC) clr(r->pre, 96);
  if (!positions(r)) refuse();
  same(r->pre, Q->pre, 25 + (LO + 1) / 2);
  FOR(i, LO) { int k = 0, x = r->J[i]; FOR(j, LO) k += r->J[j] < x; J[k] = x; cpw(U.t.y, U.t.col[i], 2 * ROWS); cpw(U.t.y + 2 * ROWS, U.t.rest[i], 16); leaf(a[k], U.t.y, x); }
  int k = LO, o = 0;
  FOR(v, HT) {
    o = 0;
    FOR(i, k) { int x = J[i]; cpw(b + 8 * (x & 1), a[i], 8);
      if (i + 1 < k && J[i + 1] == (x ^ 1)) cpw(b + 8, a[++i], 8); else cpw(b + 8 * (~x & 1), n, 8), n += 8;
      hash(a[o], sid, b, x >> 1, AD(T_NODE, v + 1, 0)); J[o++] = x >> 1; }
    k = o;
  }
  o = 0; FOR(i, N >> HT) if (o < k && J[o] == i) cpw(t[i], a[o++], 8); else cpw(t[i], n, 8), n += 8;
  cpw(b, sid, 8); chain(AD(T_ROOT, 0, 0), b, *t, 8 * (N >> HT)); same(b, Q->root, 8);
  for (; n < *U.t.rest; n += 8) same(n, ZW, 8);
}
static NI void send(void) {
  for (u32 i = 0; i < LEN; i += CK) {
    if (bad[0] | LIVE()) break;
    FOR(j, CK) { u32 k = i + j; ((volatile u8 *)PORT)[j] = k < ML ? stage[k] : k < LEN ? ((u8 *)&U)[k - ML] : 0; }
    if (bad[1]) break;
    STROBE(bad[0] | bad[1]); out += CK;
  }
  clr((void *)PORT, CK);
}
static NI void side(int i) { lane = i & 1; q_ = Q + i; wipe(1); commit(INPUTS[i]); }

void sign(const u32 *_, u8 *__) {
  MK(1); out = bad[0] = bad[1] = kat = 0; columns = N; march(Q, sizeof Q); march(stage, sizeof stage);
  image(Q->bid, IMG1); cpw(Q[1].bid, Q->bid, 8);
  side(0); MK(2); tree(); MK(3); middle(); MK(11);
  side(1); MK(13); middle();
  same(Q->stmt, q_->stmt, STMT + 24); same(Q->pre, q_->pre, 24);
#if KAT
  MK(12); kat = 1; columns = KAT; side(2); tree(); middle();
  acc = 0; for (q_->n = 64; --q_->n;) if (positions(q_)) acc = acc * 37 + q_->n;   // the test of positions on many candidates
  find(q_); *q_->pre ^= acc; hash(h, q_->pre, q_->pre + 8, 0, 0); hash(h, h, q_->pre + 9 + LO / 2, 0, 0);
  same(h, KATP, 4); kat = 0; columns = N;
#endif
  wipe(2); if (TESTS) image(mid + 8, IMG1), same(mid + 8, Q->bid, 8);
  MK(8);
  if (!bad[0] && !bad[1]) {
    find(Q); if (TESTS) image(mid + 8, IMGS);
    MK(8); find2(Q + 1); same(&Q->n, &Q[1].n, 1 + (LO + 1) / 2); MK(9);
    if (!bad[0] && !bad[1]) { side(1); cpb(stage + ML - 3, &q_->n, 3); tree(); }
  }
  MK(10); wipe(0); SEEDWIPE(); wipe(0);
  if (!bad[0]) { check(); MK(14); send(); }
  wipe(1); clr(stage, sizeof stage); clr(Q, sizeof Q); MK(15);
}
