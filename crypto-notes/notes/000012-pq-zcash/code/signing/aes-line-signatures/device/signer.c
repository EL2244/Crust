// The line signature on a Cortex-M4 (Sections B and I). -DSET=0 (4-ary trees, 192-bit labels) or 1 (ternary, 256-bit).
// -DPASSES=5: the five phases of Section I. For the fault experiments, 2: two plain passes, compared at the end; 1: one pass that verifies its paths.
#include "signer.h"
#include "tables.h"
#define NI static __attribute__((noinline))
enum { AR = 4 - SET, LW = 3 + SET, HT = 4 + SET, CL = 2 + SET, NC = SET ? 9 : 16, NB = 6 + SET, TL = 55 + LW * (AR - 1) * HT, FULL = 1u << 31 };
typedef struct { u64 a, b; } E;
void hc(u64 *, const u64 *, u32, u32), kma(u64 *, const u64 *, const u64 *), g64(u64 *, const u64 *, u32), addleaf3(u64 *, const u64 *), addleaf4(u64 *, const u64 *);
u32 search(const u64 *, u32);
#define addleaf (SET ? addleaf4 : addleaf3)
#define HI(tau, e, i) (13 << 22 | (tau) << 18 | (e) << 14 | (i) << 6 | SET << 4)
typedef struct { u64 f, ch1[4], R[4], n2, A[10], pre[12], ch3[4]; } record;   // pre[11] is n3, and ch3 holds x
// work: staged paths. Until then it holds the merge of the intercepts and, at its end, the cached labels; tree e is staged over what it no longer needs.
u32 signer_work[30 * TL] __attribute__((aligned(8))); const u32 signer_work_len = sizeof signer_work, signer_key_len = 32;
#define stage ((u64 *)signer_work)
#define merged ((E *)signer_work)
#define cache (stage + 15 * (TL - NC * LW))
static record S1, S2; static u64 roots[15 * LW], m[4], rho[4];
static struct { u64 D[8][55], leaf[12 * NB], lvl[HT + 1][12], sib[TL - 55], str[59], rk[12], ak[4], ch[12]; u32 s[40], t[40], n, i, hi, lo; } w;   // wiped between phases

/* chains and fields */
NI void start(u32 tau, u64 f, const u64 *st) { copy(w.ch, st, 32); w.n = w.i = 0; w.lo = f; w.hi = HI(tau, 15, 0) | f >> 32 | FULL; }
NI void put(const u64 *p, u32 n) { while (n--) { w.ch[4 + w.n] = *p++; if (++w.n == 8) hc(w.ch, w.ch, w.lo, w.hi | w.i++ << 6), w.n = 0; } }
NI void end(u64 *o) { for (u64 z = 0; w.n;) put(&z, 1); copy(o, w.ch, 32); }
static u64 x61(u64 t) { u64 h = t >> 3; h ^= h >> 60; return t << 61 ^ h ^ h << 1 ^ h << 3 ^ h << 4; }
static u64 x1(u64 t) { return t << 1 ^ (27 & -(t >> 63)); }
NI void mul(E *o, const E *x, const E *y) { u64 u = 0, t = 0, c = 0, p = x->a ^ x->b, q = y->a ^ y->b; kma(&u, &x->a, &y->a); kma(&t, &x->b, &y->b); kma(&c, &p, &q); o->a = u ^ x61(t); o->b = c ^ u; }
NI void scale(E *o, u64 k, const E *x) { kma(&o->a, &k, &x->a); kma(&o->b, &k, &x->b); }   // o += k*x
static void add(E *o, const E *x) { o->a ^= x->a; o->b ^= x->b; }
static void addz(E *o, const E *x) { o->a ^= x61(x->b); o->b ^= x->a ^ x->b; }               // o += z*x
NI void square(E *x, int n) { while (n--) mul(x, x, x); }
NI void pack(u64 *o, const u32 *bytes) { copy(o, bytes, 16); g64(o, PACK, 16); g64(o + 1, PACK, 16); }
static u64 embed(u32 y) { u64 r = 0; for (int i = 0; i < 8; i++) r ^= PACK[i] & -(u64)(y >> i & 1); return r; }

/* AES on four bytes a word, without tables */
static u32 xt(u32 a) { return (a & 0x7f7f7f7f) << 1 ^ (a >> 7 & 0x01010101) * 27; }
NI u32 bm(u32 a, u32 b) { u32 r = 0; for (int i = 0; i < 8; i++, a = xt(a)) r ^= a & (b >> i & 0x01010101) * 255; return r; }
NI u32 inv(u32 a) { u32 r = a = bm(a, a); for (int i = 2; i < 8; i++) a = bm(a, a), r = bm(r, a); return r; }
static u32 aff(u32 y) { u32 r = y ^ 0x63636363; for (int i = 0; i < 4; i++) r ^= y = (y & 0x7f7f7f7f) << 1 | (y >> 7 & 0x01010101); return r; }
#define ROR(x, n) ((x) >> (n) | (x) << (32 - (n)))
static u32 mc(u32 a) { u32 b = ROR(a, 8); return xt(a ^ b) ^ b ^ ROR(a, 16) ^ ROR(a, 24); }
static u32 imc(u32 a) { u32 u = xt(xt(a ^ ROR(a, 16))); return mc(a ^ u); }
NI void kappa(const u32 *k) { u32 y[4]; u64 o[2];
  for (int j = 0; j < 4; j++) { u32 a = k[j] ^ 0x63636363, b = bm(a, a), c = bm(b, b), d = bm(c, c); y[j] = bm(a, 0x35353535) ^ bm(b, 0x8e8e8e8e) ^ bm(c, 0x0e0e0e0e) ^ d ^ bm(d, d); }
  pack(o, y); put(o, 2); }
static const u64 GID_IN[12] = {1, 2, 3, 4, 1, SET, 15, 6 | 12 << 8 | 5 << 16 | 7 << 24};   // network, format, set, trees, grinding widths, key type
NI void gen(const u32 *seed) { u64 in[12] = {0}, o[4]; u32 *pid = (u32 *)o, *xi = pid + 4, rk[44], s[4];
  copy(in, seed, 32); hc(in + 4, GID_IN, 0, HI(10, 15, 0) | FULL);
  for (u32 n = 0, zero = 1; zero; n++) { hc(o, in, n, HI(6, 15, 0) | FULL); copy(rk, pid, 16); zero = 0;
    for (u32 i = 4, rc = 1; i < 44; i++) { u32 t = rk[i - 1]; if (!(i & 3)) t = aff(inv(ROR(t, 8))) ^ rc, rc = xt(rc); rk[i] = rk[i - 4] ^ t; }
    for (int j = 0; j < 4; j++) s[j] = xi[j] ^ rk[j];
    for (int r = 0; r < 10; r++) { u32 u[4];
      for (int j = 0; j < 4; j++) { u32 a = w.s[4 * r + j] = s[j]; zero |= (a - 0x01010101) & ~a & 0x80808080; u[j] = aff(w.t[4 * r + j] = inv(a)); }
      for (int j = 0; j < 4; j++) { u32 a = (u[j] & 255) | (u[j + 1 & 3] & 255 << 8) | (u[j + 2 & 3] & 255 << 16) | (u[j + 3 & 3] & 255u << 24); s[j] = (r < 9 ? mc(a) : a) ^ rk[4 * r + 4 + j]; } } }
  start(0, 0, in + 4);
  for (int r = 0; r < 10; r++) { u32 k[4]; for (int j = 0; j < 4; j++) k[j] = r < 9 ? imc(rk[4 * r + 4 + j]) : rk[j] ^ rk[40 + j] ^ s[j] ^ xi[j]; kappa(k); }
  end(w.ak); wipe(in, sizeof in); wipe(o, sizeof o); wipe(s, sizeof s); wipe(rk, sizeof rk); }

/* contents: word i of a content is at index 3 + i, after the salt */
static u32 off(u32 g) { return 3 + (g ? 2 + 10 * g : 0); }
static u32 pt(u32 r) { return off(r / 2) + 4 * (r & 1); }
static u32 ps(u32 r) { return pt((r + 9) % 10) + 2; }
static u32 pu(u32 i) { return off(i + 1) + 8; }
NI void string(u32 i) { for (u32 j = 0; j < 14; j++) hc(w.str + 3 + 4 * j, w.rk, 16 * i + j, HI(8, 15, 0) | FULL); copy(w.str, w.str + 55, 24); }
NI void G(u64 *o, const u64 *g, const u64 *v) { for (int h = 0; h < 2; h++) { E s = {0, 0};
    for (int k = 23; k >= 0; k--) { add(&s, (const E *)(v + 3 + 2 * k + 4 * (k > 3))); mul(&s, &s, (const E *)g + h); }
    add(&s, (const E *)(v + 11) + h); ((E *)o)[h] = s; } }
// From the seed to the slope: key, randomness key, the address salt, and D[k] = (2^(k+1) - 1) * slope
NI u64 slope(const struct sign_in *in) { u64 *th = w.D[0], TH = PACK[1];
  gen(in->seed); copy(w.ch, in->seed, 32); copy(w.ch + 4, w.ak, 32); copy(w.ch + 8, in->image, 32); hc(w.rk, w.ch, 0, HI(7, 15, 0) | FULL); wipe(w.ch, 32); copy(w.rk + 4, m, 32); copy(w.rk + 8, rho, 32);
  string(0); copy(th, w.str, 440); for (int r = 0; r < 10; r++) pack(th + ps(r), w.s + 4 * r), pack(th + pt(r), w.t + 4 * r);
  for (int i = 0; i < 55; i++) { u64 t = th[i]; for (int k = 1; k < 8; k++) { u64 n = 0; kma(&n, &t, &TH); w.D[k][i] = w.D[k - 1][i] ^ (t = n); } }
  return w.str[58] & (1ull << 36) - 1; }

/* trees */
static const u8 POW[6] = {1, AR, AR * AR, AR * AR * AR, SET ? 81 : 0, SET ? 243 : 0};
static u32 digit(u32 x, u32 l) { return SET ? x / POW[l] % 3 : x >> 2 * l & 3; }
NI u32 node_hi(u32 e, u32 x, u32 l) { if (!SET) return HI(15, e, (256 + x) >> 2 * l);
  u32 i = 0; for (u32 k = l; k < HT; k++) i |= digit(x, k) << 2 * (k - 1); return HI(6 + l, e, i) | FULL; }
static u64 *slot(u32 x, u32 l) { return w.lvl[l] + (l < HT ? LW * digit(x, l) : 0); }
NI void hash_leaf(u32 e, u32 x, u64 f) { u32 hi = HI(0, e, x) | f >> 32 | SET << 31;
  for (u32 j = 0; j < NB - 1; j++) hc(w.leaf + 12 * j + 12, w.leaf + 12 * j, f, hi | j << 18);
  hc(slot(x, 0), w.leaf + 12 * (NB - 1), f, hi | (NB - 1) << 18); }
NI void siblings(u32 x, u32 l) { u64 *o = w.sib + LW * (AR - 1) * l; for (u32 i = 0; i < AR; i++) if (i != digit(x, l)) copy(o, w.lvl[l] + LW * i, 8 * LW), o += LW; }
// Closes the nodes that the label at level l above x completes, up to level top; notes the siblings of the path of leaf mine
NI void climb(u32 e, u32 x, u32 l, u32 top, u64 f, u32 mine, u64 *keep) {
  for (; l < top && digit(x, l) == AR - 1; l++) { if (mine < 256 && (SET ? x / POW[l + 1] == mine / POW[l + 1] : x >> 2 * l + 2 == mine >> 2 * l + 2)) siblings(mine, l);
    hc(slot(x, l + 1), w.lvl[l], f, node_hi(e, x, l + 1) | f >> 32); if (keep && l + 1 == CL) copy(keep + LW * (x / POW[CL]), slot(x, CL), 8 * LW); } }
NI void load_leaf(const u64 *v) { wipe(w.leaf, sizeof w.leaf); addleaf(w.leaf, v); }
NI void store_leaf(u64 *o) { const u64 *p = w.leaf; for (int i = 0, k = 12; i < 55; i++) { o[i < 3 ? 52 + i : i - 3] = *p++; if (!--k) p += LW, k = 12 - LW; } }
// Leaves x0 .. x0 + n - 1 of tree e and the nodes above them, up to level top
NI void grow(u32 e, u32 x0, u32 n, u32 top, u64 f, u32 mine, u64 *keep, u64 *out) { string(e + 1); load_leaf(w.str);
  for (u32 k = 0; k < 8; k++) if ((x0 ^ x0 >> 1) >> k & 1) addleaf(w.leaf, w.D[k]);
  for (u32 x = x0;; x++) { if (x == mine) store_leaf(out); hash_leaf(e, x, f); climb(e, x, 0, top, f, mine, keep); if (x + 1 == x0 + n) break; addleaf(w.leaf, w.D[31 - __builtin_clz(x ^ (x + 1))]); } }
// Builds all trees. The first pass keeps the roots, a later one compares them and caches the labels of level CL.
NI u32 commit(const struct sign_in *in, record *S, u32 later) { u32 bad = 0; S->f = slope(in); MARK(10);
  for (u32 e = 0; e < 15; e++) { grow(e, 0, SET ? 243 : 256, HT, S->f, 256, later || PASSES == 1 ? cache + e * NC * LW : 0, 0);
    if (later) bad |= differ(roots + LW * e, w.lvl[HT], 8 * LW); else copy(roots + LW * e, w.lvl[HT], 8 * LW); }
  MARK(11); start(1, S->f, w.ak); put(m, 4); put(roots, 15 * LW); end(S->ch1); G(S->R, S->ch1, w.D[0]); return bad; }

/* rounds 2 and 3 */
NI void linear(E *lo, E *hi, const u64 (*c)[5], u32 i, const E *y, u32 step) { for (u32 j = 0; j < 16; j++) scale(j < 8 ? lo : hi, c[j & 7][i], y + step * j % 16); }
NI void prepare(record *S) { u64 ch2[12], g[4]; E *A = (E *)S->A, u[4] = {0}, psi;
  copy(ch2, S->ch1, 32); copy(ch2 + 4, S->R, 32); wipe(ch2 + 8, 32);
  for (;; ch2[8]++) { hc(g, ch2, 0, HI(2, 15, 0) | FULL); if (!(g[3] & 63) && (g[0] | g[1])) break; }
  S->n2 = ch2[8]; copy(ch2, g, 32); start(3, 0, ch2); wipe(merged, 5120); MARK(12);
  for (u32 e = 0; e < 15; e++) { string(e + 1); G(g, S->ch1, w.str); for (int i = 0; i < 3; i++) kma(g + i, ch2 + i, g + 3); put(g, 3);
    for (u32 q = 0; q < 40; q++) { u64 y = w.str[(q < 20 ? ps(q / 2) : pt(q / 2 - 10)) + (q & 1)]; g64(&y, UNPACK, 16); for (u32 j = 0; j < 8; j++) ((u8 *)(merged + 8 * q + j))[e] = y >> 8 * j; }
    for (u32 i = 0; i < 4; i++) { E t = {0, 0}; scale(&t, 1 << (e & 7), (E *)(w.str + pu(i))); if (e < 8) add(u + i, &t); else addz(u + i, &t); } }
  MARK(13); for (u32 k = 0; k < 640; k++) g64(stage + k, PACK, 16);
  const E *rs = merged, *rt = merged + 160; psi.a = ch2[0]; psi.b = ch2[1];
  for (int i = 4; i >= 0; i--) { E lo = {0, 0}, hi = {0, 0};   // psi is now the 2^i-th root of alpha
    for (int r = 9; r >= 0; r--) { mul(&lo, &lo, &psi); mul(&hi, &hi, &psi); linear(&lo, &hi, r < 9 ? CS : CS0, i, rs + 16 * ((r + 1) % 10), 1); linear(&lo, &hi, CT, i, rt + 16 * r, 5); }
    square(&lo, i); square(&hi, i); addz(&lo, &hi); A[i] = lo; if (i) square(&psi, 1); }
  E a0 = {0, 0}, a1 = {0, 0}, p = psi;
  for (int r = 9; r >= 0; r--) { mul(&a0, &a0, &psi); mul(&a1, &a1, &psi);
    for (int h = 0; h < 2; h++) { E b0 = {0, 0}, b1 = {0, 0}, t;
      for (int j = 16 * r + 8 * h + 7; j >= 16 * r + 8 * h; j--) { b0.a = x1(b0.a), b0.b = x1(b0.b), b1.a = x1(b1.a), b1.b = x1(b1.b);
        scale(&b0, embed(((u8 *)w.s)[j]), rt + j); scale(&b0, embed(((u8 *)w.t)[j]), rs + j); mul(&t, rs + j, rt + j); add(&b1, &t); }
      if (h) addz(&a0, &b0), addz(&a1, &b1); else add(&a0, &b0), add(&a1, &b1); } }
  square(&p, 2); mul(&p, &p, &psi); square(&p, 1); mul(&a0, &a0, &p); mul(&a1, &a1, &p); add(A, &a0); add(A + 1, &a1);
  for (u32 i = 0; i < 4; i++) { E t = *(E *)(w.D[0] + pu(i)); square(&t, i); add(A + i, &t); square(u + i, i); add(A + i + 1, u + i); }
  put(S->A, 10); copy(S->pre, w.ch, 88); S->pre[11] = 0; wipe(u, sizeof u); wipe(merged, 5120); }
NI u32 good(const u64 *c) { const u8 *b = (const u8 *)c; if (b[15] | (c[2] & 15) || !(c[0] | c[1])) return 0; if (SET) for (int i = 0; i < 15; i++) if (b[i] > 242) return 0; return 1; }
NI void grind(record *S) { MARK(14); for (;; S->pre[11]++) { S->pre[11] = search(S->pre, HI(3, 15, 6)); hc(S->ch3, S->pre, 0, HI(3, 15, 6) | FULL); if (good(S->ch3)) break; } MARK(15); }
NI void open_paths(record *S) { for (u32 e = 0; e < 15; e++) { u32 x = ((u8 *)S->ch3)[e], n = POW[CL];
    for (u32 k = 0; k < NC; k++) { copy(slot(k * n, CL), cache + (e * NC + k) * LW, 8 * LW); climb(e, k * n, CL, HT, S->f, x, 0); }
    grow(e, x / n * n, n, CL, S->f, x, 0, stage + e * TL); copy(stage + e * TL + 55, w.sib, sizeof w.sib); } }
NI u32 check_paths(record *S) { u32 bad = 0;
  for (u32 e = 0; e < 15; e++) { u32 x = ((u8 *)S->ch3)[e]; const u64 *p = stage + e * TL; copy(w.str, p + 52, 24); copy(w.str + 3, p, 416); load_leaf(w.str); hash_leaf(e, x, S->f); p += 55;
    for (u32 l = 0; l < HT; l++) { for (u32 i = 0; i < AR; i++) if (i != digit(x, l)) copy(w.lvl[l] + LW * i, p, 8 * LW), p += LW; hc(slot(x, l + 1), w.lvl[l], S->f, node_hi(e, x, l + 1) | S->f >> 32); }
    bad |= differ(w.lvl[HT], roots + LW * e, 8 * LW); } return bad; }
NI void clear(void) { wipe(&w, sizeof w); volatile u32 z[200]; for (int i = 0; i < 200; i++) z[i] = 0; }   // z reaches below the deepest call

NI u32 phases(const struct sign_in *in) { record *S = &S1;
  MARK(1); copy(m, in->msg, 32); copy(rho, in->noise, 32); commit(in, &S1, 0);
#if PASSES == 5
  clear(); MARK(2); if (commit(in, &S2, 1) | differ(&S1, &S2, 72)) return 2;
  prepare(&S2); clear();
  MARK(3); u64 R[4]; u64 f = slope(in); G(R, S1.ch1, w.D[0]); if ((f != S1.f) | differ(R, S1.R, 32)) return 3;
  prepare(&S1); if (differ(&S1, &S2, sizeof S1 - 32)) return 3;
  grind(&S1); open_paths(&S1); clear(); wipe(rho, 32);
  MARK(4); grind(&S2); if (differ(&S1, &S2, sizeof S1) | check_paths(&S2)) return 4;
#else
  prepare(&S1); grind(&S1);
#if PASSES == 2
  clear(); MARK(2); u32 bad = commit(in, &S2, 1); prepare(&S2); grind(&S2); if (bad | differ(&S1, &S2, sizeof S1)) return 2;
#endif
  open_paths(&S1); clear(); MARK(4); if (check_paths(&S1)) return 4;
#endif
  MARK(5); port_send(stage, 120 * TL); port_send(S->R, 32); port_send(S->A, 64); port_send(&S->n2, 8); port_send(S->pre + 11, 8); port_send(S->ch3, 15); port_send(&S->f, 8); return 0; }
u32 signer_sign(const struct sign_in *in) { u32 r = phases(in); MARK(6); clear(); wipe(&S1, sizeof S1); wipe(&S2, sizeof S2); wipe(signer_work, sizeof signer_work); wipe(roots, sizeof roots); wipe(rho, 32); return r; }
void signer_key(const u32 *seed, u8 *key) { gen(seed); copy(key, w.ak, 32); clear(); }
u32 signer_kat(void) { static const u32 z[8]; gen(z); u32 r = (u32)w.ak[0] ^ KAT; clear(); return r; }
