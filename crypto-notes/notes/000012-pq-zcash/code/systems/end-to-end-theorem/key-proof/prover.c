// The key proof of Appendix E on a Cortex-M4, in two passes: the first notes a tag for each piece of the reply, and the second sends a piece if its tag agrees.
// -DSET=100|112|120|124|127|128. aux: alpha and the scope (32 bytes each). Keccak states are bit-interleaved: a lane is its even bits, then its odd bits.
#include "signer.h"
#include "tables.h"
#define NI static __attribute__((noinline))
#define F(i, n) for (u32 i = 0; i < (n); i++)
#ifdef HOST_BUILD
#undef MARK
#define MARK(x)
void kf8(u32 *, const u32 *, int), il(u32 *, const u32 *, int), is(u32 *, const u32 *, int), ul(u32 *, const u32 *, int);
static u32 rev(u32 x) { u32 r = 0; F(i, 32) r |= (x >> i & 1) << (31 - i); return r; }
#else
#define KR 12
#include "keccak_asm.h"
#define rev __builtin_arm_rbit
#endif
#ifndef PASSES
#define PASSES 2
#endif
#ifndef CHEAT
#define CHEAT 0   // tests: a prover that deviates in one place
#endif
#define AT(n, word) if (CHEAT == n) (word) ^= 1
typedef struct { u64 a, b; } E;
void mul(E *, const E *, const E *), kma(u64 *, const u64 *, const u64 *), cl160(u32 *, const u32 *, const u32 *, u32), spread(u32 *, const u32 *, u32, u32), macc(E *, const E *, u32),
  bfm(u32 *, const u32 *, const u32 *, u32 *), bfly(u32 *, u32 *, const u32 *, u32 *), gather(u32 *, const u32 *), fbf(E *, const E *, const u64 *),
  table5(u32 *, const u32 *), apply5(u32 *, const u32 *, const u32 *), andacc(u32 *, const u32 *, const u32 *), cp8(void *, const void *, u32), xor8(void *, const void *, u32), zero8(void *, u32);
enum { LEAF = 2, NODE, TOP, MSG, LINK, RAND, PAD = 0x80000000, RO = 24, RQ = 26, RS = 64, RN = 86, RM = 88, RU = 92, CHUNK = 512, NTAG = (8700 + 736 * NT) / CHUNK + 1 };
// 96 rows of 16 components of 160 bits, in 32 x 32 blocks. By rows, word c of component u of row i is COMP(i, u)[32c]; transposed, a word holds one position of 32 rows.
// Rows 64 to 95 come from the random stream alone, so they serve as scratch, together with the 12 kB that follow.
u32 signer_work[7680 + 3072] __attribute__((aligned(8))); const u32 signer_work_len = sizeof signer_work, signer_key_len = 64;
#define T signer_work
#define WS (signer_work + 7680)
#define COMP(i, u) (T + (i) / 32 * 2560 + (u) * 160 + (i) % 32)
static struct { u32 chain[16], link[8], key[8], st[56], nd[50], rs[50], sp[50], rk[16], cache[NT][4][16], tab[256], out[CHUNK / 4], cv[8], buf[34], n, nb, nt, bad; u64 ex[NR];
  E zeta, tau, kappa, gamma, th, xi, L[25], cst[50], tp[32]; u8 stub[256], pos[32]; } w;
static u32 tags[NTAG][4], x[8], pass;

/* hashing and the gate */
static u32 rol(u32 a, u32 n) { n &= 31; return a << n | a >> (-n & 31); }
void keccak_round(u32 *s, int r, u32 *b) { u32 c[10], d[2];
  F(i, 10) c[i] = s[i] ^ s[i + 10] ^ s[i + 20] ^ s[i + 30] ^ s[i + 40];
  F(i, 5) { d[0] = c[(2 * i + 8) % 10] ^ rol(c[(2 * i + 3) % 10], 1); d[1] = c[(2 * i + 9) % 10] ^ c[(2 * i + 2) % 10];
    F(y, 5) F(e, 2) { u32 k = e + ROT[i][y]; b[2 * y + 10 * ((2 * i + 3 * y) % 5) + (k & 1)] = rol(s[2 * i + 10 * y + e] ^ d[e], k / 2); } }
  F(i, 50) s[i] = b[i] ^ (~b[i / 10 * 10 + (i + 2) % 10] & b[i / 10 * 10 + (i + 4) % 10]);
  s[0] ^= RC[r][0]; s[1] ^= RC[r][1]; }
static void role(u32 *s, u32 lane, u32 r) { s[2 * lane] ^= (r & 1) | (r >> 1 & 2); s[2 * lane + 1] ^= r >> 1 & 1; s[33] ^= PAD; }   // the domain byte opens a lane
NI void stream(u32 *o, u32 id, u32 n) { w.rs[16] = id; w.rs[17] = n; kf8(w.st, w.rs, 25); cp8(o, w.st, 4); }   // w.rs holds the root of the randomness
NI void node(u32 *o, const u32 *l, const u32 *r) { cp8(w.nd, l, 2); cp8(w.nd + 16, r, 2); kf8(o, w.nd, 8); }
NI void absorb(const void *p, u32 n) { const u32 *q = p; for (n /= 4; n--;) { w.buf[w.nb++] = *q++; if (w.nb == 34) il(w.sp, w.buf, 17), kf8(w.sp, w.sp, 25), w.nb = 0; } }
NI void squeeze(u32 *o, u32 r) { il(w.sp, w.buf, w.nb / 2); role(w.sp, w.nb / 2, r); kf8(w.sp, w.sp, 25); copy(o, w.sp, 64); wipe(w.sp, 200); w.nb = 0; }
NI void flush(void) { wipe((u8 *)w.out + w.n, CHUNK - w.n); F(i, CHUNK / 64) b3_short(w.cv, w.cv, w.out + 16 * i, w.nt, B3_LF(64, B3_KEYED));
  if (pass < PASSES - 1) copy(tags[w.nt], w.cv, 16); else if (PASSES == 1 || !(w.bad |= differ(tags[w.nt], w.cv, 16))) port_send(w.out, w.n);
  w.nt++; w.n = 0; }
NI void emit(const void *p, u32 n) { for (const u8 *q = p; n;) { u32 k = CHUNK - w.n < n ? CHUNK - w.n : n; copy((u8 *)w.out + w.n, q, k); q += k; n -= k; if ((w.n += k) == CHUNK) flush(); } }
NI void say(const void *p, u32 n) { emit(p, n); absorb(p, n); }
NI void emit_lanes(const u32 *p, u32 n) { u32 b[16]; for (; n; p += 16) { u32 k = n < 8 ? n : 8; ul(b, p, k); emit(b, 8 * k); n -= k; } }

/* fields and bit matrices */
static void add(E *o, const E *a) { o->a ^= a->a; o->b ^= a->b; }
NI void scale(E *o, const E *a, u64 k) { E t = {0, 0}; kma(&t.a, &a->a, &k); kma(&t.b, &a->b, &k); *o = t; }
NI void invert(E *o, const E *a) { E c = {a->a ^ a->b, a->b}, n; mul(&n, a, &c); u64 s = n.a, r = 1;
  F(i, 63) { u64 t = 0, q = 0; kma(&t, &s, &s); s = t; kma(&q, &r, &s); r = q; } scale(o, &c, r); }
NI void powers(E *p, const E *a, u32 n) { p[0].a = 1; p[0].b = 0; F(i, n - 1) mul(p + i + 1, p + i, a); }
static E unit(u32 k) { E e = {0, 0}; ((u32 *)&e)[k / 32 & 3] = 1u << k % 32; return e; }
NI void transpose(u32 *rows) { for (u32 h = 16; h > 0; h /= 2) { const u32 clear = ~0u / ((1u << h) + 1); F(p, 16) { const u32 lo = p + (p & -h), d = (rows[lo] >> h ^ rows[lo + h]) & clear; rows[lo] ^= d << h; rows[lo + h] ^= d; } } }
// Between the coefficients of a polynomial and its coordinates in the basis of products of the subspace polynomials W_i, which are binary
NI void basis(u32 *a, u32 s, u32 len, u32 nv, u32 sv, u32 back) { F(k, 7) { u32 i = back ? k + 1 : 7 - k, h = 1 << i;   // nv polynomials, sv words apart
    for (u32 o = 0; o + h < len; o += 2 * h) { u32 m = len - o - h < h ? len - o - h : h;
      F(q, m) { u32 n = o + (back ? q : m - 1 - q); F(j, i) if (!(j & ~i)) { u32 *d = a + s * (n + (1 << j)), *p = a + s * (n + h);
        if (nv == 4) add((E *)d, (E *)p); else for (u32 v = nv / 2; v--; d += 2 * sv, p += 2 * sv) d[0] ^= p[0], d[sv] ^= p[sv]; } } } } }
NI void to_columns(u32 back) { if (back) basis(T, 1, 160, 48, 160, 1); F(c, 240) transpose(T + 32 * c); if (!back) basis(T, 1, 160, 48, 160, 0); }
NI void sum(E *o, const E *k, const u32 *c, u32 stride, u32 reverse) { F(i, 5) macc(o + 32 * i, k, reverse ? rev(c[stride * (4 - i)]) : c[stride * i]); }
static u32 pm(u32 a, u32 b) { u32 r = 0; for (; b; b >>= 1, a = a << 1 ^ (a >> 15) * 0x1002d) if (b & 1) r ^= a; return r; }   // public values only
static u32 bm(u32 a, u32 b) { u32 r = 0; F(i, 16) if (a >> i & 1) F(j, 16) if (b >> j & 1) r ^= PW[i][j]; return r; }

NI void twiddle(u32 *t, u32 c) { F(q, 4) if (c >> 4 * q & 15) xor8(t, TW[16 * q + (c >> 4 * q & 15)], 2); }   // adds the matrix of multiplication by c

/* the rows */
NI void random_rows(void) { F(i, 80) stream(T + 5120 + 32 * i, 1, i); F(u, 12) F(i, 11) *COMP(RS + i, 4 + u) &= ~1; F(c, 5) COMP(RM + 3, 15)[32 * c] = 0; }
NI void call(u32 *s, u32 c) { u32 b[50]; F(r, 13) { if (r < 12) keccak_round(s, r, b); else copy(b, s, 200); F(i, 50) COMP(r < 12 ? 12 * c + r : RO + c, 6 + i % 10)[32 * (i / 10)] = b[i]; } wipe(b, 200); }
NI void key_state(u32 *s, const u32 *seed) { wipe(s, 200); is(s, seed, 4); is(s + 8, (const u32 *)ID, 4); role(s, 8, RAND); kf8(s, s, 25); wipe(s + 32, 72); copy(s + 32, WORD16[0], 8); }
NI void quotients(void) { u32 (*V)[80] = (void *)WS, *A = V[25], *B = A + 80, *p = B + 80, c[5];
  F(q, 25) { wipe(p, 620);
    F(g, 10) { u32 ua = 6 + (g + 2) % 10, ub = 6 + (g + 4) % 10; zero8(A, 20);
      F(l, 25) { u32 k = pm(LP[q][l], BETA[g]); const u32 *a = COMP(l < 24 ? l : RN, ua), *b = COMP(l < 24 ? l : RN + 1, ub); spread(A, a, 128, k); spread(B, b, 128, LP[q][l]);
        if (l < 24) { F(i, 5) c[i] = a[32 * i] & b[32 * i]; spread(p, c, 4, k); } }   // on a witness, C_g is the product of the two components
      F(i, 16) andacc(p + 5 * i, A + 5 * i, B); }
    for (u32 k = 30; k > 15; k--) spread(p + 5 * (k - 16), p + 5 * k, 4, 0x2d);
    copy(V[q], p, 320); }
  F(s, 25) { zero8(A, 20); F(q, 25) for (u32 k = 0, m = MI[s][q]; k < 16; k++, m = pm(m, 2)) spread(A, V[q] + 5 * k, 4, m);
    F(k, 16) spread(B, A + 5 * k, 4, TOC[k]);
    F(u, 16) F(i, 5) COMP(RQ + (16 * s + u) / 12, 4 + (16 * s + u) % 12)[32 * i] = B[5 * u + i]; } }
NI void rows(const struct sign_in *in) { u32 s[50], ak[16]; wipe(T, 20480); key_state(s, in->seed);
  absorb(in->seed, 32); absorb(in->noise, 32); absorb(in->image, 32); absorb(ID, 32); absorb(x, 32); absorb(w.rk, 64); squeeze(w.rs, RAND); role(w.rs, 9, RAND); role(w.nd, 16, NODE);   // w.rk holds alpha and the scope
  call(s, 0); copy(ak, s, 64); wipe(s, 200); is(s, w.rk, 8); copy(s + 16, ak, 64); copy(s + 32, WORD16[1], 8); AT(5, s[40]); AT(6, s[20]); call(s, 1); ul(w.rk, s, 8); wipe(s, 200); AT(1, *COMP(5, 9)); AT(2, w.rk[3]); AT(3, *COMP(RO, 7)); AT(4, COMP(RO + 1, 15)[128]);
  F(i, 40) stream(T + i / 20 * 2560 + i % 20 * 32, 2, i);
  random_rows(); F(i, 2) { stream(s, 3, i); copy(w.ex + 16 * i, s, i ? 8 * NR - 128 : 128); } quotients(); AT(7, *COMP(RQ + 2, 8)); }

/* columns and trees */
NI void evaluate(u32 p) { u32 (*v)[48] = (void *)WS, t[16], s[16], y[48]; zero8(t, 2); zero8(s, 2); twiddle(t, p >> 6); twiddle(s, p >> 7);   // the 64 columns from point p
  F(n, 64) { gather(v[n], T + n); gather(y, T + 64 + n); bfm(v[n], y, t, w.tab);
    if (n < 32) gather(y, T + 128 + n); else if (n < 32 + NR) { zero8(y, 6); F(u, 16) y[3 * u + 2] = (u32)(w.ex[n - 32] >> 4 * u) << 28; } else continue;
    bfm(v[n], y, s, w.tab); }
  for (u32 i = 6, c = p >> 6; i--;) for (u32 o = 0; o < 64; o += 2 << i) { twiddle(t, c ^ (p + o) >> i); c = (p + o) >> i; F(k, 1 << i) bfly(v[o + k], v[o + k + (1 << i)], t, w.tab); }
  wipe(y, 192); }
// A quarter of stratum q: 64 leaves and their tree. If mine < 64, sends that leaf and its six lowest siblings.
NI void quarter(u32 *top, u32 q, u32 k, u32 mine) { u32 st[7][16], salt[32], sib[6][16], n = 0, i0 = 64 * k; evaluate((i0 & 127) | i0 >> 7 << 8 | (q & 3) << 9 | q >> 2 << 12 | 1 << 15);
  F(i, 64) { const u32 *v = WS + 48 * i; if (!(i & 3)) stream(salt, 4, 64 * q + 16 * k + i / 4);
    cp8(w.st, salt + 8 * (i & 3), 1); cp8(w.st + 8, v, 4); zero8(w.st + 34, 2); kf8(w.st, w.st, 25); xor8(w.st, v + 26, 2); F(j, 6) w.st[16 + j] ^= v[42 + j]; role(w.st, 11, LEAF); kf8(st[n++], w.st, 8);
    if (i == mine) emit_lanes(salt + 8 * (i & 3), 4), emit_lanes(v, 24);
    for (u32 l = 0; l < 6; l++) { if ((i >> l ^ 1) == mine >> l) cp8(sib[l], st[n - 1], 2); if (!(i >> l & 1)) break; n--; node(st[n - 1], st[n - 1], st[n]); } }
  if (mine < 64) emit_lanes(sib[0], 48); else copy(top, st[0], 64);
  wipe(salt, 128); }

/* challenges */
NI void answer(void *o, u32 i, const u32 *d, u32 blocks) { F(c, blocks) b3_short((u32 *)o + 16 * c, w.key, d, c, B3_LF(DIG[i], B3_KEYED | B3_START | B3_END | B3_ROOT | B3_WIDE)); }
NI u32 rank_ok(void) { u32 D[NT + 1] = {1}, piv[32] = {0}, rank = 0;
  F(q, NT) { u32 i = w.pos[q], p = (i & 127) | i >> 7 << 8 | (q & 3) << 9 | q >> 2 << 12 | 1 << 15; for (u32 k = q + 1; k + 1; k--) D[k] = bm(D[k], p) ^ (k ? D[k - 1] : 0); }
  F(u, 16) { u32 e = 0; F(k, NT + 1) e |= (D[k] >> u & 1) << k;
    F(n, 32 - NT) for (u32 v = e << n; v;) { u32 b = __builtin_clz(v); if (!piv[b]) { piv[b] = v; rank++; break; } v ^= piv[b]; } }
  return rank == 32; }
NI u32 valid(u32 i, const u32 *a) { E t;
  if (i == 1) { copy(&w.zeta, a, 80); t = w.zeta; F(k, 16) mul(&t, &t, &t); return (w.tau.a | w.tau.b) && differ(&t, &w.zeta, 16); }
  if (i == 2) { copy(&w.xi, a, 16); mul(&t, &w.tau, &w.xi); return w.xi.b && t.b; }
  if (i == 3) { copy(w.pos, a, NT); return rank_ok(); }
  return 1; }
// Closes message i under its role, finds the least nonce, and leaves the answer in a
NI void round(u32 i, u32 r, u32 *a, u32 blocks) { u32 s[50], o[16], d[16], used = 0, m[80] = {0}; F(k, i) used += DIG[k];
  copy(s, w.chain, 64); squeeze(s + 16, r); wipe(s + 32, 72);
  u8 *b = (u8 *)m; copy(b, ID, 32); b[32] = i + 1; copy(b + 33, x, 32); copy(b + 65, w.link, 32); copy(b + 97, w.stub, used); copy(w.key, B3_IV, 32);
  for (u32 n = 97 + used, k = 0; k < n; k += 64) b3_short(w.key, w.key, m + k / 4, 0, B3_LF(n - k < 64 ? n - k : 64, (k ? 0 : B3_START) | (n - k > 64 ? 0 : B3_END | B3_ROOT)));
  MARK(20 + i);
  for (u32 nu[2] = {0, LINK << 16 | PAD};; nu[0]++) { is(s + 32, nu, 1); kf8(o, s, 8); ul(d, o, 8); for (u32 k = DIG[i]; k < 64; k++) ((u8 *)d)[k] = 0;
    answer(a, i, d, 1); if (CHEAT != 13 && a[0] & ((1 << GRIND[i]) - 1)) continue;
    answer(a, i, d, blocks); if (valid(i, a + 8)) { nu[1] = 0; emit(nu, 6); break; } }
  MARK(30 + i); copy(w.chain, o, 64); copy(w.stub + used, d, DIG[i]); copy(w.link, a, 32); }

/* the second message */
static u32 used(u32 i, u32 u) { return u < 4 || (i < RQ ? u > 5 : i < 62 ? 12 * (i - RQ) + u - 4 < 400 : i > 63 && (i != RM + 3 || u < 15)); }   // components that may be nonzero
NI void send_g(const u64 *y) { u32 *G = WS + 96, *acc = G + 384, *b = acc + 320, *tab = b + 32, t[16]; u64 *g = (u64 *)(tab + 512); zero8(G, 48); zero8(tab, 64);
  F(j, NR + 1) { u64 c = y[j]; zero8(acc, 40);   // acc: the planes of the four coordinates over B
    F(i, RU) { u64 k = 0, n = 0; F(h, 2) for (u32 m = c >> 32 * h; m; m &= m - 1) k ^= WIRE[32 * h + __builtin_ctz(m)];
      table5(tab, COMP(i, 0)); F(h, 4) { zero8(t, 2); twiddle(t, k >> 16 * h); apply5(acc + 80 * h, t, tab); }
      kma(&n, &c, y + NR + 1 + j); c = n; }
    if (!j) F(k, 64) F(i, 5) acc[5 * k + i] ^= COMP(RU + k / 16, k & 15)[32 * i];
    F(k, 64) { u32 *o = G + 6 * k, *a = acc + 5 * k; F(i, 5) o[i] ^= a[i] << j, o[i + 1] ^= a[i] >> 1 >> (31 - j); } }
  F(h, 2) { zero8(acc, 40); F(k, 64) { u64 e = 0, X = 1 << k / 16; kma(&e, CB + k % 16, &X); spread(acc, G + 6 * k + h, 4, e); spread(acc + 160, G + 6 * k + h, 4, e >> 32); }   // to the basis of K: words 0 to 4, then word 5
    F(k, 64) if (h) copy(G + 6 * k, tab + 5 * k, 20), G[6 * k + 5] = acc[5 * k + 4]; else copy(tab + 5 * k, acc + 5 * k, 20); }
  wipe(g, 8 * 192); F(k, NR) F(h, 4) { u64 e = 0, X = 1 << h; F(u, 16) e ^= CB[u] & -(w.ex[k] >> (4 * u + h) & 1); kma(g + 160 + k, &e, &X); }
  basis((u32 *)g, 2, 160 + NR, 2, 1, 1);
  F(c, 6) F(h, 2) { F(k, 32) b[k] = G[6 * (32 * h + k) + c]; transpose(b); F(k, 32) ((u32 *)g)[2 * (32 * c + k) + h] ^= b[k]; }
  AT(8, g[170]); say(g, 8 * (160 + NR)); }

/* weights. Sets 0 to 2 are weights on L^-1 of a lane: the gates' outputs, and the glue on the two inputs. Sets 3 and 4 are the glue on the two outputs. */
NI void lagrange(void) { E p = {1, 0}, t; F(l, 24) { w.L[l] = p; t = w.zeta; t.a ^= ETA[l]; mul(&p, &p, &t); } w.L[24] = p; p.a = 1; p.b = 0;
  for (u32 l = 24; l--;) { mul(w.L + l, w.L + l, &p); scale(w.L + l, w.L + l, LC[l]); t = w.zeta; t.a ^= ETA[l]; mul(&p, &p, &t); }
  powers(w.tp, &w.tau, 32); }
#define HALF(set, z) (set ? z / 32 : z & 1)
#define EXPO(set, z) (set ? z % 32 : z / 2)
// cst[2n+h]: the constant of word n, half h. For sets 0 to 2, phi is the column term of theta^-T; par is scratch. They have 320 and 640 elements.
NI void weights(u32 set, E *phi, E *par) { E p = w.th; wipe(w.cst, 800);
  if (!set) { mul(&p, w.tp + 31, &w.tau); F(g, 10) scale(w.cst + g, &w.kappa, CB[g]); F(g, 40) mul(w.cst + 10 + g, w.cst + g, &p); }
  else for (u32 e = 1; e < 57; e++, mul(&p, &p, &w.th)) {
    if (e < 19 ? set == 1 : e < 37 && set == 2) w.cst[32 + (e - 1) % 18] = p; else if (e > 36 && e < 53 && set / 2 == 1) w.cst[e - 37 + 16 * (set == 2)] = p; else if (e > 52 && set == 4) w.cst[e - 53] = p; }
  if (set > 2) return;
  F(i, 5) F(h, 2) { p = w.cst[2 * i + h]; F(y, 4) add(&p, w.cst + 2 * i + h + 10 * y + 10); F(k, 32) mul(par + 64 * i + (set ? 32 * h + k : 2 * k + h), &p, w.tp + k); }
  // With e = X + X^4 Z, the column term is par * (1 + 1/(1+e)), and 1/(1+e) = (1+e)(1+e^2)...(1+e^32) / (1+X+X^4), where 1/(1+X+X^4) = 1+X^2+X^3
  E *p0 = par; F(k, 7) { E *o = k & 1 ? par + 320 : phi; u32 a = k < 6 ? (1 << k) % 5 : 2, b = k < 6 ? 5 - a : 3, dz = k < 6 ? 1 << k : 0;
    F(i, 5) F(z, 64) { E s = p0[64 * i + z]; add(&s, p0 + 64 * ((i + a) % 5) + z); add(&s, p0 + 64 * ((i + b) % 5) + ((z + dz) & 63)); o[64 * i + z] = s; } p0 = o; }
  xor8(phi, par, 160); }
NI void omega(E *a, u32 set, u32 g, const E *phi) { u32 xl = g / 2; zero8(a, 80);   // the weight polynomial of component g
  F(j, 160) { u32 yl = j / 32, z = 2 * (j % 32) + (g & 1), n = xl + 5 * yl;
    if (set < 3) { u32 i = (xl + 3 * yl) % 5; z = (z - ROT[i][xl]) & 63; const E *c = w.cst + 2 * i + 10 * xl + HALF(set, z); if (c->a | c->b) mul(a + j, c, w.tp + EXPO(set, z)); add(a + j, phi + 64 * i + z); }
    else if (n < 8) { E u = unit(64 * (n & 1) + z); if (set == 3) mul(a + j, w.cst + 2 * n + z / 32, w.tp + z % 32); else mul(a + j, w.cst + n / 2, &u); } } }

/* the third message */
static u64 emb(u32 b) { u64 r = 0; for (; b; b &= b - 1) r ^= CB[__builtin_ctz(b)]; return r; }
// Additive FFT over F on the 2^k points from p, forward or back
NI void fft(E *a, u32 k, u32 p, u32 back) { F(m, k) { u32 i = back ? m : k - 1 - m, h = 1 << i;
    for (u32 o = 0; o < 1u << k; o += 2 * h) { u64 t = emb((p + o) >> i); F(j, h) { E *l = a + o + j; if (back) add(l + h, l); if (t) fbf(l, l + h, &t); if (!back) add(l + h, l); } } } }
// e += the n coordinates at a, folded to the 64 that describe the polynomial on the points from 256
NI void fold(E *e, const E *a, u32 n) { for (u32 j = 0; j < n; j++) { u64 t = 1, c6 = CB[2], c7 = CB[1]; if (j & 64) t = c6; if (j & 128) { u64 u = 0; kma(&u, &t, &c7); t = u; } if (j < 64) add(e + j, a + j); else fbf(e + (j & 63), a + j, &t); } }
NI void values(E *a) { basis((u32 *)a, 4, 160, 4, 1, 0); zero8(a + 160, 80); fold(a + 256, a, 160); fft(a, 8, 0, 0); fft(a + 256, 6, 256, 0); }   // at the points 0 .. 319
NI void product(E *P, E *a) { E *b = a + 320; values(a); values(b); F(i, 320) mul(a + i, a + i, b + i); xor8(P, a, 160); }
NI void interpolate(E *P) { fft(P, 8, 0, 1); fft(P + 256, 6, 256, 1); fold(P + 256, P, 256); basis((u32 *)P, 4, 256, 4, 1, 1);
  basis((u32 *)(P + 256), 4, 64, 4, 1, 1); F(j, 64) add(P + j + 1, P + 256 + j); }   // W_8 = X^256 + X
// acc (128 planes of ten words) += a * component(1/Y), for a polynomial a over F and a binary one
NI void sliced(u32 *acc, E *a, const u32 *c) { u32 *p = (u32 *)(a + 160), b[32], r[5]; F(i, 5) r[i] = rev(c[32 * (4 - i)]);
  F(i, 5) F(h, 4) { F(k, 32) b[k] = ((u32 *)(a + 32 * i + k))[h]; transpose(b); F(k, 32) p[5 * (32 * h + k) + i] = b[k]; }
  F(k, 128) cl160(acc + 10 * k, p + 5 * k, r, 4); wipe(r, 20); }
NI void send_P(void) { E *P = (E *)WS, *phi = P + 320, *a = (E *)(T + 5120), *b = a + 320, k, s; u32 *N = (u32 *)(phi + 320); zero8(P, 160);
  F(i, 100) N[i] = COMP(RN + i / 50, 6 + i / 5 % 10)[32 * (i % 5)];
  weights(0, phi, a);
  F(g, 10) { omega(a, 0, g, phi); zero8(b, 80); F(l, 23) if (l != 11) sum(b, w.L + l, COMP(l + 1, 6 + g), 32, 1); product(P, a); }
  powers(phi, &w.tau, 161);
  F(g, 10) { u32 ga = (g + 2) % 10, gb = (g + 4) % 10; zero8(a, 80); zero8(b, 80); scale(&s, &w.kappa, CB[g]);
    F(l, 25) { mul(&k, &s, w.L + l); if (l < 24) sum(a, &k, COMP(l, 6 + ga), 32, 0), sum(b, w.L + l, COMP(l, 6 + gb), 32, 1); else sum(a, &k, N + 5 * ga, 1, 0), sum(b, w.L + l, N + 50 + 5 * gb, 1, 1); }
    F(j, 160) mul(a + j, a + j, phi + j);
    product(P, a); }
  interpolate(P); MARK(5); random_rows();
  F(i, 132) { k = unit(i); sum(P, &k, COMP(RS + i / 12, 4 + i % 12), 32, 1); sum(P + 160, &k, COMP(RS + 11 + i / 12, 4 + i % 12), 32, 1); }
  zero8(a, 80); zero8(b, 80); s = w.gamma;
  F(g, 10) { F(l, 25) { mul(&k, &s, w.L + l); if (l < 24) sum(a, &k, COMP(l, 6 + g), 32, 0); else sum(a, &k, N + 5 * g, 1, 0); } mul(&s, &s, &w.gamma); }
  F(j, 160) { mul(&k, a + j, phi + j); add(P + 160 + j, &k); }
  F(g, 10) { scale(&s, &w.kappa, CB[g]); F(c, 2) { mul(&k, &s, w.L + 12 * c + 11); sum(b, &k, COMP(RO + c, 6 + g), 32, 1); }   // terms whose weight is a multiple of the sum of (tau Y)^j
    scale(&s, &w.kappa, CB[g] ^ CB[(g + 6) % 10]); F(l, 24) { mul(&k, &s, w.L + l); sum(b, &k, COMP(l, 6 + g), 32, 1); } }
  mul(&s, &w.kappa, w.L + 24); F(q, 400) { scale(&k, &s, CB[q & 15]); sum(b, &k, COMP(RQ + q / 12, 4 + q % 12), 32, 1); if ((q & 15) == 15) mul(&s, &s, &w.zeta); }
  s.a = s.b = 0; F(n, 319) { mul(&s, &s, &w.tau); if (n < 160) add(&s, b + n); else mul(&k, b + n - 160, phi + 160), add(&s, &k); add(P + n, &s); }
  MARK(6); u32 *acc = (u32 *)b, t[32];
  for (u32 set = 1; set < 5; set++) { weights(set, phi, a); if (set < 3) zero8(acc, 160); F(g, 10) { omega(a, set, g, phi); sliced(acc, a, COMP(set < 3 ? 12 * set - 12 : RO + set - 3, 6 + g)); }
    if (set == 1 || set == 4) F(i, 10) F(h, 4) { F(j, 32) t[j] = acc[10 * (32 * h + j) + i]; transpose(t); F(j, 32) ((u32 *)(P + 32 * i + j))[h] ^= t[j]; } }
  AT(9, P[7].a); say(P, 16 * 159); say(P + 160, 16 * 160); wipe(t, 128); }

/* the fourth message */
// inv[k]: the coordinates of the k-th unit vector in the powers of theta; m: the minimal polynomial
NI void coordinates(u32 *o, const E *y, const E *inv) { E r = {0, 0}; F(h, 4) for (u32 v = ((const u32 *)y)[h]; v; v &= v - 1) add(&r, inv + 32 * h + __builtin_ctz(v)); copy(o, &r, 16); o[4] = 0; }
NI void power_basis(E *inv, u32 *m, const E *th) { E *p = inv + 128; powers(p, th, 129); F(i, 128) inv[i] = unit(i);
  F(c, 128) { u32 i = c; while (!(((u32 *)(p + i))[c / 32] >> c % 32 & 1)) i++;
    if (i != c) add(p + c, p + i), add(inv + c, inv + i);
    F(k, 128) if (k != c && ((u32 *)(p + k))[c / 32] >> c % 32 & 1) add(p + k, p + c), add(inv + k, inv + c); }
  coordinates(m, p + 128, inv); m[4] = 1; }
NI void times(u32 *acc, const u32 *m, u32 i) { F(u, 16) if (used(i, u)) cl160(acc + 10 * u, m, COMP(i, u), 128); }
NI void say_z(u32 *z) { F(u, 16) copy(z + 9 * u, z + 10 * u, 36); say(z, 576); }
NI void send_z(void) { E *a = (E *)(T + 5120), *phi = (E *)WS, *om = phi + 320, *inv = om + 50, th, e = {0, 0}, s, k, x160; u32 m[5], c[5], *z = (u32 *)(inv + 257), *acc = z + 160;
  F(set, 5) { weights(set, phi, a); F(g, 10) { omega(a, set, g, phi); s.a = s.b = 0; for (u32 j = set < 3 ? 160 : 64; j--;) mul(&s, &s, &w.xi), add(&s, a + j); om[10 * set + g] = s; } }
  random_rows(); mul(&th, &w.tau, &w.xi); F(j, 160) mul(&e, &e, &th), e.a ^= 1;
  F(h, 2) { if (h) invert(&th, &w.xi); power_basis(inv, m, &th); wipe(z, 640); F(l, 25) { coordinates(c, w.L + l, inv); times(z, c, l < 24 ? l : RN + h); } times(z, m, RM + h); AT(10 + h, z[3]); say_z(z); }
  wipe(z, 640); times(z, m, RM + 2); F(u, 15) F(i, 5) z[10 * u + i] ^= COMP(RM + 3, u)[32 * i];
  mul(&x160, &w.xi, &w.xi); mul(&x160, &x160, &x160); mul(&x160, &x160, &w.xi); F(i, 5) mul(&x160, &x160, &x160);
  E *zp = phi; powers(zp, &w.zeta, 27); mul(&s, &w.kappa, &e); mul(&k, &s, w.L + 24); F(i, 27) mul(zp + i, zp + i, &k);
  F(u, 12) { u32 g = u - 2; zero8(acc, 20);
    F(i, RN) { E y, t; u32 q = 12 * (i - RQ) + u;
      if (i < RQ) { if (u < 2) continue;
        if (i < RO) { scale(&y, &s, CB[g] ^ CB[(g + 6) % 10]); mul(&y, &y, w.L + i); if (i % 12) mul(&t, w.L + i - 1, om + g); else t = om[10 + 10 * (i / 12) + g]; }
        else { scale(&y, &s, CB[g]); mul(&y, &y, w.L + 12 * (i - RO) + 11); t = om[30 + 10 * (i - RO) + g]; }
        add(&y, &t); }
      else if (i < 62) scale(&y, zp + q / 16, CB[q & 15]);
      else if (i < RS) continue;
      else { y = unit(12 * ((i - RS) % 11) + u); if (i > RS + 10) mul(&y, &y, &x160); }
      coordinates(c, &y, inv); times(acc, c, i); }
    F(v, 16) for (u32 d = DUAL[u][v]; d; d &= d - 1) F(i, 9) z[10 * __builtin_ctz(d) + i] ^= acc[10 * v + i]; }
  AT(12, z[3]); say_z(z); }

NI void prove(const struct sign_in *in) { u32 n[16], *a = WS;
  wipe(&w, sizeof w); copy(w.rk, in->aux, 64); MARK(1); rows(in); stream(a, 5, 0); copy(w.chain, a, 32); is(w.chain + 8, (const u32 *)ID, 4); emit_lanes(w.chain, 4); say(w.rk, 64);
  MARK(2); to_columns(0);
  F(q, NT) { F(k, 4) quarter(w.cache[q][k], q, k, 64); node(a, w.cache[q][0], w.cache[q][1]); node(n, w.cache[q][2], w.cache[q][3]); node(n, a, n); ul(n, n, 8); absorb(n, 64); }
  to_columns(1); round(0, TOP, a, 6); send_g((u64 *)(a + 8)); round(1, MSG, a, 2); lagrange(); send_P(); round(2, MSG, a, 1); send_z(); round(3, MSG, a, 1); to_columns(0);
  F(q, NT) { u32 k = w.pos[q] / 64; quarter(0, q, k, w.pos[q] % 64); emit_lanes(w.cache[q][k ^ 1], 8); node(n, w.cache[q][~k & 2], w.cache[q][(~k & 2) + 1]); emit_lanes(n, 8); }
  emit(w.stub, DIG[0] + DIG[1] + DIG[2] + DIG[3]); flush(); MARK(7); }
NI void clear(void) { volatile u32 z[400]; F(i, 400) z[i] = 0; wipe(signer_work, sizeof signer_work); }
u32 signer_sign(const struct sign_in *in) { if (in->aux_len != 64) return 1; copy(x, in->msg, 32); for (pass = 0; pass < PASSES; pass++) prove(in), clear();
  u32 r = w.bad; wipe(&w, sizeof w); wipe(tags, sizeof tags); return r; }
void signer_key(const u32 *seed, u8 *key) { u32 s[50]; key_state(s, seed); kf8(s, s, 25); ul(s, s, 8); copy(key, s, 64); wipe(s, 200); }
u32 signer_kat(void) { static const u32 z[8]; u32 k[16]; signer_key(z, (u8 *)k); return k[0] ^ KAT; }
