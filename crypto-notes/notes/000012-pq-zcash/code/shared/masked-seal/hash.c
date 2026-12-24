// G = BLAKE2b-512 of 128 bytes under a fixed personal string, the trees over files and lists, and the transcript.
#include "seal.h"
static const u64 IV[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
#define H0 (IV[0] ^ 0x01010040)
#define H6 (IV[6] ^ 0x666f6f72702d7170)   // "pq-proof"
#define H7 (IV[7] ^ 0x472d7265776f742d)   // "-tower-G"
#define ROUNDS(R) R(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15) R(14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3) R(11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4) \
  R(7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8) R(9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13) R(2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9) \
  R(12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11) R(13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10) R(6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5) \
  R(10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0) R(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15) R(14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3)
#define ROUND(a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p) Q(0,4,8,12,a,b) Q(1,5,9,13,c,d) Q(2,6,10,14,e,f) Q(3,7,11,15,g,h) Q(0,5,10,15,i,j) Q(1,6,11,12,k,l) Q(2,7,8,13,m,n) Q(3,4,9,14,o,p)
#define QG(ADD, XOR, ROR, a, b, c, d, x, y) v[a] = ADD(ADD(v[a], in[x]), v[b]); v[d] = ROR(XOR(v[d], v[a]), 32); v[c] = ADD(v[c], v[d]); v[b] = ROR(XOR(v[b], v[c]), 24); \
  v[a] = ADD(ADD(v[a], in[y]), v[b]); v[d] = ROR(XOR(v[d], v[a]), 16); v[c] = ADD(v[c], v[d]); v[b] = ROR(XOR(v[b], v[c]), 63);
#define SADD(a, b) ((a) + (b))
#define SXOR(a, b) ((a) ^ (b))
#define SROR(a, r) ((a) >> (r) | (a) << (64 - (r)))
void G(const u64 in[16], u64 out[8]) {
  u64 h[8] = {H0, IV[1], IV[2], IV[3], IV[4], IV[5], H6, H7}, v[16];
  for (int i = 0; i < 8; i++) v[i] = h[i], v[8 + i] = IV[i];
  v[12] ^= 128; v[14] = ~v[14];
#define Q(a, b, c, d, x, y) QG(SADD, SXOR, SROR, a, b, c, d, x, y)
  ROUNDS(ROUND)
#undef Q
  for (int i = 0; i < 8; i++) out[i] = h[i] ^ v[i] ^ v[8 + i];
}
AI void g8(const V in[16], V *out, int n) {
  u64 h[8] = {H0, IV[1], IV[2], IV[3], IV[4], IV[5], H6, H7}; V v[16];
  U_ for (int i = 0; i < 8; i++) v[i] = _mm512_set1_epi64(h[i]), v[8 + i] = _mm512_set1_epi64(i == 4 ? IV[4] ^ 128 : i == 6 ? ~IV[6] : IV[i]);
#define Q(a, b, c, d, x, y) QG(_mm512_add_epi64, vx, _mm512_ror_epi64, a, b, c, d, x, y)
  ROUNDS(ROUND)
#undef Q
  U_ for (int i = 0; i < n; i++) out[i] = vx3(_mm512_set1_epi64(h[i]), v[i], v[8 + i]);
}
void G8(const V in[16], V out[8]) { g8(in, out, 8); }
void G8d(const V in[16], V out[4]) { g8(in, out, 4); }

Dg tree96(int kind, const u8 *b, size_t len) {
  size_t n = (len + 95) / 96; Dg *d = malloc(32 * (n + 9));
#pragma omp parallel for
  for (size_t i = 0; i < n; i += 8) {
    u64 x[8][16] = {0}; V in[16], o[4];
    for (size_t j = 0; j < 8 && i + j < n; j++) { size_t at = 96 * (i + j); x[j][0] = tag(kind, 0, 0, 0, 0, i + j); memcpy(x[j] + 1, b + at, len - at < 96 ? len - at : 96); }
    for (int j = 0; j < 8; j++) in[j] = VL(x[j]), in[8 + j] = VL(x[j] + 8);
    t8(in); t8(in + 8); G8d(in, o);
    for (int j = 0; j < 8; j++) for (int w = 0; w < 4; w++) d[i + j].w[w] = ((u64 *)&o[w])[j];
  }
  for (int h = 1; n > 1; h++) {
    d[n] = (Dg){{0}}; n = (n + 1) / 2;
    for (size_t i = 0; i < n; i += 8) {
      V in[16], o[4]; for (int w = 0; w < 16; w++) in[w] = ZE;
      for (size_t j = 0; j < 8 && i + j < n; j++) { ((u64 *)&in[0])[j] = tag(kind, 0, h, 0, 0, i + j); for (int w = 0; w < 8; w++) ((u64 *)&in[5 + w])[j] = ((u64 *)&d[2 * (i + j)])[w]; }
      G8d(in, o);
      for (size_t j = 0; j < 8 && i + j < n; j++) for (int w = 0; w < 4; w++) d[i + j].w[w] = ((u64 *)&o[w])[j];
    }
  }
  Dg r = d[0]; free(d); return r;
}

void tr_start(Tr *t, Dg sid) { t->sid = t->st = sid; t->step = 0; t->nq = 0; t->pos = 0; t->stop = 0; }
void tr_bytes(Tr *t, void *p, size_t n) {
  if (t->stop || t->pos + n > t->len) longjmp(t->out, 1);
  if (t->prover) memcpy(t->b + t->pos, p, n); else memcpy(p, t->b + t->pos, n);
  t->pos += n;
}
static void step(Tr *t, u64 tg, const u64 *data, int n) {
  u64 in[16] = {tg}, o[8]; memcpy(in + 1, &t->st, 32); memcpy(in + 5, data, 8 * n); G(in, o); memcpy(&t->st, o, 32); t->step++;
}
void tr_absorb(Tr *t, const F *w, int n) {
  for (int i = 0; i < n; i++) { memcpy(t->q + t->nq, w + i, 16); if ((t->nq += 2) == 8) step(t, tag(1, 0, 0, 0, 0, t->step), t->q, 8), t->nq = 0; }
}
void tr_words(Tr *t, F *w, int n) { tr_bytes(t, w, 16 * (size_t)n); tr_absorb(t, w, n); }
void tr_root(Tr *t, Dg *r, int tree, int height) {
  tr_bytes(t, r, 32);
  if (t->nq) { memset(t->q + t->nq, 0, 64 - 8 * t->nq); step(t, tag(1, 0, 0, 0, 0, t->step), t->q, 8); t->nq = 0; }
  u64 d[5] = {r->w[0], r->w[1], r->w[2], r->w[3], tag(5, tree, height, 0, 0, 0)};
  step(t, tag(9, 0, 0, 0, 0, t->step), d, 5);
}
// the least nonce in [from, from + n) that passes, or all ones
static u64 search(const u64 in[16], u64 from, u64 n, u64 mask) {
  V x[16], y[8]; for (int i = 0; i < 16; i++) x[i] = _mm512_set1_epi64(in[i]);
  for (u64 c = from; c < from + n; c += 8) { x[11] = _mm512_add_epi64(_mm512_set1_epi64(c), _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0)); g8(x, y, 8);
    u32 k = _mm512_testn_epi64_mask(y[6], _mm512_set1_epi64(mask)); if (k) return c + __builtin_ctz(k); }
  return ~0ull;
}
void tr_draw(Tr *t, int g, F *c, int n) {
  u64 in[16] = {tag(2, 0, 0, 0, g, t->step)}, o[8], nonce = 0, mask = (1ull << g) - 1; int nb = g / 8 + 1; u64 esc = nb < 4 ? (1ull << 8 * nb) - 1 : ~0ull;
  memcpy(in + 1, &t->st, 32); memcpy(in + 5, t->q, 8 * t->nq);
  if (t->prover) {   // the least nonce that passes
    u64 best = ~0ull, step = g < 12 ? 8 : 512;
    for (u64 at = 0; best == ~0ull && at < t->budget; at += 32 * step) {
#pragma omp parallel for schedule(static, 1) if (g >= 12)
      for (int j = 0; j < 32; j++) if (at + step * j < __atomic_load_n(&best, __ATOMIC_RELAXED)) { u64 y = search(in, at + step * j, step, mask);
#pragma omp critical
        if (y < best) __atomic_store_n(&best, y, __ATOMIC_RELAXED); } }
    nonce = best < t->budget ? best : t->budget;
    if (nonce + 8 > t->budget) t->stop = 1; else t->budget -= nonce + 8;
    if (CHEATS_AT(SKIP_GRINDING, g)) for (nonce = 0; in[11] = nonce, G(in, o), !(o[6] >> (g - 1) & 1) || o[6] & mask >> 1;) nonce++;   // all bits but the last
    if (nonce >= esc || (CHEATS_AT(LONG_NONCE, g) && nb < 4)) tr_bytes(t, &esc, nb), tr_bytes(t, &nonce, 4); else tr_bytes(t, &nonce, nb);
  } else {
    tr_bytes(t, &nonce, nb);
    if (nonce == esc) { nonce = 0; tr_bytes(t, &nonce, 4); tr_check(t, nonce >= esc); }
  }
  in[11] = nonce; G(in, o); tr_check(t, !(o[6] & mask) || CHEATS_AT(SKIP_GRINDING, g));
  memcpy(&t->st, o, 32); memcpy(c, o + 4, 16); t->step++; t->nq = 0;
  for (int j = 1; 4 * j - 3 < n; j++) { in[0] += 1 << 16; G(in, o); int m = n - (4 * j - 3); memcpy(c + 4 * j - 3, o, 16 * (m < 4 ? m : 4)); }
}
void cl_form(const Claim *c, F lam[PADS]) {
  F s = F1; int ep = c->ns; memset(lam, 0, 16 * PADS);
  for (int i = c->n - 1; i >= 0; i--) { while (ep > c->e[i].epoch) s = fm(s, c->s[--ep]); if (c->e[i].pad < PADS) lam[c->e[i].pad] = fx(lam[c->e[i].pad], fm(s, c->e[i].c)); }
}
F SYM[32];
void seal_init(void) { f_init(); for (int c = 0; c < 32; c++) SYM[c] = fm(CB[c & 7], fm(c & 8 ? CB[8] : F1, c & 16 ? CB[16] : F1)); }
