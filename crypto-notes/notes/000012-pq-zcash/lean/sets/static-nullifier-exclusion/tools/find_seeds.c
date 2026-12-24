/* Writes Witnesses/ShardData.lean: 258 values of rho for which the zero-value note of Witnesses/Actions.lean
   has a nullifier in shard 00000 (its top 15 bits are zero), those nullifiers, and roots of the note tree's
   subtrees. Lean checks every value.
       cc -O2 -o find_seeds find_seeds.c && ./find_seeds > ../Witnesses/ShardData.lean */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef uint32_t u32; typedef uint64_t u64; typedef struct { u64 w[4]; } D;
static const u32 IV[8] = {0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
static const int PERM[16] = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};
#define ROT(x,r) ((x) >> (r) | (x) << (32 - (r)))
static void g(u32 *s, int a, int b, int c, int d, u32 x, u32 y) {
  s[a] += s[b] + x; s[d] = ROT(s[d] ^ s[a], 16); s[c] += s[d]; s[b] = ROT(s[b] ^ s[c], 12);
  s[a] += s[b] + y; s[d] = ROT(s[d] ^ s[a], 8);  s[c] += s[d]; s[b] = ROT(s[b] ^ s[c], 7);
}
/* one compression on n <= 8 words of m; out has 64 bytes */
static void compress(u64 t, u32 len, u32 fl, D k, const u64 *m, int n, u64 out[8]) {
  u32 s[16], w[16] = {0}, p[16], cv[8], o[16];
  for (int i = 0; i < 4; i++) { cv[2*i] = k.w[i]; cv[2*i+1] = k.w[i] >> 32; }
  for (int i = 0; i < n && i < 8; i++) { w[2*i] = m[i]; w[2*i+1] = m[i] >> 32; }
  memcpy(s, cv, 32); memcpy(s + 8, IV, 16); s[12] = t; s[13] = t >> 32; s[14] = len; s[15] = fl;
  for (int r = 0; r < 7; r++) {
    g(s,0,4,8,12,w[0],w[1]); g(s,1,5,9,13,w[2],w[3]); g(s,2,6,10,14,w[4],w[5]); g(s,3,7,11,15,w[6],w[7]);
    g(s,0,5,10,15,w[8],w[9]); g(s,1,6,11,12,w[10],w[11]); g(s,2,7,8,13,w[12],w[13]); g(s,3,4,9,14,w[14],w[15]);
    for (int i = 0; i < 16; i++) p[i] = w[PERM[i]];
    memcpy(w, p, 64);
  }
  for (int i = 0; i < 8; i++) { o[i] = s[i] ^ s[i+8]; o[i+8] = s[i+8] ^ cv[i]; }
  for (int i = 0; i < 8; i++) out[i] = o[2*i] | (u64)o[2*i+1] << 32;
}
static D cmp(u64 t, u32 len, u32 fl, D k, const u64 *m, int n) { u64 o[8]; D r; compress(t, len, fl, k, m, n, o); memcpy(r.w, o, 32); return r; }
static D kd(const char *dom) {
  char b[64] = "pq shielded test"; u64 m[8] = {0}; D iv;
  strcat(b, dom);
  for (int i = 0; b[i]; i++) m[i/8] |= (u64)(unsigned char)b[i] << 8 * (i % 8);
  for (int i = 0; i < 4; i++) iv.w[i] = IV[2*i] | (u64)IV[2*i+1] << 32;
  return cmp(0, 0, 75, cmp(0, strlen(b), 43, iv, m, 8), m, 0);
}
static D kh(D k, int len, const u64 *m, int n) {
  int last = (len - 1) / 64;
  for (int i = 0; i < last; i++) k = cmp(0, 64, 16 + (i == 0), k, m + 8*i, 8);
  return cmp(0, len - 64 * last, 26 + (last == 0), k, m + 8*last, n - 8*last);
}
static u64 kmul(u64 a, u64 b) { u64 r = 0; for (; b; b >>= 1) { if (b & 1) r ^= a; a = a << 1 ^ (a >> 63) * 0x1b; } return r; }
static D com(D key, D x, const u64 s[12]) {
  u64 m[16];
  for (int q = 0; q < 4; q++) { m[q] = x.w[q]; for (int j = 0; j < 12; j++) m[q] ^= kmul(0x9e3779b97f4a7c15ull * (q + j + 1), s[j]); }
  memcpy(m + 4, s, 96);
  return kh(key, 128, m, 16);
}
static D h2(D key, D a, D b) { u64 m[8]; memcpy(m, a.w, 32); memcpy(m + 4, b.w, 32); return kh(key, 64, m, 8); }
static D k(u64 n) { D r = {{n, 5, 6, 7}}; return r; }
int main(void) {
  const u64 zero[12] = {0}; const char *pn[4] = {"pn0","pn1","pn2","pn3"};
  D kr = h2(kd("pl"), k(7), k(8));
  for (int l = 0; l < 4; l++) kr = h2(kd(pn[l]), kr, k(10 + l));
  u64 m[16] = {1, 1}; memcpy(m + 2, kr.w, 32);
  D pol = kh(kd("pol"), 48, m, 6), ow = com(kd("ow"), h2(kd("ow"), k(1), pol), zero), pk = com(kd("pk"), h2(kd("pk"), ow, k(2)), zero);
  D kcm = kd("cm"), kleaf = kd("leaf"), knf = kd("nf"), nf[258]; u64 seed[258]; int found = 0;
  for (u64 r = 1000; found < 258; r++) {
    D rho = k(r), rcm = k(4), key = {{0}}, sec[3] = {k(1), k(4), k(2)}; u64 x[16];
    m[0] = m[1] = 0; memcpy(m + 2, rho.w, 32); memcpy(m + 6, rcm.w, 32); memcpy(m + 10, pk.w, 32);
    D cm = com(kcm, kh(kcm, 112, m, 14), zero);
    memcpy(m, cm.w, 32); m[4] = m[5] = m[6] = m[7] = 0;
    D lam = kh(kleaf, 64, m, 8);
    memcpy(m, lam.w, 32);
    for (int j = 0; j < 3; j++) { m[4] = j; D p = kh(sec[j], 33, m, 5); for (int i = 0; i < 4; i++) key.w[i] ^= p.w[i]; }
    m[4] = 3; compress(0, 33, 27, key, m, 5, x); compress(1, 33, 27, key, m, 5, x + 8);
    D n = com(knf, lam, x);
    if (n.w[3] >> 49 == 0) { seed[found] = r; nf[found++] = n; }
  }
  printf("import LeafSpec.Blake3LeafSpec\n/-! Written by tools/find_seeds.c. Each entry is a value of rho and the four words of the nullifier that it gives. -/\n"
         "namespace Link.Witness\nopen Leaf\ndef table : List (Nat × Dg) := [\n");
  for (int i = 0; i < 258; i++)
    printf("  (%llu, ⟨0x%016llx#64, 0x%016llx#64, 0x%016llx#64, 0x%016llx#64⟩)%s\n", (unsigned long long)seed[i], (unsigned long long)nf[i].w[0],
      (unsigned long long)nf[i].w[1], (unsigned long long)nf[i].w[2], (unsigned long long)nf[i].w[3], i < 257 ? "," : "]");
  printf("/-- the roots of the 16 subtrees of depth 4 over the output leaves of the first 256 actions -/\ndef subroots : List Dg := [\n");
  for (int i = 0; i < 16; i++) {
    D t[16];
    for (int j = 0; j < 16; j++) {
      m[0] = m[1] = 0; memcpy(m + 2, nf[16*i+j].w, 32); memcpy(m + 6, k(5).w, 32); memcpy(m + 10, k(6).w, 32);
      D cm = com(kcm, kh(kcm, 112, m, 14), zero);
      memcpy(m, cm.w, 32); m[4] = m[5] = m[6] = m[7] = 0;
      t[j] = kh(kleaf, 64, m, 8);
    }
    for (int n = 8; n; n /= 2) for (int j = 0; j < n; j++) t[j] = h2(kd("nt"), t[2*j], t[2*j+1]);
    printf("  ⟨0x%016llx#64, 0x%016llx#64, 0x%016llx#64, 0x%016llx#64⟩%s\n", (unsigned long long)t[0].w[0],
      (unsigned long long)t[0].w[1], (unsigned long long)t[0].w[2], (unsigned long long)t[0].w[3], i < 15 ? "," : "]");
  }
  printf("end Link.Witness\n");
}
