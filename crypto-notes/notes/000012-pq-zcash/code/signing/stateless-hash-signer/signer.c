// The signer and verifier of Section 2, for test keys only.
//   signer sign N            signs under N test keys and verifies
//   signer flips             changes every bit of one signature in turn
//   signer vector SEED MSG [LEDGER]   prints the public key and the signature, in hex
//   signer verify VK MSG SIG prints 1 or 0
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t W; typedef uint32_t U; typedef uint8_t B;

// BLAKE3, for inputs of one chunk
static const U IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
static const int PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
enum { START = 1, END = 2, ROOT = 8, KEYED = 16 };
static long calls, evals;
static U ror(U x, int n) { return x >> n | x << (32 - n); }
static void g(U *s, int a, int b, int c, int d, U x, U y) {
  s[a] += s[b] + x; s[d] = ror(s[d] ^ s[a], 16); s[c] += s[d]; s[b] = ror(s[b] ^ s[c], 12);
  s[a] += s[b] + y; s[d] = ror(s[d] ^ s[a], 8);  s[c] += s[d]; s[b] = ror(s[b] ^ s[c], 7);
}
static void compress(const U *cv, const B *block, W t, U len, U flags, U *out) {
  U m[16], s[16], q[16];
  memcpy(m, block, 64); memcpy(s, cv, 32); memcpy(s + 8, IV, 16);
  s[12] = t; s[13] = t >> 32; s[14] = len; s[15] = flags; calls++;
  for (int r = 0; r < 7; r++) {
    for (int i = 0; i < 4; i++) g(s, i, 4 + i, 8 + i, 12 + i, m[2 * i], m[2 * i + 1]);
    for (int i = 0; i < 4; i++) g(s, i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, m[8 + 2 * i], m[9 + 2 * i]);
    for (int i = 0; i < 16; i++) q[i] = m[PERM[i]];
    memcpy(m, q, 64);
  }
  for (int i = 0; i < 8; i++) { out[i] = s[i] ^ s[i + 8]; out[i + 8] = s[i + 8] ^ cv[i]; }
}
// Absorbs len bytes into the chaining value cv0, and writes n bytes of output. start is START if no block came before.
static void blake3(const U *cv0, U start, U mode, const B *in, int len, B *out, int n) {
  U cv[8], o[16]; B last[64] = {0};
  memcpy(cv, cv0, 32);
  for (; len > 64; in += 64, len -= 64, start = 0) { compress(cv, in, 0, 64, mode | start, o); memcpy(cv, o, 32); }
  memcpy(last, in, len);
  for (W t = 0; n > 0; t++, out += 64, n -= 64) { compress(cv, last, t, len, mode | start | END | ROOT, o); memcpy(out, o, n < 64 ? n : 64); }
}

// Parameters, and the functions H and Lambda
enum { V = 64, D = 71, A = 8, T = 1 << A, K = 23, L = 12, WINDOW = 15, SPLIT = 59, BYTES = 64 + K * 16 * (1 + A) + L * (4 + 16 * V) + 16 * 64 };
static const int HEIGHT[L] = {4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5};
static int base[D]; static B id[32];
static void make_id(const char *chain) {
  B t[70 + D] = "pq-sig128", p[6] = {V, WINDOW, D, A, K, L};
  memcpy(t + 16, chain, 32); memcpy(t + 48, p, 6);
  for (int l = 0; l < L; l++) t[54 + l] = HEIGHT[l];
  for (int j = 0; j < D; j++) { int b = V * (2 * j + 1) / (2 * D) - 7; t[70 + j] = base[j] = b < 0 ? 0 : b > V - WINDOW ? V - WINDOW : b; }
  blake3(IV, START, 0, t, sizeof t, id, 32);
}
typedef struct { U cv[8]; } Prefix;  // the state after the block P | id
static void prefix(Prefix *h, const void *P) { B b[64]; U o[16]; memcpy(b, P, 32); memcpy(b + 32, id, 32); compress(IV, b, 0, 64, START, o); memcpy(h->cv, o, 32); }
static void H(const Prefix *h, const W *w, int words, void *out, int bytes) { evals++; blake3(h->cv, 0, 0, (const B *)w, 8 * words, out, bytes); }
static void Lambda(const void *key, const W *w, int words, void *out, int bytes) {
  W x[9] = {0}; memcpy(x, w, 8 * words); x[8] = 1; blake3(key, START, KEYED, (const B *)x, 72, out, bytes);
}
static W ad(W s, W l, W r) { return s + 16 * l + (r << 14); }
typedef struct { W w[2]; } Val;
static Val Th(const Prefix *h, W first, W second, const void *msg, int words) {
  W w[120] = {first, second}; Val v; memcpy(w + 2, msg, 8 * words); H(h, w, 2 + words, &v, 16); return v;
}
static Val step(const Prefix *h, W alpha, int l, int p, int i, Val x) { W m[3] = {x.w[0], x.w[1], (W)1 << i}; return Th(h, alpha, ad(1, l, p), m, 3); }
static Val leaf(const Prefix *h, W alpha, int l, const Val *ends) {
  Val m[1 + V - SPLIT] = {Th(h, alpha, ad(2, l, 0), ends, 2 * SPLIT)};
  memcpy(m + 1, ends + SPLIT, 16 * (V - SPLIT));
  return Th(h, alpha, ad(2, l, 1), m, 2 * (1 + V - SPLIT));
}
static Val digest(const Prefix *h, W alpha, int l, Val root, W counter) { W m[3] = {root.w[0], root.w[1], counter}; return Th(h, alpha, ad(4, l, 0), m, 3); }
static int digits(Val y, int *a) { int s = 0; for (int i = 0; i < V; i++) s += a[i] = (y.w[0] >> i & 1) + 2 * (y.w[1] >> i & 1); return s == D; }
static int windowed(const int *a) {
  for (int i = 0, s = 0; i < V; i++) { s += a[i]; if (a[i] && (i < base[s - 1] || i >= base[s - 1] + WINDOW)) return 0; }
  return 1;
}
static int below(int l) { int s = 0; while (++l < L) s += HEIGHT[l]; return s; }
static void top(const Prefix *h, const Val *children, W *vk) { W w[6] = {0, ad(3, 0, HEIGHT[0])}; memcpy(w + 2, children, 32); H(h, w, 6, vk, 32); }
static void message_digest(const Prefix *h, const void *R, const W *vk, const W *m, W *delta) {
  W w[14] = {0, 8}; memcpy(w + 2, R, 32); memcpy(w + 6, vk, 32); memcpy(w + 10, m, 32); H(h, w, 14, delta, 32);
}

// Keys
typedef struct { W k1[4], k2[4], P[4], vk[4]; Prefix h; } Key;
static void starts(const Key *k, W alpha, int l, Val *x) { W w[2] = {alpha, ad(9, l, 0)}; Lambda(k->k1, w, 2, x, 16 * V); }
// The tree of layer l that holds key alpha. Writes the path of alpha, and leaves the two children of the root in t.
static void tree(const Key *k, int l, W alpha, B *path, Val *t) {
  int h = HEIGHT[l], pos = alpha & ((1 << h) - 1); W first = alpha - pos;
  for (int j = 0; j < 1 << h; j++) {
    Val x[V]; starts(k, first + j, l, x);
    for (int i = 0; i < V; i++) for (int p = 2; p >= 0; p--) x[i] = step(&k->h, first + j, l, p, i, x[i]);
    t[j] = leaf(&k->h, first + j, l, x);
  }
  for (int j = 0;; j++, pos >>= 1) {
    if (path) memcpy(path + 16 * j, t + (pos ^ 1), 16);
    if (j == h - 1) return;
    for (int c = 0; c < 1 << (h - j - 1); c++) t[c] = Th(&k->h, (first >> (j + 1)) + c, ad(3, l, j + 1), t + 2 * c, 4);
  }
}
static void keygen(Key *k, const W *seed) {
  W w[8] = {0, ad(11, 0, 0)}; Val t[64];
  memcpy(w + 4, id, 32); Lambda(seed, w, 8, k->k1, 64);
  w[1] = ad(11, 0, 1); Lambda(seed, w, 8, k->P, 32);
  prefix(&k->h, k->P); tree(k, 0, 0, 0, t); top(&k->h, t, k->vk);
}

static long max_counter;
static int sign(const Key *k, const W *m, B *out) {
  W w[8] = {0, 12}, R[4], delta[4]; Val roots[K], t[T], root;
  memcpy(w + 4, m, 32); Lambda(k->k2, w, 8, R, 32); message_digest(&k->h, R, k->vk, m, delta);
  memcpy(out, k->P, 32); memcpy(out + 32, R, 32); out += 64;
  W I = delta[0]; const B *J = (const B *)(delta + 1);
  for (int i = 0; i < K; i++) {
    W q[2] = {I, ad(10, 0, 512 * i)}; Lambda(k->k1, q, 2, t, 16 * T);
    memcpy(out, t + J[i], 16); out += 16;
    for (int j = 0; j < T; j++) t[j] = Th(&k->h, I, ad(5, 0, 512 * i + j), t + j, 2);
    for (int j = 0; j < A; j++, out += 16) {
      memcpy(out, t + ((J[i] >> j) ^ 1), 16);
      for (int c = 0; c < T >> (j + 1); c++) t[c] = Th(&k->h, I, ad(6, j + 1, 512 * i + c), t + 2 * c, 4);
    }
    roots[i] = t[0];
  }
  root = Th(&k->h, I, ad(7, 0, 0), roots, 2 * K);
  for (int l = L - 1; l >= 0; l--) {
    W alpha = I >> below(l); int a[V]; U c = 0; Val x[V];
    while (!digits(digest(&k->h, alpha, l, root, c), a) || !windowed(a)) if (++c >> 24) return 0;
    if (c > max_counter) max_counter = c;
    memcpy(out, &c, 4); out += 4;
    starts(k, alpha, l, x);
    for (int i = 0; i < V; i++, out += 16) { for (int p = 2; p >= a[i]; p--) x[i] = step(&k->h, alpha, l, p, i, x[i]); memcpy(out, x + i, 16); }
    tree(k, l, alpha, out, t); out += 16 * HEIGHT[l];
    if (l) root = Th(&k->h, alpha >> HEIGHT[l], ad(3, l, HEIGHT[l]), t, 4);
  }
  return 1;
}

static void climb(Val x, const B *sibling, int right, Val *pair) { pair[right] = x; memcpy(pair + !right, sibling, 16); }
static int verify(const W *vk, const W *m, const B *s) {
  Prefix h; W delta[4], last[4]; Val roots[K], x[V], pair[2], v;
  prefix(&h, s); message_digest(&h, s + 32, vk, m, delta); s += 64;
  W I = delta[0]; const B *J = (const B *)(delta + 1);
  for (int i = 0; i < K; i++) {
    v = Th(&h, I, ad(5, 0, 512 * i + J[i]), s, 2); s += 16;
    for (int j = 0; j < A; j++, s += 16) { climb(v, s, J[i] >> j & 1, pair); v = Th(&h, I, ad(6, j + 1, 512 * i + (J[i] >> (j + 1))), pair, 4); }
    roots[i] = v;
  }
  v = Th(&h, I, ad(7, 0, 0), roots, 2 * K);
  for (int l = L - 1; l >= 0; l--) {
    W alpha = I >> below(l); int a[V]; U c;
    memcpy(&c, s, 4); s += 4;
    if (!digits(digest(&h, alpha, l, v, c), a)) return 0;
    for (int i = 0; i < V; i++, s += 16) { memcpy(x + i, s, 16); for (int p = a[i] - 1; p >= 0; p--) x[i] = step(&h, alpha, l, p, i, x[i]); }
    v = leaf(&h, alpha, l, x);
    for (int j = 0; j < HEIGHT[l]; j++, s += 16) {
      climb(v, s, alpha >> j & 1, pair);
      if (l || j < HEIGHT[l] - 1) v = Th(&h, alpha >> (j + 1), ad(3, l, j + 1), pair, 4);
    }
  }
  top(&h, pair, last);
  return !memcmp(last, vk, 32);
}

static void unhex(const char *s, void *out, int n) { for (int i = 0; i < n; i++) sscanf(s + 2 * i, "%2hhx", (B *)out + i); }
static void hex(const void *p, int n) { for (int i = 0; i < n; i++) printf("%02x", ((const B *)p)[i]); puts(""); }
int main(int argc, char **argv) {
  static B s[BYTES]; Key k; W x[8] = {0};
  make_id("test chain                      ");
  if (argc > 2 && !strcmp(argv[1], "sign")) {
    int n = atoi(argv[2]), ok = 0; long total = 0;
    for (W i = 0; i < n; i++) {
      W test_key[4] = {6}; Lambda(test_key, &i, 1, x, 64); keygen(&k, x);
      calls = 0; int r = sign(&k, x + 4, s); total += calls;
      calls = evals = 0; ok += r && verify(k.vk, x + 4, s);
      if (!i) printf("bytes %d, calls to verify %ld, evaluations %ld\n", BYTES, calls, evals);
    }
    printf("accepted %d of %d; mean calls to sign %ld; largest counter %ld\n", ok, n, total / n, max_counter);
  } else if (argc > 1 && !strcmp(argv[1], "flips")) {
    W seed[4] = {1, 2, 3, 4}; long bad = 0;
    keygen(&k, seed); sign(&k, x, s); printf("signature accepted %d\n", verify(k.vk, x, s));
    for (int i = 0; i < 8 * BYTES; i++) { s[i / 8] ^= 1 << i % 8; bad += verify(k.vk, x, s); s[i / 8] ^= 1 << i % 8; }
    printf("bit flips in the signature accepted %ld of %d\n", bad, 8 * BYTES);
    bad = 0;
    for (int i = 0; i < 256; i++) { x[i / 64] ^= (W)1 << i % 64; bad += verify(k.vk, x, s); x[i / 64] ^= (W)1 << i % 64; }
    for (int i = 0; i < 256; i++) { k.vk[i / 64] ^= (W)1 << i % 64; bad += verify(k.vk, x, s); k.vk[i / 64] ^= (W)1 << i % 64; }
    printf("bit flips in the message or key accepted %ld of 512\n", bad);
  } else if (argc > 3 && !strcmp(argv[1], "vector")) {
    if (argc > 4) { unhex(argv[4], x, 32); make_id((char *)x); }
    unhex(argv[2], x, 32); unhex(argv[3], x + 4, 32); keygen(&k, x);
    if (!sign(&k, x + 4, s)) return 1;
    hex(k.vk, 32); hex(s, BYTES);
  } else if (argc > 4 && !strcmp(argv[1], "verify")) {
    unhex(argv[2], x, 32); unhex(argv[3], x + 4, 32); unhex(argv[4], s, BYTES);
    printf("%d\n", strlen(argv[4]) == 2 * BYTES && verify(x, x + 4, s));
  } else return 1;
  return 0;
}
