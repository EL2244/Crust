/* The keys, envelope, outputs and scan trials of Section C on ML-KEM, with every oracle as SHAKE256.
 * usage: scan test | scan time [portable]. SET is 512, 768 or 1024. Seeds and nullifiers come from a counter. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "fastpq.h"

#define JOIN(a, n, b) a##n##b
#define NAME(a, n, b) JOIN(a, n, b)
#define KEM(f) NAME(fastpq_mlkem, SET, f)
enum { G = 8, EK = NAME(FASTPQ_MLKEM, SET, _EK), CT = NAME(FASTPQ_MLKEM, SET, _CT), MEMO = 512 };
typedef uint8_t u8;
typedef uint64_t u64;
typedef struct { u8 b[32]; } word;
typedef struct { u8 b[16]; } half;
typedef struct { word pk; half au; } shortform;
typedef struct { u8 b[MEMO]; } text;

typedef struct { u8 ct[CT]; word w; half x; } envelope;
typedef struct { word pk; u8 ver, net, kem; half d; word sg; u8 ek[EK]; half au; } address;
typedef struct { word nf[2], cm[2]; u8 nonce[24], hdr[2][8]; envelope c; shortform out; half tag; text mem; } cell;
typedef struct {
  KEM(_ek) enc[G];
  KEM(_dk) dec[G];
  u8 ek[G][EK];
  word nk, ow, chg, ovk, dk, dt, sd;
} account;
typedef struct { int ok; u64 v; word k; } found;

static unsigned cpu;
static const word did = {{SET / 256}}, zero;

/* One oracle for each tag. Every field has a fixed width for its tag, so the encoding is injective. */
typedef struct { const void *p; size_t n; } field;
static void oracle(void *out, size_t n, const char *tag, const field *f) {
  fastpq_sha3 h;
  u8 head[8] = {0};
  memcpy(head, tag, strlen(tag));
  fastpq_shake256_init(cpu, &h);
  fastpq_sha3_absorb(&h, head, 8);
  for (; f->p; f++) fastpq_sha3_absorb(&h, f->p, f->n);
  fastpq_sha3_squeeze(&h, out, n);
}
#define F(x) {&(x), sizeof(x)}
#define ASK(out, tag, ...) oracle(&(out), sizeof(out), tag, (field[]){__VA_ARGS__, {0, 0}})

static void add(void *a, const void *b, size_t n) { for (size_t i = 0; i < n; i++) ((u8 *)a)[i] ^= ((const u8 *)b)[i]; }
static int same(const void *a, const void *b, size_t n) {
  u8 t = 0;
  for (size_t i = 0; i < n; i++) t |= ((const u8 *)a)[i] ^ ((const u8 *)b)[i];
  return ((unsigned)t - 1) >> 31;
}
static void take(int yes, void *a, const void *b, size_t n) {
  for (size_t i = 0; i < n; i++) ((u8 *)a)[i] ^= -(u8)yes & (((u8 *)a)[i] ^ ((const u8 *)b)[i]);
}

/* Keys below the view seed vs and the policy pol */
static account *keys(word vs, word pol) {
  account *a = aligned_alloc(64, sizeof *a);
  word iv;
  ASK(a->nk, "nk", F(vs), F(pol));
  ASK(a->ow, "ow", F(a->nk), F(pol));
  ASK(iv, "iv", F(vs));
  ASK(a->chg, "chg", F(vs));
  ASK(a->ovk, "ovk", F(vs));
  ASK(a->dk, "dk", F(iv), F(a->ow));
  ASK(a->dt, "dt", F(iv), F(a->ow));
  ASK(a->sd, "kem", F(a->dt), F(did));
  for (u8 y = 0; y < G; y++) {
    u8 seed[64];
    ASK(seed, "key", F(a->sd), F(y));
    KEM(_keygen_prepared)(cpu, a->ek[y], &a->dec[y], seed);
    KEM(_prepare_ek)(cpu, &a->enc[y], a->ek[y]);
  }
  return a;
}
static u8 class_of(const account *a, half d) { u8 y; ASK(y, "cls", F(a->sd), F(d)); return y % G; }
static word tag_of(const account *a, half d) { word sg; ASK(sg, "sg", F(a->dt), F(did), F(d)); return sg; }
static word pk_of(const account *a, half d) {
  word bk, bl, pk;
  ASK(bk, "bk", F(a->dk), F(did), F(d));
  ASK(bl, "bl", F(bk), F(a->ow));
  ASK(pk, "pk", F(a->ow), F(bl));
  return pk;
}
static void seal_address(address *r) {
  word fp;
  oracle(&fp, 32, "au", (field[]){{r, offsetof(address, au)}, {0, 0}});
  memcpy(&r->au, &fp, 16);
}
static address issue(const account *a, half d) {
  address r = {.pk = pk_of(a, d), .ver = 1, .net = 1, .kem = SET / 256, .d = d, .sg = tag_of(a, d)};
  memcpy(r.ek, a->ek[class_of(a, d)], EK);
  seal_address(&r);
  return r;
}

/* The envelope */
static word label(const cell *c, u8 j) { word ad; u8 kind = 0; ASK(ad, "lab", F(kind), F(c->nf[j]), F(c->nonce), F(j)); return ad; }
static word coin(word mu, word ad, half d, word sg) { word t; ASK(t, "coin", F(mu), F(ad), F(d), F(sg)); return t; }
static word wrap(word x, word key, word ad) { word p; ASK(p, "wrap", F(key), F(ad)); add(&x, &p, 32); return x; }
static half mask(half x, word mu, word ad) { half p; ASK(p, "mask", F(mu), F(ad)); add(&x, &p, 16); return x; }
static void enc(envelope *c, const address *to, word mu, word ad) {
  word key, theta = coin(mu, ad, to->d, to->sg);
  if (!KEM(_encaps)(cpu, c->ct, key.b, to->ek, theta.b)) abort();
  c->w = wrap(mu, key, ad);
  c->x = mask(to->d, mu, ad);
}
static int dec(half *d, word *mu, const account *a, const envelope *c, word ad) {
  int any = 0;
  for (int y = G - 1; y >= 0; y--) { /* downward, so that the least passing class is kept */
    word key, key2;
    u8 ct[CT];
    KEM(_decaps_prepared)(key.b, c->ct, &a->dec[y]);
    word m = wrap(c->w, key, ad);
    half e = mask(c->x, m, ad);
    word theta = coin(m, ad, e, tag_of(a, e));
    KEM(_encaps_prepared)(ct, key2.b, &a->enc[y], theta.b);
    int pass = (class_of(a, e) == y) & same(&key, &key2, 32) & same(ct, c->ct, CT);
    take(pass, d, &e, 16), take(pass, mu, &m, 32), any |= pass;
  }
  return any;
}
static void fill(envelope *c, shortform *out, word r, u64 action) {
  struct { u8 seed[64]; word theta, w; half x; shortform out; } s;
  u8 ek[EK], dk[NAME(FASTPQ_MLKEM, SET, _DK)];
  word key;
  ASK(s, "pack", F(r), F(action));
  KEM(_keygen)(cpu, ek, dk, s.seed);
  KEM(_encaps)(cpu, c->ct, key.b, ek, s.theta.b);
  c->w = s.w, c->x = s.x, *out = s.out;
}

/* Outputs */
static word commit(word k, word pk, u64 v, word rho) {
  word rcm, cm;
  ASK(rcm, "rcm", F(k), F(pk), F(v), F(rho));
  ASK(cm, "cm", F(v), F(rho), F(rcm), F(pk));
  return cm;
}
static u64 pad(word k, word cm) { u64 p; ASK(p, "pad", F(k), F(cm)); return p; }
static void note(cell *c, int j, word k, word pk, u64 v) {
  c->cm[j] = commit(k, pk, v, c->nf[j]);
  v ^= pad(k, c->cm[j]);
  memcpy(c->hdr[j], &v, 8);
}
static found open_note(const cell *c, int j, word k, word pk, u64 amt) {
  u64 v;
  memcpy(&v, c->hdr[j], 8);
  v ^= pad(k, c->cm[j]);
  word cm = commit(k, pk, v & ((1ull << 51) - 1), c->nf[j]);
  return (found){(v >> 51 == 0) & same(&cm, &c->cm[j], 32) & (amt <= v), v - amt, k};
}
static half memo_tag(word km, word ad, word cm, const text *t) { half g; ASK(g, "tag", F(km), F(ad), F(cm), F(*t)); return g; }
static void write_memo(cell *c, word k, word ad, const text *t) {
  word km;
  ASK(km, "mem", F(k));
  c->tag = memo_tag(km, ad, c->cm[1], t);
  ASK(c->mem, "str", F(km), F(c->tag));
  add(&c->mem, t, MEMO);
}
static int read_memo(text *t, const cell *c, word k, word ad) {
  word km;
  ASK(km, "mem", F(k));
  ASK(*t, "str", F(km), F(c->tag));
  add(t, &c->mem, MEMO);
  half g = memo_tag(km, ad, c->cm[1], t);
  return same(&g, &c->tag, 16);
}
static void own_keys(word *k, word *pk, const account *a, word ad) {
  word bl;
  ASK(*k, "own", F(a->chg), F(ad));
  ASK(bl, "bl", F(*k), F(a->ow));
  ASK(*pk, "pk", F(a->ow), F(bl));
}
static void own(cell *c, int j, const account *a, u64 v, word r) {
  static const text empty = {{0x80}};
  word k, pk, ad = label(c, j);
  own_keys(&k, &pk, a, ad);
  note(c, j, k, pk, v);
  if (j) fill(&c->c, &c->out, r, 1), write_memo(c, k, ad, &empty);
}
static word seed_mu(const account *a, word ad, shortform adr, word fs) {
  word mu;
  ASK(mu, "mu", F(a->ovk), F(did), F(ad), F(adr), F(fs));
  return mu;
}
static word note_key(word mu, word ad, half d, word pk) { word k; ASK(k, "note", F(mu), F(ad), F(d), F(pk)); return k; }
static shortform record(shortform x, const account *a, word ad, word cm, word fs) {
  shortform p;
  ASK(p, "out", F(a->ovk), F(ad), F(cm), F(fs));
  add(&x, &p, sizeof x);
  return x;
}
static void pay(cell *c, const account *a, const address *to, u64 v, const text *t, word fs) {
  shortform adr = {to->pk, to->au};
  word ad = label(c, 1), mu = seed_mu(a, ad, adr, fs), k = note_key(mu, ad, to->d, to->pk);
  enc(&c->c, to, mu, ad);
  note(c, 1, k, to->pk, v);
  c->out = record(adr, a, ad, c->cm[1], fs);
  write_memo(c, k, ad, t);
}

/* Trials */
static found trial_in(const account *a, const cell *c, word ad) {
  half d = {{0}};
  word mu = zero;
  int ok = dec(&d, &mu, a, &c->c, ad);
  word pk = pk_of(a, d);
  found f = open_note(c, 1, note_key(mu, ad, d, pk), pk, 0);
  f.ok &= ok;
  return f;
}
static found trial_own(const account *a, const cell *c, int j, word ad, u64 amt) {
  word k, pk;
  own_keys(&k, &pk, a, ad);
  return open_note(c, j, k, pk, amt);
}
static found trial_out(const account *a, const cell *c, word ad) {
  shortform adr = record(c->out, a, ad, c->cm[1], zero);
  word mu = seed_mu(a, ad, adr, zero);
  return open_note(c, 1, note_key(mu, ad, mask(c->c.x, mu, ad), adr.pk), adr.pk, 0);
}
/* Bits: In, Out, Own at j = 0, Own at j = 1 */
static int trials(const account *a, const cell *c) {
  word ad0 = label(c, 0), ad1 = label(c, 1);
  return trial_in(a, c, ad1).ok | trial_out(a, c, ad1).ok << 1 | trial_own(a, c, 0, ad0, 1).ok << 2 | trial_own(a, c, 1, ad1, 0).ok << 3;
}

/* Tests and timings */
static void draw(void *p, size_t n) { static u64 i; i++; oracle(p, n, "test", (field[]){F(i), {0, 0}}); }
static word fresh(void) { word w; draw(&w, 32); return w; }
static address fresh_address(const account *a) { half d; draw(&d, 16); return issue(a, d); }
static void start(cell *c, const account *a) {
  draw(c->nf, 64), draw(c->nonce, 24);
  own(c, 0, a, 4, zero);
}
static const text hello = {{'h', 'i', 0x80}};

#ifndef TRIES
#define TRIES 2000
#endif
static int test(const account *a, const account *b, const account *z) {
  enum { N = TRIES, T = 12 };
  const char *name[] = {"payment with a record", "payment without a record", "no payee", "copied beside other nullifiers",
                        "key of one address, rest of another class", "address with a false tag", "one bit of ct or w changed",
                        "one bit of the memo changed", "one bit of x changed", "one of the header's zero bits set",
                        "one bit of the header's value changed", "output 0 below the deduction"};
  int want[][3] = {{6, 1, 0}, {4, 1, 0}, {12, 0, 0}, {0, 0, 0}, {6, 0, 0}, {6, 0, 0}, {6, 0, 0}, {6, 1, 0},
                   {4, 0, 0}, {4, 0, 0}, {4, 0, 0}, {2, 1, 0}}, bad = 0;
  printf("ML-KEM-%d: address %zu, envelope %zu, scan stream %zu, cell %zu bytes\n", SET, sizeof(address), sizeof(envelope),
         offsetof(cell, out), sizeof(cell));
  for (int t = 0; t < T; t++) {
    int right = 0;
    for (int i = 0; i < N; i++) {
      cell c;
      text m;
      address to = fresh_address(b), other = fresh_address(b);
      while (class_of(b, other.d) == class_of(b, to.d)) other = fresh_address(b);
      if (t == 4) memcpy(to.ek, other.ek, EK), seal_address(&to);
      if (t == 5) to.sg = fresh(), seal_address(&to);
      start(&c, a);
      if (t == 2) own(&c, 1, a, 0, fresh());
      else pay(&c, a, &to, 8, &hello, t == 1 ? fresh() : zero);
      if (t == 3) draw(c.nf, 64);
      if (t == 6) ((u8 *)&c.c)[i * 7919 % offsetof(envelope, x)] ^= 1 << i % 8;
      if (t == 7) c.mem.b[i % MEMO] ^= 1;
      if (t == 8) c.c.x.b[i % 16] ^= 1 << i / 16 % 8;
      if (t == 9 || t == 10) { int at = t == 9 ? 51 + i % 13 : i % 51; c.hdr[1][at / 8] ^= 1 << at % 8; }
      if (t == 11) own(&c, 0, a, 0, zero);
      int ok = trials(a, &c) == want[t][0] && trials(b, &c) == want[t][1] && trials(z, &c) == want[t][2];
      if (want[t][1]) {
        found f = trial_in(b, &c, label(&c, 1));
        ok &= f.v == 8 && read_memo(&m, &c, f.k, label(&c, 1)) == (t != 7);
      }
      right += ok;
    }
    printf("  %-44s verdicts as specified %d/%d\n", name[t], right, N);
    bad += N - right;
  }
  return bad != 0;
}

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec * 1e-3; }
static int order(const void *x, const void *y) { return (*(double *)x > *(double *)y) - (*(double *)x < *(double *)y); }
#define TIME(what, body)                                         \
  {                                                              \
    double t[41];                                                \
    for (int r = 0; r < 41; r++) {                               \
      double s = now();                                          \
      for (int i = 0; i < N; i++) body;                          \
      t[r] = (now() - s) / N;                                    \
    }                                                            \
    qsort(t, 41, sizeof *t, order);                              \
    printf("  %-36s %8.1f us\n", what, t[20]);                   \
  }
static int timings(const account *a, const account *b, const account *z, const char *code) {
  enum { N = 128 };
  static cell c[N], e;
  address to = fresh_address(b);
  volatile int sink = 0;
  for (int i = 0; i < N; i++) start(&c[i], a), pay(&c[i], a, &to, 8, &hello, zero);
  printf("ML-KEM-%d, %s code\n", SET, code);
  TIME("four trials, a stranger's cell", sink += trials(z, &c[i]))
  TIME("four trials, the payee's cell", sink += trials(b, &c[i]))
  TIME("In alone", sink += trial_in(z, &c[i], c[i].nf[0]).ok)
  TIME("making a pay output", (e = c[i], pay(&e, a, &to, 8, &hello, zero)))
  TIME("making an own output with Fill", (e = c[i], own(&e, 1, a, 0, c[i].nf[0])))
  TIME("deriving the keys of an account", free(keys(c[i].nf[0], c[i].nf[1])))
  return 0;
}

int main(int argc, char **argv) {
  cpu = fastpq_cpu();
  if (argc > 2) cpu = (cpu & ~255u) | FASTPQ_PORTABLE;
  account *a = keys(fresh(), fresh()), *b = keys(fresh(), fresh()), *z = keys(fresh(), fresh());
  return argc > 1 && argv[1][0] == 't' && argv[1][1] == 'i' ? timings(a, b, z, argc > 2 ? "portable" : "vector") : test(a, b, z);
}
