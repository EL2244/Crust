// The prover's transcript under G, behind the interface that proof-node's provers call. It pads what it sends, and
// keeps a log of the words sent and the challenges drawn, which the prover replays to learn the weights of its pads.
#include "interface.h"
#include "oracle.h"
#include "top.h"
#ifdef SEAL // a seal keeps the batch's nonce fields, and needs no log
#undef NONCE_BYTES
#define NONCE_BYTES(bits) ((bits) <= 10 ? 2 : (bits) <= 18 ? 3 : 4)
#endif
int tr_gx, tr_ov, Gmo, tr_pl, tr_np[3];
F *tr_pad[3], tr_true[4096], *tr_pairs, tr_log[LOG_WORDS];
int tr_npairs, tr_nlog, tr_skip = -1;
u8 g_sid[32];
double tr_gt, tr_tries;

// for tests: what each entry of the log is, where it starts in the proof, its round, and the word before its pad
u8 tr_kind[LOG_WORDS];
int tr_at[LOG_WORDS], tr_turn[LOG_WORDS], tr_round, tr_cap;
F tr_plain[LOG_WORDS];
long (*tr_nonce)(const u64 *call, int bits, long n, long least);
void (*tr_coins)(int round, F *coins, long n), (*tr_change)(int entry, F *word);

static void note(const F *w, const F *plain, long n, int kind, long at) {
#ifdef SEAL
  return;
#endif
  if (tr_nlog + n > LOG_WORDS) abort();
  memcpy(tr_log + tr_nlog, w, 16 * n);
  memcpy(tr_plain + tr_nlog, plain, 16 * n);
  for (long i = 0; i < n; i++) tr_kind[tr_nlog] = kind, tr_turn[tr_nlog] = tr_round, tr_at[tr_nlog++] = at + 16 * i;
}
void tr_init(Tr *t, u8 *pf, size_t len, int ver) {
  memset(t, 0, sizeof *t);
  t->pf = pf;
  t->len = len;
  t->buf = malloc(1 << 16);
  memcpy(t->st, g_sid, 32);
  tr_pl = tr_np[1] = tr_np[2] = tr_npairs = tr_nlog = tr_round = tr_ov = 0;
}
void tr_free(Tr *t) { free(t->buf); }
void tr_pub(Tr *t, const void *p, size_t n) {
  if (t->nb + n + 64 > 1 << 16) abort();
  memcpy(t->buf + t->nb, p, n);
  t->nb += n;
}
void tr_raw(Tr *t, void *p, size_t n) {
  if (t->n + n > t->len) abort();
  memcpy(t->pf + t->n, p, n);
  t->n += n;
}
static void emit(Tr *t, F *w, const F *plain, long n, int kind) {
  if (tr_change)
    for (long i = 0; i < n; i++) tr_change(tr_nlog + i, w + i);
  note(w, plain, n, kind, t->n);
  tr_raw(t, w, 16 * n);
  tr_pub(t, w, 16 * n);
}
// tr_pl = 0 sends words as they are; 1 and 2 add the next pads of the clients' tables or of the row P
void tr_sendb(Tr *t, void *p, size_t n) {
  F y[1024];
  if (n % 16 || n > sizeof y) abort();
  memcpy(y, p, n);
  if (tr_pl)
    for (int i = 0; i < n / 16; i++) y[i] ^= tr_pad[tr_pl][tr_np[tr_pl]++];
  emit(t, y, p, n / 16, tr_pl);
}
// two factors go under the next triple (pad, pad, product)
void tr_pair(Tr *t, const F *m) {
  F *pad = tr_pairs + 3 * tr_npairs++, y[2] = {m[0] ^ pad[0], m[1] ^ pad[1]};
  emit(t, y, m, 2, LOG_PAIR);
}
// t->rd numbers the calls of the chain
static size_t absorb(Tr *t) {
  size_t p = 0;
  u64 o[8];
  for (; t->nb - p >= 64; p += 64) {
    g_hash(g_tag(G_ABSORB, 0, 0, 0, 0, t->rd++), t->st, t->buf + p, 8, o);
    memcpy(t->st, o, 32);
  }
  return p;
}
void tr_root(Tr *t, const u8 *root, int tree, int depth) {
  u64 data[5], o[8];
  memset(t->buf + t->nb, 0, 64);
  t->nb = t->nb + 63 & -64;
  absorb(t);
  t->nb = 0;
  memcpy(data, root, 32);
  data[4] = g_tag(G_NODE, tree, depth, 0, 0, 0);
  g_hash(g_tag(G_ROOT, 0, 0, 0, 0, t->rd++), t->st, data, 5, o);
  memcpy(t->st, o, 32);
  tr_raw(t, (void *)root, 32);
}
// the least nonce in [from, to) whose ground bits vanish, or -1
static long search(const u64 *m, u64 mask, long from, long to, volatile long *best) {
  V w[16], o;
  for (int i = 0; i < 16; i++) w[i] = _mm512_set1_epi64(m[i]);
  for (long e = from; e < to && e < *best; e += 8) {
    w[11] = _mm512_add_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(e));
    g_wide_grind(w, &o);
    int hit = _mm512_testn_epi64_mask(o, _mm512_set1_epi64(mask));
    if (hit) return e + __builtin_ctz(hit);
  }
  return -1;
}
static long grind(const u64 *m, int bits) {
  long cap = tr_cap ? tr_cap : 1L << 8 * NONCE_BYTES(bits), best = cap;
  u64 mask = (1UL << bits) - 1;
  if (bits < 14) {
    long e = search(m, mask, 0, cap, &best);
    return e;
  }
  for (long from = 0; from < cap && best == cap; from += 64 << 10) {
    _Pragma("omp parallel for schedule(dynamic)")
    for (int c = 0; c < 64; c++) {
      long e = search(m, mask, from + (c << 10), from + (c + 1 << 10), &best);
      if (e >= 0) {
        _Pragma("omp critical(grind)")
        if (e < best) best = e;
      }
    }
  }
  return best < cap ? best : -1;
}
void tr_xof(Tr *t, int g, F *out, size_t n) {
  g += tr_gx;
  size_t p = absorb(t);
  u64 m[16] = {g_tag(G_COIN, 0, 0, 0, g, t->rd++)}, o[8];
  memcpy(m + 1, t->st, 32);
  memcpy(m + 5, t->buf + p, t->nb - p);
  t->nb = 0;
  double t0 = now();
  long nonce = tr_round == tr_skip || tr_coins ? 0 : grind(m, g);
  if (tr_nonce) nonce = tr_nonce(m, g, n, nonce);
  tr_gt += now() - t0;
  if (nonce < 0) top_stop("no nonce fits its field");
  tr_tries += nonce + 1;
  tr_raw(t, &nonce, NONCE_BYTES(g));
  m[11] = nonce;
  if (g_trace) g_trace(m);
  g_call(m, o);
  memcpy(t->st, o, 32);
  memcpy(out, o + 4, 16);
  for (size_t q = 1; q < n; q += 4) {
    m[0] += 1 << 16;
    if (g_trace) g_trace(m);
    g_call(m, o);
    memcpy(out + q, o, 16 * (n - q < 4 ? n - q : 4));
  }
  if (tr_coins) tr_coins(tr_round, out, n);
  note(out, out, n, LOG_COIN, t->n);
  tr_round++;
}
