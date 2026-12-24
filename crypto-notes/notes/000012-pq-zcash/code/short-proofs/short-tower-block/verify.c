// The verifier of the block proof. It follows the rounds in order. A padded value is a public part and a node of a
// tape, which records how the value depends on the pads; one backward pass gives the weight of every pad.
#include "interface.h"
#include "oracle.h"
#include "top.h"
#define R(i, n) for (long i = 0; i < (long)(n); i++)
void tb_pack(int), tb_evalm(int, const u32 *, const F *const *, const u32 *, F *);
int verify_skip = -1;

// ---- small tables
static void eq_top(const F *r, int n, F *o) { // first coin = top bit
  o[0] = F1;
  R(t, n)
    for (long i = (1L << t) - 1; i >= 0; i--) {
      F x = fm(o[i], r[t]);
      o[2 * i] = o[i] ^ x;
      o[2 * i + 1] = x;
    }
}
static void eq_low(const F *r, int n, F *o) { // first coin = low bit
  o[0] = F1;
  R(t, n) {
    long h = 1L << t, i = 0;
    for (V x = _mm512_broadcast_i32x4(r[t]); i + 4 <= h; i += 4) {
      V a = VL(o + i), y = vm(a, x);
      VS(o + i, vx(a, y));
      VS(o + i + h, y);
    }
    for (; i < h; i++) o[i + h] = fm(o[i], r[t]), o[i] ^= o[i + h];
  }
}
static F eq_index(const F *r, int n, long index) { // eq_low at one index
  F x = F1;
  R(i, n) x = fm(x, index >> i & 1 ? r[i] : fx(r[i], F1));
  return index >> n ? F0 : x;
}
static F eq_points(const F *a, const F *b, int n) {
  F x = F1;
  R(i, n) x = fm(x, a[i] ^ b[i] ^ F1);
  return x;
}
static F eq_zero(const F *a, int n) {
  F x = F1;
  R(i, n) x = fm(x, a[i] ^ F1);
  return x;
}
static F dot(const F *a, const F *b, long n) {
  F x = fdot(a, b, n & -4);
  for (long i = n & -4; i < n; i++) x ^= fm(a[i], b[i]);
  return x;
}
static void square_all(F *a, long n) {
  long i = 0;
  for (; i + 4 <= n; i += 4) VS(a + i, vs(VL(a + i)));
  for (; i < n; i++) a[i] = fs(a[i]);
}
static F point(u32 x) { // point number x of the Cantor basis
  F r = WF[x & 65535];
  for (int i = 16; i < 32 && x >> i; i++)
    if (x >> i & 1) r ^= CB[i];
  return r;
}
static F quad(F v, const F *m, F r) { return m[0] ^ fm(r, v ^ m[1] ^ fm(r, m[1])); }

static F symbol_basis[32], byte_symbol[4][256]; // basis of GF(2^32), and its byte tables
static LM plane_word;                           // a word from the 16 bytes that hold it in an upper column

// ---- the state of one check
typedef struct {
  F pub;
  int node; // -1: no pads
} Pv;
typedef struct {
  int to; // a node, or ~pad
  F c;
} Edge;
typedef struct { // what a layer leaves for the end batching
  F rho[40], al, s[2];
  Pv claim;
} Layer;
typedef struct {
  const Top *T;
  const Format *f;
  const Statement *st;
  int g, nt, ni, nu, ub, sp, nv; // nv = ln + 16 variables
  const char *bad;
  // source of words: the proof's bytes, or the prover's log
  const u8 *b;
  long at, len;
  const F *log;
  u64 state[8], sid[4], pending[2 * 1024 + 16];
  int np, step;
  u8 root[MAX_LEVELS][32];
  int roots;
  // tape
  Edge edge[1 << 13];
  int first[1 << 12], nodes, single, pair, row; // next single pad, triple, pad of P
  Pv residual[64];
  int residuals, in_row;
  // values that later steps read
  F key[40], eta[MAX_LEVELS][SAMPLES][40], value[MAX_LEVELS][SAMPLES], slope[MAX_LEVELS][SAMPLES];
  Layer layer[4];
  F c[24], cs[28], lane, delta, draw[40], beta[3], pad_weight[PAD_SLOTS + 8], front, kept[4];
  F rp[8], rho[24], rc[24], sel[4], nk[6], xi[11], sigma[32], gv[48], row_weight[ROW_PADS], folded;
} Run;

static void refuse(Run *r, const char *why) {
  if (!r->bad) r->bad = why;
}
#define CHECK(n, ok, why) \
  if (!(ok) && verify_skip != n) refuse(r, why)

// ---- transcript
static const u8 *take(Run *r, long n) {
  static const u8 zero[64 * COLUMN_WORDS * 16];
  if (r->at + n > r->len) {
    refuse(r, "proof too short");
    return zero;
  }
  r->at += n;
  return r->b + r->at - n;
}
static void absorb_words(Run *r, const void *w, int n) {
  memcpy(r->pending + r->np, w, 16 * n);
  r->np += 2 * n;
}
static void receive(Run *r, F *o, int n) {
  if (r->log) {
    memcpy(o, r->log, 16 * n);
    r->log += n;
    return;
  }
  memcpy(o, take(r, 16 * n), 16 * n);
  absorb_words(r, o, n);
}
static int flush(Run *r) {
  int p = 0;
  for (; r->np - p >= 8; p += 8) g_hash(g_tag(G_ABSORB, 0, 0, 0, 0, r->step++), r->state, r->pending + p, 8, r->state);
  return p;
}
static int depth(const Level *q) { return q->log_coset + log2_up(q->cosets); }
static void receive_root(Run *r) {
  if (r->log) return;
  u64 data[5];
  while (r->np % 8) r->pending[r->np++] = 0;
  flush(r);
  r->np = 0;
  memcpy(data, take(r, 32), 32);
  memcpy(r->root[r->roots], data, 32);
  data[4] = g_tag(G_NODE, r->roots, depth(r->f->level + r->roots), 0, 0, 0);
  r->roots++;
  g_hash(g_tag(G_ROOT, 0, 0, 0, 0, r->step++), r->state, data, 5, r->state);
}
static void draw_raw(Run *r, int bits, F *o, int n) {
  if (r->log) return receive(r, o, n);
  int p = flush(r);
  u64 m[16] = {g_tag(G_COIN, 0, 0, 0, bits, r->step++)}, y[8];
  memcpy(m + 1, r->state, 32);
  memcpy(m + 5, r->pending + p, 8 * (r->np - p));
  r->np = 0;
  memcpy(m + 11, take(r, NONCE_BYTES(bits)), NONCE_BYTES(bits));
  if (g_trace) g_trace(m);
  g_call(m, r->state);
  CHECK(1, !(r->state[6] & (1ULL << bits) - 1), "ground bits");
  memcpy(o, r->state + 4, 16);
  for (int q = 1; q < n; q += 4) {
    m[0] += 1 << 16;
    if (g_trace) g_trace(m);
    g_call(m, y);
    memcpy(o + q, y, 16 * (n - q < 4 ? n - q : 4));
  }
}
static void draw(Run *r, int bits, F *o, int n) { draw_raw(r, bits + r->f->margin, o, n); }
static F coin(Run *r, int bits) {
  F x;
  draw(r, bits, &x, 1);
  return x;
}

// ---- padded values
static Pv constant(F x) { return (Pv){x, -1}; }
static void edge(Run *r, int to, F c) { r->edge[r->first[r->nodes + 1]++] = (Edge){to, c}; }
static int close_node(Run *r) {
  r->nodes++;
  r->first[r->nodes + 1] = r->first[r->nodes];
  return r->nodes - 1;
}
static int next_pad(Run *r) { return r->in_row ? ~(PAD_SLOTS + r->row++) : ~(3 * PAD_TRIPLES + r->single++); }
static Pv receive_padded(Run *r) {
  F m;
  receive(r, &m, 1);
  edge(r, next_pad(r), F1);
  return (Pv){m, close_node(r)};
}
static Pv combine(Run *r, int n, const Pv *x, const F *c) {
  F pub = F0;
  R(i, n) {
    pub ^= fm(x[i].pub, c[i]);
    if (x[i].node >= 0) edge(r, x[i].node, c[i]);
  }
  return (Pv){pub, close_node(r)};
}
static Pv add(Run *r, Pv a, F c, Pv b) { return combine(r, 2, (Pv[]){a, b}, (F[]){F1, c}); } // a + c b
// a round: n padded words m; the new claim is cv v + sum c_i m_i, with weights that the coin gives
static Pv round_claim(Run *r, Pv v, F cv, int n, const F *m, const F *c) {
  F pub = fm(v.pub, cv);
  if (v.node >= 0) edge(r, v.node, cv);
  R(i, n) pub ^= fm(m[i], c[i]), edge(r, next_pad(r), c[i]);
  return (Pv){pub, close_node(r)};
}
static Pv sum_rounds(Run *r, int n, Pv v, F *coins) {
  R(i, n) {
    F m[2];
    receive(r, m, 2);
    F x = coins[i] = coin(r, 1);
    v = round_claim(r, v, x, 2, m, (F[]){F1, x ^ fs(x)});
  }
  return v;
}
static Pv eq_rounds(Run *r, int n, Pv v, const F *at, F *coins) {
  R(i, n) {
    F m[2], c = at[i];
    receive(r, m, 2);
    F x = coins[i] = coin(r, 1);
    v = round_claim(r, v, F1, 2, m, (F[]){c ^ x, c ^ fs(x)});
  }
  return v;
}
static Pv cubic_rounds(Run *r, int n, Pv v, F *coins) {
  R(i, n) {
    F m[3];
    receive(r, m, 3);
    F x = coins[i] = coin(r, 2), y = fs(x);
    v = round_claim(r, v, x, 3, m, (F[]){F1, x ^ y, x ^ fm(x, y)});
  }
  return v;
}
// two factors under the next triple, and their product
static Pv receive_pair(Run *r, Pv *a) {
  F m[2];
  int k = 3 * r->pair++;
  receive(r, m, 2);
  R(i, 2) edge(r, ~(k + i), F1), a[i] = (Pv){m[i], close_node(r)};
  edge(r, ~k, m[1]);
  edge(r, ~(k + 1), m[0]);
  edge(r, ~(k + 2), F1);
  return (Pv){fm(m[0], m[1]), close_node(r)};
}
static void residual(Run *r, int check, Pv x) { r->residual[r->residuals++] = verify_skip == check ? constant(F0) : x; }
// the weights with which x reads the pads numbered from lo to lo + n
static void pad_weights(Run *r, Pv x, int lo, int n, F *w) {
  static __thread F a[1 << 12];
  memset(w, 0, 16 * n);
  memset(a, 0, 16 * r->nodes);
  a[x.node] = F1;
  for (int k = x.node; k >= 0; k--)
    if (!fz(a[k]))
      for (int e = r->first[k]; e < r->first[k + 1]; e++) {
        int to = r->edge[e].to;
        F y = fm(a[k], r->edge[e].c);
        if (to >= 0)
          a[to] ^= y;
        else if ((unsigned)(~to - lo) < n)
          w[~to - lo] ^= y;
      }
}

// ---- step 0: samples of level l, which start at variable g0
static void samples(Run *r, int l, int g0) {
  const Level *q = r->f->level + l;
  int n = r->nv - g0 + !l;
  F o[SAMPLES * 40];
  receive_root(r);
  draw(r, q->fold_bits, o, q->samples * n);
  R(p, q->samples) {
    memcpy(r->eta[l][p] + g0, o + p * n, 16 * n);
    if (!l) r->eta[0][p][15] = WF[p], r->eta[0][p][16] = WF[p >> 1];
  }
  receive(r, r->value[l], q->samples);
  receive(r, r->slope[l], q->samples);
}

// ---- step 1: the four layers of the BLAKE3 calls
// The constants of the calls, one 64-bit mask for each layer, bit position and unit
typedef struct {
  u64 mask[4][128][32];
  u8 same[4][128]; // an earlier position with the same masks, or the position itself
} Constants;
static void fold_constants(const Run *r, int l, const F *unit, const F *pair, F *o) {
  static __thread F sums[8][256];
  const Constants *k = r->T->constants;
  R(b, 8) {
    sums[b][0] = F0;
    R(j, 8)
      R(i, 1 << j) sums[b][(1 << j) + i] = sums[b][i] ^ pair[8 * b + j];
  }
  R(y, 128) {
    if (k->same[l][y] != y) {
      o[y] = o[k->same[l][y]];
      continue;
    }
    F s[32];
    R(t, r->T->P->C) {
      u64 w = k->mask[l][y][t];
      s[t] = F0;
      R(b, 8) s[t] ^= sums[b][w >> 8 * b & 255];
    }
    o[y] = dot(unit, s, r->T->P->C);
  }
}
// values of gate tables of layer L, with vectors a (group 3) and b (group 4)
static F gate_table(const Run *r, const Layer *L, u32 table, const F *a, u32 na, const F *b, u32 nb) {
  F z[64], p[128], al[4] = {F1, L->al, fs(L->al), fm(L->al, fs(L->al))}, o;
  eq_top(L->rho + r->ni + 7, 6, z);
  eq_top(L->rho + r->ni, 7, p);
  tb_evalm(1, &table, (const F *[]){z, 0, p, a, b, al, 0, 0}, (u32[]){64, 1, 128, na, nb, 4, 1, 1}, &o);
  return o;
}
static void layers(Run *r) {
  int ni = r->ni, n = ni + 13;
  F c[40], raw[40], e[128], u[128];
  draw(r, 5, c, n);
  Pv v = constant(F0);
  for (int l = 3; l >= 0; l--) {
    Layer *L = r->layer + l;
    Pv m[3];
    v = eq_rounds(r, n, v, c, raw);
    Pv ab = receive_pair(r, m);
    m[2] = receive_padded(r);
    residual(r, 2, combine(r, 3, (Pv[]){v, ab, m[2]}, (F[]){F1, F1, F1}));
    L->al = coin(r, 2);
    v = combine(r, 3, m, (F[]){L->al, fs(L->al), F1});
    // coins come in the order pair (6), sub (3), unit and client; they are read as sub, unit, client, pair
    R(i, n) L->rho[i] = raw[i < ni ? (i + 6) % ni : i];
    if (!r->log) {
      eq_top(L->rho + 3, r->nt - r->g, u);
      eq_top(L->rho + 3 + r->nt, 6, e);
      F k[128];
      fold_constants(r, l, u, e, k);
      v.pub ^= gate_table(r, L, TNC + l, 0, 1, k, 128);
    }
    Pv next = constant(F0);
    if (l) {
      Pv w = receive_padded(r), x = sum_rounds(r, 13, w, c + ni);
      next = receive_padded(r);
      eq_top(c + ni + 7, 6, e);
      eq_top(c + ni, 7, u);
      residual(r, 3, add(r, x, gate_table(r, L, TNW + l, e, 64, u, 128), next));
      v = add(r, v, F1, w);
    }
    L->s[0] = L->s[1] = F0;
    L->claim = sum_rounds(r, l % 3 ? 0 : 2, v, L->s);
    memcpy(c, raw, 16 * ni);
    v = next;
  }
}

// ---- steps 2 and 3: the list and the anchors
static Pv product_layers(Run *r, int n, int have, F *c, Pv v) {
  R(j, n) {
    Pv m[2];
    v = eq_rounds(r, have + j, v, c, c);
    residual(r, 30, add(r, v, F1, receive_pair(r, m)));
    F t = c[have + j] = coin(r, 0);
    v = combine(r, 2, m, (F[]){t ^ F1, t});
  }
  return v;
}
static F pack(const u8 *item, F delta) {
  F m[2];
  memcpy(m, item, 32);
  return m[0] ^ fm(delta, m[1]);
}
// o[i] = the packed pairs, four at a time
static void pack_all(const u8 *items, long n, F delta, F *o) {
  long i = 0;
  for (V d = _mm512_broadcast_i32x4(delta); i + 4 <= n; i += 4) {
    V a = VL(items + 32 * i), b = VL(items + 32 * i + 64);
    VS(o + i, vx(_mm512_shuffle_i64x2(a, b, 0x88), vm(d, _mm512_shuffle_i64x2(a, b, 0xdd))));
  }
  for (; i < n; i++) o[i] = pack(items + 32 * i, delta);
}
static F list_product(const Run *r, const F *d, long room) {
  long n = r->st->n, i = 0;
  F x = F1, z = fm(d[0], d[2]), y[256], g[4] = {d[0], d[2], d[0], d[2]};
  for (long u = (room - n) / 2; u; u /= 2, z = fs(z))
    if (u & 1) x = fm(x, z);
  const Top *T = r->T;
  F e = d[0] ^ d[2];
  V p[4], gamma = VL(g);
  R(k, 4) p[k] = _mm512_broadcast_i32x4(F1);
  for (; i + 256 <= n; i += 256) {
    pack_all(r->st->list + 32 * i, 256, d[1], y);
    if (T->bounded) R(j, 128) y[2 * j] ^= fm(e, uf(2 * bound(T, r->st, i / 2 + j)));
    R(j, 16)
      R(k, 4) p[k] = vm(p[k], vx(gamma, VL(y + 16 * j + 4 * k)));
  }
  VS(y, vm(vm(p[0], p[1]), vm(p[2], p[3])));
  x = fm(fm(x, fm(y[0], y[1])), fm(y[2], y[3]));
  for (; i < n; i++) {
    F lane = T->bounded && !(i & 1) ? fm(e, uf(2 * bound(T, r->st, i / 2))) : F0;
    x = fm(x, g[i & 1] ^ lane ^ pack(r->st->list + 32 * i, d[1]));
  }
  return x;
}
// multilinear extension at c (first coin = top bit) of n packed pairs, followed by the constant fill
static F extend(const u8 *items, long n, F delta, const F *c, int bits, F fill) {
  int lo = bits < 8 ? bits : 8;
  F e[256], y[256], x = F0, *hi = malloc(16L << bits - lo);
  eq_top(c + bits - lo, lo, e);
  eq_top(c, bits - lo, hi);
  for (long i = 0; i < n; i += 1 << lo) {
    long m = n - i < 1 << lo ? n - i : 1 << lo;
    pack_all(items + 32 * i, m, delta, y);
    R(j, m) y[j] ^= fill;
    x ^= fm(hi[i >> lo], dot(e, y, m));
  }
  free(hi);
  return x ^ fill;
}
static void list_and_anchors(Run *r, Pv *claims) {
  int ln = r->g + r->T->lb, la = r->T->la;
  const Statement *s = r->st;
  F d[32], q[16];
  if (r->f->live) {
    draw(r, ln, d, 3);
    r->delta = d[1];
    r->lane = d[0] ^ d[2];
    claims[0] = product_layers(r, ln, 0, r->c, constant(r->log ? F0 : list_product(r, d, 1L << ln)));
    claims[0].pub ^= d[0] ^ fm(r->c[ln - 1], d[0] ^ d[2]);
  } else {
    draw(r, 5, d, ln + 1);
    memcpy(r->c, d, 16 * ln);
    r->delta = d[ln];
    claims[0] = constant(r->log ? F0 : extend(s->list, s->n, r->delta, r->c, ln, F0));
  }
  claims[1] = receive_padded(r);
  Pv x = sum_rounds(r, la, claims[1], q), w = receive_padded(r);
  const u8 *table = s->list + 32 * s->n;
  residual(r, 32, add(r, x, extend(table, anchors(r->T, s), r->delta, q, la, pack(table, r->delta)), w));
  memcpy(r->cs, r->c, 16 * ln);
  claims[2] = product_layers(r, 4, ln, r->cs, w);
  eq_top(r->cs + ln, 4, d);
  R(t, 15) claims[2].pub ^= t < la ? fm(d[t], q[t] ^ F1) : d[t];
}

// everything up to the draw of step 4
static void front(Run *r) {
  F lag[16];
  Pv claims[3], all[64];
  receive(r, r->key, KEY_WORDS);
  samples(r, 0, 0);
  R(i, 16) lag[i] = uf(i);
  if (!r->log) absorb_words(r, lag, 16);
  layers(r);
  list_and_anchors(r, claims);
  receive(r, r->kept, 4);
  int terms = r->f->live ? 19 + r->g + r->T->lb : 19, n = r->residuals;
  draw(r, log2_up(r->g + (terms > r->sp ? terms : r->sp)), r->draw, r->sp + r->g + 1);
  F p[64], beta = r->draw[r->sp + r->g];
  p[0] = beta;
  R(i, n + 6) p[i + 1] = fm(p[i], beta);
  memcpy(all, r->residual, sizeof(Pv) * n);
  R(l, 4) all[n + l] = r->layer[l].claim;
  R(k, 3) all[n + 4 + k] = claims[k], r->beta[k] = p[n + 4 + k];
  Pv merged = combine(r, n + 7, all, p);
  pad_weights(r, merged, 0, PAD_SLOTS, r->pad_weight);
  // from here on, pads come from the row P
  r->in_row = 1;
  r->residuals = r->nodes = r->first[1] = 0;
  R(l, 4) edge(r, next_pad(r), F1), r->layer[l].claim = all[1 + l] = (Pv){r->kept[l], close_node(r)};
  all[0] = constant(merged.pub);
  p[n - 1] = F1;
  r->residual[63] = combine(r, 5, all, p + n - 1);
}

// ---- step 4: the program
// sum over the constraints of (their weight at nu) (their slots' weight at rho)
static F constraint_weights(const Run *r, const F *nu, const F *rho) {
  const Pg *P = r->T->P;
  int n = r->sp;
  F both[24], same[24], sum = F0;
  R(k, n) both[k] = fm(nu[n - 1 - k], rho[n - 1 - k]), same[k] = nu[n - 1 - k] ^ rho[n - 1 - k] ^ F1;
  R(s, 13) {
    u32 b[2] = {P->cls[s], s ? P->cls[s - 1] : P->ns};
    if (b[0] == b[1]) continue;
    F all = F1, below[2] = {F0, F0};
    for (int k = s; k < n; k++) {
      F zero = same[k] ^ both[k];
      R(j, 2) below[j] = b[j] >> k & 1 ? fx(fm(zero, all), fm(both[k], below[j])) : fm(zero, below[j]);
      if (b[1] >> k + 1) all = fm(all, same[k]);
    }
    sum ^= below[0] ^ (b[1] >> n ? all : below[1]);
  }
  return sum;
}
static Pv program(Run *r) {
  int g = r->g, n = r->sp, lb = r->T->lb;
  const F *rho = r->rho;
  Pv v = cubic_rounds(r, g, r->residual[63], r->rp), m[4];
  v = cubic_rounds(r, n, v, r->rho);
  F ab[2], e[2048];
  receive(r, ab, 2);
  R(i, 4) m[i] = i < 2 ? constant(ab[i]) : receive_padded(r);
  F own = eq_points(r->draw + n, r->rp, g);
  F items = fm(fm(eq_points(r->c, r->rp, g), eq_zero(rho, n - lb - 2)), eq_points(r->c + g, rho + n - lb - 2, lb));
  items = fm(items, fm(rho[n - 1], r->delta ^ F1) ^ F1);
  F xi = fm(own, constraint_weights(r, r->draw, rho)) ^
         fm(items, fm(r->beta[0], rho[n - 2] ^ F1) ^ fm(r->beta[1], rho[n - 2]));
  F bits = fm(fm(eq_points(r->cs, r->rp, g), eq_zero(rho, n - lb - 4)), eq_points(r->cs + g, rho + n - lb - 4, lb + 4));
  u32 first = r->T->P->pad[1];
  eq_top(rho + n - 11, 11, e);
  F pads = dot(e, r->pad_weight, PAD_SLOTS);
  R(i, n - 11) pads = fm(pads, first >> n - 1 - i & 1 ? rho[i] : fx(rho[i], F1));
  F xi2 = fm(r->beta[2], bits) ^ fm(own, pads);
  if (r->T->bounded) { // slot 16 of each cell holds twice its bound
    F at[32] = {0}, y = fm(fm(r->beta[0], r->lane), r->c[g + lb - 1] ^ F1);
    memcpy(at, r->c + g, 16 * (lb - 1));
    at[lb - 1] = F1;
    y = fm(y, fm(eq_points(r->c, r->rp, g), eq_zero(rho, n - lb - 4)));
    xi2 ^= fm(y, eq_points(at, rho + n - lb - 4, lb + 4));
  }
  v.pub ^= fm(xi, fm(ab[0], ab[1]));
  residual(r, 4, combine(r, 3, (Pv[]){v, m[2], m[3]}, (F[]){F1, xi, xi2}));
  draw(r, 1, ab, 2);
  eq_top(ab, 2, r->sel);
  return sum_rounds(r, 10 + r->ub, combine(r, 4, m, r->sel), r->rc);
}

// ---- step 5: end batching and the first seven folds
static F program_table(const Run *r, const F *e5, const F *e6, F *one) {
  const Pg *P = r->T->P;
  int n = r->sp;
  F a[64], b[64], c[256], lanes[64], pair[64], unit[64], sub[8], outer[512], rs = r->rc[9 + r->ub], o;
  eq_top(r->rho + n - 6, 6, a);
  eq_top(r->rho + n - 12, 6, b);
  eq_top(r->rho, n - 12, c);
  R(i, 32) lanes[32 + i] = fm(rs, e5[i]), lanes[i] = lanes[32 + i] ^ e5[i];
  eq_top(r->rc, 6, pair);
  eq_top(r->rc + 6, 3, sub);
  eq_top(r->rc + 9, r->ub, unit);
  R(i, 8 * P->nu - 7) outer[i] = fm(unit[i / 8], sub[i % 8]);
  *one = fm(fm(outer[8 * P->nu - 8], pair[0]), fm(rs ^ F1, fm(e5[0], e6[0])));
  tb_evalm(1, (u32[]){TP}, (const F *[]){a, b, c, e6, lanes, r->sel, pair, outer},
           (u32[]){64, 64, P->ns + 4095 >> 12, 64, 64, 4, 64, 8 * P->nu - 7}, &o);
  return o;
}
static void end_batching(Run *r, Pv first) {
  F p[6] = {F1}, e5[32], e6[64], lanes[128], c[7], one, s[32];
  Pv x[7] = {first, constant(F0)}, a[6];
  p[1] = coin(r, 3);
  R(i, 4) p[i + 2] = fm(p[i + 1], p[1]), x[i + 2] = r->layer[i].claim;
  x[6] = sum_rounds(r, 11, combine(r, 6, x, p), r->xi);
  R(i, 6) x[i] = a[i] = receive_padded(r);
  eq_top(r->xi, 5, e5);
  eq_top(r->xi + 5, 6, e6);
  c[0] = program_table(r, e5, e6, &one);
  x[0].pub ^= one;
  c[1] = F0;
  R(l, 4) {
    const Layer *L = r->layer + l;
    F s4[4] = {F1};
    int k = l % 3 ? 1 : 4;
    if (k > 1) eq_top(L->s, 2, s4);
    R(i, 32 * k) lanes[i] = fm(s4[i / 32], e5[i % 32]);
    c[2 + l] = fm(p[2 + l], gate_table(r, L, TNU + l, e6, 64, lanes, 32 * k));
  }
  c[6] = F1;
  residual(r, 6, combine(r, 7, x, c));
  r->nk[0] = F1;
  r->nk[1] = coin(r, 3);
  R(i, 4) r->nk[i + 2] = fm(r->nk[i + 1], r->nk[1]);
  receive(r, s, 32);
  eq_top((F[]){r->xi[3], r->xi[4], r->xi[8], r->xi[9], r->xi[10]}, 5, e5);
  Pv y = combine(r, 6, a, r->nk);
  y.pub ^= dot(e5, s, 32);
  residual(r, 7, y);
  draw(r, 0, r->sigma, 32);
  F v = F0;
  R(j, 32) v ^= fm(r->sigma[j], dot(s, symbol_basis, 32)), square_all(s, 32);
  r->residual[63] = constant(v);
}
static void move_samples(Run *r, int l, int var, F x, const F *slope) {
  R(p, r->f->level[l].samples) r->value[l][p] ^= fm(x ^ r->eta[l][p][var], slope[p]);
}
// from the draw of step 4 to the draw before the eighth fold
static void middle(Run *r) {
  const Level *q = r->f->level;
  end_batching(r, program(r));
  Pv v = r->residual[63];
  R(i, 7) {
    F m[2];
    receive(r, m, 2);
    if (i) receive(r, r->slope[0], q->samples);
    F x = r->gv[i] = coin(r, q->fold_bits);
    v = round_claim(r, v, x, 2, m, (F[]){F1, x ^ fs(x)});
    move_samples(r, 0, i, x, r->slope[0]);
  }
  F b = coin(r, 2);
  r->residual[3] = v;
  v = combine(r, 4, r->residual, (F[]){b, fs(b), fm(b, fs(b)), F1});
  pad_weights(r, v, PAD_SLOTS, ROW_PADS, r->row_weight);
  r->folded = v.pub;
}

// ---- openings
typedef struct {
  u32 position[MAX_QUERIES];
  F weight[MAX_QUERIES], sample_weight[SAMPLES];
  int from; // first variable that the level leaves unfolded
} Opening;
static int by_value(const void *a, const void *b) { return *(u32 *)a < *(u32 *)b ? -1 : *(u32 *)a > *(u32 *)b; }
// Draws the positions and reads the columns with their paths. column[i] points at the words of query i.
static void open_level(Run *r, int l, int words, Opening *o, const u8 **column) {
  const Level *q = r->f->level + l;
  int n = q->queries, dp = depth(q), m = 0;
  F c[2 * MAX_QUERIES];
  draw_raw(r, q->query_bits, c, n + (n + 3) / 4 + q->samples);
  memcpy(o->weight, c, 16 * n);
  memcpy(o->sample_weight, c + n + (n + 3) / 4, 16 * q->samples);
  for (int g = 10, i = 0; g >= 0; g--) // strata: the binary digits of the count, largest first
    if (n >> g & 1)
      for (u32 j = 0; j < 1 << g; j++, i++) o->position[i] = ((u32 *)(c + n))[i] & (1ULL << dp - g) - 1 | j << dp - g;
  u32 at[MAX_QUERIES], parent[MAX_QUERIES];
  u8 digest[MAX_QUERIES * 32], pairs[MAX_QUERIES * 64];
  memcpy(at, o->position, 4 * n);
  qsort(at, n, 4, by_value);
  R(i, n)
    if (!m || at[m - 1] != at[i]) at[m++] = at[i];
  if (r->at + 16L * words * m > r->len) refuse(r, "proof too short");
  if (r->bad) return;
  const u8 *data = r->b + r->at;
  r->at += 16L * words * m;
  R(i, n) column[i] = data + 16L * words * ((u32 *)bsearch(o->position + i, at, m, 4, by_value) - at);
  g_columns(l, (u8 *)r->sid, m, at, (const u64 *)data, 2 * words, 2 * words, digest);
  R(h, dp) {
    int k = 0;
    for (int i = 0; i < m; i++, k++) {
      int side = at[i] & 1;
      parent[k] = at[i] / 2;
      memcpy(pairs + 64 * k + 32 * side, digest + 32 * i, 32);
      if (!side && i + 1 < m && at[i + 1] == at[i] + 1)
        memcpy(pairs + 64 * k + 32, digest + 32 * ++i, 32);
      else
        memcpy(pairs + 64 * k + 32 * !side, take(r, 32), 32);
    }
    g_nodes(G_NODE, l, h + 1, m = k, parent, pairs, digest);
    memcpy(at, parent, 4 * m);
  }
  CHECK(9, !memcmp(digest, r->root[l], 32), "root");
}
// a coset column of the table, folded by the weights e of the seven folds and the eighth coin z
static F first_column(const Run *r, const u8 *bytes, const F *e, F z) {
  F c[COLUMN_WORDS + 2], y[128];
  memcpy(c, bytes, 16 * COLUMN_WORDS);
  V salt[SALT_WORDS];
  R(k, SALT_WORDS) salt[k] = _mm512_broadcast_i32x4(c[33 + k]);
  R(k, SALT_WORDS) c[32] ^= fm(r->key[32 + k], c[33 + k]);
  for (int j = 0; j < 32; j += 4) {
    V x = VL(c + j);
    R(k, SALT_WORDS) x = vx(x, vm(VL(r->key + j + k), salt[k]));
    VS(c + j, x);
  }
  const u8 *b = (u8 *)c;
  R(k, 128) {
    const u8 *s = b + k / 8 * 32 + k % 8;
    y[k] = byte_symbol[0][s[0]] ^ byte_symbol[1][s[8]] ^ byte_symbol[2][s[16]] ^ byte_symbol[3][s[24]];
  }
  F x = dot(y, e, 128);
  return x ^ fm(z, x ^ c[32]);
}
static F upper_column(const u8 *b, int fold, const F *e) {
  F y[32];
  if (fold != 4) memcpy(y, b, 16 << fold);
  else
    R(k, 16) { // byte 64 t + 4 k + j is byte 4 j + t of the coordinates of word k
      y[k] = F0;
      R(t, 4)
        R(j, 4) y[k] ^= plane_word.t[4 * j + t][b[64 * t + 4 * k + j]];
    }
  return dot(y, e, 1 << fold);
}
static F opening_weight(const Run *r, int l, const Opening *o) {
  const Level *q = r->f->level + l;
  F sum = F0;
  for (int i = 0; i < q->queries; i += 4) {
    F w[4] = {F0, F0, F0, F0}, y[4];
    memcpy(w, o->weight + i, 16 * (q->queries - i < 4 ? q->queries - i : 4));
    V x = VL(w), one = _mm512_broadcast_i32x4(F1);
    for (int j = o->from; j < r->nv; j++) {
      R(k, 4) y[k] = point(o->position[i + k < q->queries ? i + k : i] >> j - o->from);
      x = vm(x, vx(vm(vx(VL(y), one), _mm512_broadcast_i32x4(r->gv[j])), one));
    }
    sum ^= vh(x);
  }
  R(p, q->samples) sum ^= fm(o->sample_weight[p], eq_points(r->gv + o->from, r->eta[l][p] + o->from, r->nv - o->from));
  return sum;
}
// The weight that the six claims put on the folded table: a sum over the 32 conjugates of the ring switch.
static F claim_weight(const Run *r) {
  const Pg *P = r->T->P;
  int g = r->g, C = P->C, H = P->H, shift = unit_shift(r->f), bits = r->f->ln + 1 - g, nb = 2 * C + H;
  const F *p = r->gv + 6;
  F ic[9], unit[1024], own[6][32], at[6][32], sum[6][256], block[6][256], e[64], s4[4];
  int len[6], terms[6];
  R(i, 9) ic[i] = p[i < 3 ? i + 1 : i < 4 ? 0 : i];
  eq_low(p + 9 + g, bits < 8 ? bits : 8, unit);
  if (bits > 8) {
    F x = eq_zero(p + 17 + g, bits - 8);
    R(i, 256) unit[i] = fm(unit[i], x);
  }
  // claim k weighs prod (own^(2^j) + at + 1) * sum (sum^(2^j) * block)
  R(k, 6) {
    if (k == 1) continue;
    const Layer *L = r->layer + (k ? k - 2 : 0);
    const F *client = k ? L->rho + 3 + r->nt - g : r->rp;
    R(i, g) own[k][i] = client[g - 1 - i], at[k][i] = p[9 + i];
    R(i, 9) own[k][g + i] = !k ? r->rc[8 - i] : i < 3 ? L->rho[2 - i] : L->rho[3 + r->nt + 8 - i], at[k][g + i] = ic[i];
    len[k] = g + 9;
    if (!k) {
      eq_top(r->rc + 9, r->ub + 1, sum[0]);
      R(u, nb) block[0][u] = unit[shift + (u < 2 * C ? 4 * (u / 2) + u % 2 : 2 * C + u)];
      terms[0] = nb;
    } else {
      int m = (k - 2) % 3 ? 1 : 4;
      s4[0] = F1;
      if (m > 1) eq_top(L->s, 2, s4);
      eq_top(L->rho + 3, r->nt - g, e);
      R(i, m * C) sum[k][i] = fm(s4[i / C], e[i % C]), block[k][i] = unit[shift + 4 * (i % C) + i / C];
      terms[k] = m * C;
    }
    R(i, terms[k]) sum[k][i] = fm(sum[k][i], r->nk[k]);
  }
  R(i, 7) own[1][i] = r->rc[8 - i], at[1][i] = ic[i];
  len[1] = 7;
  terms[1] = 1;
  sum[1][0] = fm(r->nk[1], fm(r->rc[0], r->rc[1]));
  block[1][0] = fm(eq_index(p + 9, r->f->ln + 1, (long)(units(r->T, r->f) - 1) << g), fm(ic[7], ic[8]));
  F xi[6] = {r->xi[7], r->xi[6], r->xi[5], r->xi[2], r->xi[1], r->xi[0]}, total = F0;
  R(j, 32) {
    F y = F0;
    R(k, 6) {
      y ^= fm(eq_points(own[k], at[k], len[k]), dot(sum[k], block[k], terms[k]));
      square_all(own[k], len[k]);
      square_all(sum[k], terms[k]);
    }
    total ^= fm(fm(r->sigma[j], y), eq_points(xi, r->gv, 6));
    square_all(xi, 6);
  }
  return total;
}
static void back(Run *r) {
  const Format *f = r->f;
  static __thread Opening o[MAX_LEVELS];
  static __thread F last[1024 + 32];
  const u8 *column[MAX_QUERIES];
  F m[2], e[256], x[MAX_QUERIES];
  receive(r, m, 2);
  receive(r, r->slope[0], f->level->samples);
  F z = coin(r, f->level->fold_bits), v = quad(r->folded, m, z);
  move_samples(r, 0, r->nv, z, r->slope[0]);
  int var = 7;
  R(l, f->levels) {
    const Level *q = f->level + l;
    if (l)
      R(i, q->fold) {
        receive(r, m, 2);
        if (i) receive(r, r->slope[l], q->samples);
        F y = r->gv[var] = coin(r, q->fold_bits);
        v = quad(v, m, y);
        move_samples(r, l, var++, y, r->slope[l]);
      }
    if (l + 1 < f->levels)
      samples(r, l + 1, var);
    else
      receive(r, last, f->last);
    o[l].from = var;
    open_level(r, l, l ? 1 << q->fold : COLUMN_WORDS, o + l, column);
    if (r->bad) return;
    eq_low(r->gv + var - (l ? q->fold : 7), l ? q->fold : 7, e);
    R(i, q->queries) x[i] = l ? upper_column(column[i], q->fold, e) : first_column(r, column[i], e, z);
    v ^= dot(x, o[l].weight, q->queries) ^ dot(o[l].sample_weight, r->value[l], q->samples);
  }
  int k = r->nv - var;
  R(i, k) {
    receive(r, m, 2);
    v = quad(v, m, r->gv[var + i] = coin(r, 1));
  }
  F w = fm(z ^ F1, claim_weight(r));
  eq_low(r->gv + 7, 8, e);
  w ^= fm(fm(z, dot(e, r->row_weight, ROW_PADS)),
          eq_index(r->gv + 15, f->ln + 1, (long)(units(r->T, f) - 1) << r->g));
  R(l, f->levels) w ^= opening_weight(r, l, o + l);
  F y = F0;
  int lo = k < 8 ? k : 8;
  eq_low(r->gv + var, lo, e);
  for (long i = 0; i < f->last; i += 1 << lo)
    y ^= fm(eq_index(r->gv + var + lo, k - lo, i >> lo), dot(e, last + i, f->last - i < 1 << lo ? f->last - i : 1 << lo));
  CHECK(10, fe(fm(w, y), v), "last check");
  if (r->at != r->len) refuse(r, "bytes left over");
}

static void start(Run *r, const Top *T, int format, const Statement *s) {
  r->T = T;
  r->f = T->format + format;
  r->st = s;
  r->g = r->f->g;
  r->nt = log2_up(T->P->C) + r->g;
  r->ni = 9 + r->nt;
  r->ub = log2_up(T->P->nu);
  r->sp = T->P->sp;
  r->nv = r->f->ln + 16;
  r->bad = 0;
  r->log = 0;
  r->np = r->step = r->roots = r->nodes = r->single = r->pair = r->row = r->residuals = r->in_row = 0;
  r->first[0] = r->first[1] = 0;
}
static int is_zero(const u8 *item) {
  u64 w[4];
  memcpy(w, item, 32);
  return !(w[0] | w[1] | w[2] | w[3]);
}
const char *top_verify(const Top *T, int format, const Statement *s, const u8 *proof, long bytes) {
  static __thread Run *r;
  if (!r) r = aligned_alloc(64, sizeof *r + 63 & -64);
  if (format < 0 || format >= T->formats || s->n <= 0 || s->n % 2 || !table_fits(T, s)) return "statement";
  if (format != least_format(T, s->n) && verify_skip != 40) return "not the first format with room";
  if (s->n > 1L << T->format[format].g + T->lb) return "statement";
  if (bytes < 32 || bytes >= MAX_PROOF + 32) return "length";
  R(i, s->n)
    if (is_zero(s->list + 32 * i) && verify_skip != 41) return "zero item";
  start(r, T, format, s);
  r->b = proof + 32;
  r->at = 0;
  r->len = bytes - 32;
  g_session(T->digest, T->first + format, proof, s->list, s->n, s->nt, (u8 *)r->sid);
  memcpy(r->state, r->sid, 32);
  front(r);
  if (!r->bad) middle(r);
  if (!r->bad) back(r);
  return r->bad;
}

static Run *replay;
void replay_start(const Top *T, int format, const Statement *s, const F *log) {
  if (!replay) replay = aligned_alloc(64, sizeof *replay + 63 & -64);
  start(replay, T, format, s);
  replay->log = log;
}
void replay_front(F *weights, F *beta_list) {
  front(replay);
  memcpy(weights, replay->pad_weight, 16 * PAD_SLOTS);
  *beta_list = replay->beta[0];
}
void replay_middle(F *weights) {
  middle(replay);
  memcpy(weights, replay->row_weight, 16 * ROW_PADS);
}

void verify_init(Top *T) {
  f_init();
  tb_init();
  F basis[128];
  R(i, 128) {
    F x = CB[i & 7];
    if (i & 8) x = fm(x, CB[8]);
    if (i & 16) x = fm(x, CB[16]);
    basis[i] = fm(x, uf((u128)1 << (i >> 5)));
  }
  memcpy(symbol_basis, basis, sizeof symbol_basis);
  lm_make(&plane_word, basis);
  memcpy(byte_symbol, plane_word.t, sizeof byte_symbol);
  Constants *k = T->constants = calloc(1, sizeof *k);
  const Pg *P = T->P;
  R(l, 4)
    R(y, 128) {
      R(t, P->C)
        R(j, 64)
          k->mask[l][y][t] |=
              (u64)(P->ct[8 * (128 * t + 2 * j + (y >> 5 & 1)) + (y >> 6) * 4 + (y & 3)] >> (y & 28) + l & 1) << j;
      int z = 0;
      while (memcmp(k->mask[l][z], k->mask[l][y], sizeof k->mask[l][y])) z++;
      k->same[l][y] = z;
    }
  if (!tb_prog(TP, P)) {
    puts("the program's table is too large");
    exit(6);
  }
  tb_pack(TP);
}
