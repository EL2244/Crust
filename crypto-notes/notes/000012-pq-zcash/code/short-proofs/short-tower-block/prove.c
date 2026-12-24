// The prover of the block proof. The layers, the program's rounds and the commitment are those of shared/proof-node;
// this file chooses the live slots, draws the masks and runs the steps in order. One format a process.
#include "interface.h"
#include "blake3.h"
#include "oracle.h"
#include "top.h"
#include "prove.h"
#include <setjmp.h>
#define R(i, n) for (long i = 0; i < (long)(n); i++)
#ifndef CODE_ID
#define CODE_ID "unset"
#endif
u8 *pool_;
int CH, KQ, Gg, Ga[2] = {1}, GnEu, GnU, GLN, GNH, GCL, C0, C1, H0, H1, GNL = 1;
size_t poolz;
extern const u8 *gk_tab;
extern long gk_nt, pc_k0;
extern int Gord, Gpl, Gdup, gk_pos, gk_bound, pc_queries[8];
extern const u32 *ly_ct;
extern V *gk_raw;
extern F *pc_P, pc_key[40];
extern u32 pc_salt_key[8];
extern void (*pc_kap)(F *);
void ly_init(int), ly_trace(V *, const V *), ly_prove(Tr *, Wt *, F *), gk_init(const Pg *),
    gk_top(Tr *, const Pg *, const V *, Wt *, F *);
int eb(Tr *, Wt *, F *, int), gk_wit(const Pg *, V *, const u8 *const *, F *, u8 *);

static const Top *T;
static const Format *f;
static int format;
static V *IN, *RAW;
static Wt w[6];
static F s[8 * 2048], pads[PAD_SLOTS];
static u8 ok[64], *draws;
static long items, record, cells_at, index_at, bounds_at, pads_at; // offsets into the input of a client
static jmp_buf stop;
static const char *stopped;
u8 *prove_input[64];
double prove_ms[8];
Hooks prove_hooks;
long prove_sent;

void top_stop(const char *why) {
  stopped = why;
  longjmp(stop, 1);
}
// The tests on the challenges. The prover stops before it sends a word that a failed test protects.
void top_test(int n, int pass) {
  static const char *const what[] = {"samples are dependent on the low places", "the free product has weight 0",
                                     "ring weights do not span",  "ring pairs or fold weights do not span",
                                     "the eighth coin is 0 or 1", "opened points are dependent on the low places"};
  if (prove_hooks.test) pass = prove_hooks.test(n, pass);
  if (!pass) top_stop(what[n]);
}

void prove_init(const Top *top, int i) {
  T = top;
  f = T->format + (format = i);
  const Pg *P = T->P;
  int h[80];
  f_init();
  Gg = f->g;
  GnEu = C0 = P->C;
  H0 = P->H;
  GnU = units(T, f);
  Gmo = unit_shift(f);
  GLN = f->ln;
  CH = f->chunks;
  long calls = (long)C0 << Gg;
  for (GNH = Gg > 1 ? Gg : 1; calls > 16L << GNH;) GNH++;
  GCL = calls + (1 << GNH) - 1 >> GNH;
  Gpl = Gord = 1;
  Gdup = 0; // equal clients take the same time as distinct ones
  gk_pos = !f->live;
  gk_bound = T->bounded;
  ly_init(1);
  poolz = 0;
  gk_init(P);
  ly_ct = P->ct;
  char shape[128], *p = shape;
  R(l, f->levels) {
    const Level *q = f->level + l;
    pc_queries[l] = q->queries;
    p += sprintf(p, "(%d,%d,%d,%d)", q->fold, l ? log2_up(q->cosets) - 4 : q->cosets, q->query_bits, q->fold_bits);
  }
  pc_init(GLN, f->margin, shape, 1);
  pc_hdr(h);
  if (memcmp(h, &f->margin, 320)) {
    puts("the format does not match the commitment");
    exit(6);
  }
  R(i, 6) w[i].top = calloc(16, GnU);
  items = 1 << T->lb;
  pads_at = P->nin - 16 * PAD_INPUTS;
  bounds_at = pads_at - 2 * items * T->bounded;
  index_at = bounds_at - items;
  cells_at = index_at - 32 * items;
  record = cells_at - items / 8; // items and proof; the live bits follow
  R(k, 1 << Gg) prove_input[k] = calloc(1, P->nin + 64);
  poolz = poolz + 4095 & -4096L;
  pool_ = big(poolz + ((long)(GCL << GNH) + 4) * TS * 64);
  IN = big(INBYTES(GLN));
  gk_raw = RAW = (V *)(pool_ + poolz);
  pc_pool();
  pc_P = big(16L * CH << GLN + 5);
  draws = big(32 + 16 * (KEY_WORDS + PAD_INPUTS + pc_k0) + (5 << 17));
  pc_kap = replay_middle;
}
long prove_record_bytes(void) { return record + 33 * items; }

// ---- the inputs of the clients
typedef struct {
  u32 *slot;
  long mask;
  u64 mix;
} Table;
static Table table_of(const u8 *keys, long n, u64 mix) {
  Table t = {0, 63, mix | 1};
  while (t.mask < 2 * n) t.mask = 2 * t.mask + 1;
  t.slot = calloc(4, t.mask + 1);
  R(i, n) {
    long j = *(u64 *)(keys + 32 * i) * t.mix >> 32 & t.mask;
    while (t.slot[j]) j = j + 1 & t.mask;
    t.slot[j] = i + 1;
  }
  return t;
}
// An index that names the cell's anchor is kept; otherwise the anchor is looked up. 0 if the table lacks it.
static int place_anchor(const Statement *st, const Table *t, const u8 *anchor, u8 *index) {
  const u8 *table = st->list + 32 * st->n;
  u16 j;
  memcpy(&j, index, 2);
  j &= (1 << T->la) - 1;
  if (!memcmp(anchor, table + 32 * (j < anchors(T, st) ? j : 0), 32)) return 1;
  for (long x = *(u64 *)anchor * t->mix >> 32 & t->mask; t->slot[x]; x = x + 1 & t->mask)
    if (!memcmp(anchor, table + 32L * (j = t->slot[x] - 1), 32)) return memcpy(index, &j, 2), 1;
  return 0;
}
// The bound u of a cell and the borrows of u - index. 0 if the index exceeds the bound.
static int place_bound(long na, u32 u, u8 *index, u8 *bits) {
  u16 x, w[2] = {u, 0};
  memcpy(&x, index, 2);
  x &= (1 << T->la) - 1;
  if (x >= na) x = 0;
  for (int k = 1; k < T->la; k++) w[1] |= (x % (1 << k) > u % (1 << k)) << k;
  memcpy(index, &x, 2);
  memcpy(bits, w, 4);
  return x <= u || prove_hooks.force;
}
// One live slot for each listed item. Missing batches repeat the first, with dead slots. Returns the number placed.
static long choose_slots(const Statement *st, const u8 *const *batch, int m, u64 mix) {
  long na = anchors(T, st);
  Table table = table_of(st->list + 32 * st->n, na, mix), list = table_of(st->list, st->n, mix);
  long got = 0;
  R(k, 1 << Gg) {
    const u8 *b = batch[k < m ? k : 0];
    u8 *in = prove_input[k];
    memcpy(in, b, record);
    memset(in + record, 0, items / 8);
    R(i, items / 2) memcpy(in + cells_at + 64 * i, b + record + 66 * i, 64), memcpy(in + index_at + 2 * i, b + record + 66 * i + 64, 2);
    if (k >= m) continue;
    R(i, items) {
      const u8 *item = i & 1 ? in + 32 * i : in + cells_at + 32 * i;
      long at = -1;
      if (!f->live) {
        if (k * items + i < st->n && !memcmp(item, st->list + 32 * (k * items + i), 32)) at = 0;
      } else
        for (long j = *(u64 *)item * list.mix >> 32 & list.mask; list.slot[j] && at < 0; j = j + 1 & list.mask)
          if (~list.slot[j] && !((list.slot[j] - 1 ^ i) & 1) && !memcmp(item, st->list + 32 * (list.slot[j] - 1L), 32)) at = j;
      if (at < 0 || !(i & 1) && !place_anchor(st, &table, item + 32, in + index_at + i)) continue;
      if (T->bounded && !(i & 1) &&
          !place_bound(na, bound(T, st, list.slot[at] - 1 >> 1), in + index_at + i, in + bounds_at + 2 * i))
        continue;
      if (f->live) list.slot[at] = -1;
      in[record + i / 8] |= 1 << i % 8;
      got++;
    }
  }
  if (T->bounded) // a cell that is not live has index and bound 0
    R(k, 1 << Gg)
      for (long i = 0; i < items; i += 2) {
        u8 *in = prove_input[k];
        if (!(in[record + i / 8] >> i % 8 & 1)) memset(in + index_at + i, 0, 2), memset(in + bounds_at + 2 * i, 0, 4);
      }
  free(table.slot);
  free(list.slot);
  return got;
}

// ---- masks: BLAKE3's output stream on (seed, fresh word, digest of all that the attempt reads)
static V *segment(long b) { return INP(IN, b & (1L << GLN - 3) - 1, b >> GLN - 3, 0); }
static void draw_masks(const Secret *k) {
  struct {
    char name[32];
    Secret k;
    u8 digest[32];
  } in = {"pq/proof/top/masks", *k};
  u8 parts[67][32] = {0};
  memcpy(parts[0], g_sid, 32); // circuits, format, salt, list and anchors
  b3(parts[1], 32, CODE_ID, sizeof CODE_ID);
  _Pragma("omp parallel for")
  R(i, 1 << Gg) b3(parts[2 + i], 32, prove_input[i], pads_at);
  b3(in.digest, 32, parts, 32 * (2 + (1 << Gg)));
  long n = 32 + 16 * (KEY_WORDS + PAD_INPUTS + pc_k0) + (5 << 17);
  b3(draws, n, &in, sizeof in);
  if (prove_hooks.masks) prove_hooks.masks(draws);
  const u8 *p = draws;
#define TAKE(to, bytes) memcpy(to, p, bytes), p += bytes
  TAKE(pc_salt_key, 32);
  TAKE(pc_key, 16 * KEY_WORDS);
  R(i, 1 << Gg) memcpy(prove_input[i] + pads_at, p, 16 * PAD_INPUTS);
  const F *x = (const F *)p;
  R(j, PAD_TRIPLES) pads[3 * j] = x[2 * j], pads[3 * j + 1] = x[2 * j + 1], pads[3 * j + 2] = fm(x[2 * j], x[2 * j + 1]);
  memcpy(pads + 3 * PAD_TRIPLES, x + 2 * PAD_TRIPLES, 16 * (PAD_SLOTS - 3 * PAD_TRIPLES));
  p += 16 * PAD_INPUTS;
  R(b, 5) TAKE(segment(b < 4 ? b : GnU - 1L << Gg), 1 << 17);
  TAKE(pc_P, 16 * pc_k0);
  tr_pairs = pads;
  tr_pad[1] = pads + 3 * PAD_TRIPLES;
  tr_pad[2] = pc_P + (256 * (GnU - 1L) << Gg);
}

int prove_began;
long top_prove(const Statement *st, const u8 *salt, const u8 *const *batch, int m, const Secret *k, u8 *proof,
               const char **why) {
  static Tr t;
  static F none[256];
  double t0 = now(), t1;
#define LAP(i) t1 = now(), prove_ms[i] = t1 - t0, t0 = t1
#define REFUSE(x) return *why = x, 0
  int forced = prove_hooks.force;
  prove_began = 0;
  if (m < 1 || m > 1 << Gg || !table_fits(T, st) || st->n > items << Gg) REFUSE("statement");
  u64 mix;
  memcpy(&mix, k->fresh, 8);
  if (choose_slots(st, batch, m, mix) != st->n && !forced) REFUSE("a listed item has no slot");
  if (prove_hooks.inputs) prove_hooks.inputs();
  g_session(T->digest, T->first + format, salt, st->list, st->n, st->nt, g_sid);
  draw_masks(k);
  gk_tab = prove_hooks.table ? prove_hooks.table : st->list + 32 * st->n;
  gk_nt = anchors(T, st);
  if (gk_wit(T->P, IN, (void *)prove_input, none, ok) && !forced) REFUSE("a batch does not verify");
  ly_trace(IN, RAW);
  if (prove_hooks.table_bits) prove_hooks.table_bits(IN);
  LAP(0);
  prove_began = 1;
  memcpy(proof, salt, 32);
  tr_init(&t, proof + 32, MAX_PROOF, 0);
  if (setjmp(stop)) {
    prove_sent = t.n;
    tr_free(&t);
    REFUSE(stopped);
  }
  replay_start(T, format, st, tr_log);
  pc_commit(&t, IN);
  LAP(1);
  F d[16];
  R(i, 16) d[i] = uf(i);
  tr_pub(&t, d, 256);
  tr_pl = 1;
  ly_prove(&t, w + 2, s + 4096);
  LAP(2);
  gk_top(&t, T->P, IN, w, s);
  eb(&t, w, s, 1);
  LAP(3);
  pc_open(&t, IN, w);
  tr_free(&t);
  LAP(4);
  if (!forced && (*why = top_verify(T, format, st, proof, 32 + t.n))) return 0;
  LAP(5);
  return 32 + t.n;
}
