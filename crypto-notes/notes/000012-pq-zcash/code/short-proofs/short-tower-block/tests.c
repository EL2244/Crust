// tests cheats|bounds|other|long|masks|stops|trace CIRCUIT STATEMENT DIR BATCH..
//   cheats  byte flips, changed statements, cheating provers and controls; every proof is written to DIR, with a queue
//           of lines for Lean's verifier and the verdicts
//   bounds  for a program with bounds on anchors: changed bounds, and indices above them
//   other   CIRCUIT lacks the ties of the cells, and OTHER names the true file
//   long    the clients' program on a batch, with files for Lean's checks of both forms
//   masks   at fixed challenges: which words move when one mask is flipped, and the assumptions (P2) to (P4)
//   stops   challenges that fail a test: the prover stops before the word that the test protects
//   trace   the calls of G in proving and checking: no tag repeats, every challenge is ground
#include "interface.h"
#include "oracle.h"
#include "top.h"
#include "prove.h"
#include <math.h>
#define R(i, n) for (long i = 0; i < (long)(n); i++)
u8 *read_file(const char *, long *);
void write_file(const char *, const void *, long);
int read_statement(const char *, Statement *, u8 *);
extern int gk_dl, gk_lc, gk_ly, gk_ch;
extern F (*gk_pi)(const F *);
extern F *pc_P;
extern long pc_k0;

static Top T;
static const Format *f;
static int format, m;
static Statement st;
static u8 salt[32], *batch[64], proof[MAX_PROOF + 64];
static const char *dir;
static long items, record;
static u64 seed = 1;
static u64 rnd(void) {
  u64 o[8];
  g_hash(15, 0, &seed, 1, o);
  seed++;
  return o[0];
}
static long prove(const Statement *s, const char **why) {
  static const char *w;
  Secret k = {{1}, {2}};
  return top_prove(s, salt, (const u8 *const *)batch, m, &k, proof, why ? why : &w);
}
static void reset(void) {
  memset(&prove_hooks, 0, sizeof prove_hooks);
  gk_pi = 0, gk_lc = -1, gk_ly = gk_ch = gk_dl = 0;
  tr_skip = verify_skip = -1, tr_cap = 0, tr_coins = 0, tr_change = 0, pc_watch = 0;
}
static Statement copy(long extra) {
  u8 *l = calloc(1, 32 * (st.n + st.nt + extra));
  memcpy(l, st.list, 32 * (st.n + st.nt));
  return (Statement){l, st.n, st.nt};
}

// ---- cheats
static FILE *queue, *verdicts;
static int samples;
static int judge(const Statement *s, int fm, long n) {
  int ok = !top_verify(&T, fm, s, proof, n);
  if (verify_skip < 0) {
    char a[1024], b[1024];
    sprintf(a, "%s/%d.list", dir, samples);
    sprintf(b, "%s/%d.proof", dir, samples++);
    write_file(a, s->list, 32 * (s->n + s->nt));
    write_file(b, proof, n);
    fprintf(queue, "top %d %ld %s %s\n", T.first + fm, s->nt, a, b);
    fprintf(verdicts, "top %d %ld %s %s: %s\n", T.first + fm, s->nt, a, b, ok ? "true" : "false");
  }
  return ok;
}
static const Statement *claimed;
static F pack(const u8 *p, F d) {
  F x[2];
  memcpy(x, p, 32);
  return x[0] ^ fm(d, x[1]);
}
// the value from which the verifier starts the list's claim
static F start_value(const F *c) {
  long N = items << f->g;
  int ln = f->g + T.lb;
  F x = f->live ? F1 : F0;
  R(i, N) {
    F y = i < claimed->n ? pack(claimed->list + 32 * i, c[f->live ? 1 : ln]) : F0;
    if (f->live) {
      if (T.bounded && i < claimed->n && !(i & 1)) y ^= fm(c[0] ^ c[2], uf(2 * bound(&T, claimed, i / 2)));
      x = fm(x, y ^ c[2 * (i & 1)]);
      continue;
    }
    R(j, ln) y = fm(y, i >> ln - 1 - j & 1 ? c[j] : fx(c[j], F1));
    x ^= y;
  }
  return x;
}
static long slot(int live, int odd) { // a slot of client 0 with this live bit and parity
  for (long i = rnd() % items, k = 0; k < items; k++, i = (i + 1) % items)
    if ((prove_input[0][record + i / 8] >> i % 8 & 1) == live && i % 2 == odd) return i;
  return -1;
}
static int how;
static void flip_live(void) {
  long i = slot(how & 1, how >> 1 & 1);
  if (i < 0) i = slot(1, how >> 1 & 1);
  prove_input[0][record + i / 8] ^= 1 << i % 8;
}
static void flip_index(void) { prove_input[0][record + items / 8 + 32 * items + slot(1, 0)] ^= 1; }
static void all_honest_bits(void) { // the slots that the true list makes live
  static u8 *bits;
  if (!bits) bits = malloc(64 * items / 8);
  R(k, 1 << f->g)
    if (how) memcpy(prove_input[k] + record, bits + k * items / 8, items / 8);
    else memcpy(bits + k * items / 8, prove_input[k] + record, items / 8);
  static u8 *places; // with bounds, also their indices, bounds and borrows
  long at = record + items / 8 + 32 * items;
  if (!places) places = malloc(64 * 3 * items);
  if (T.bounded)
    R(k, 1 << f->g)
      if (how) memcpy(prove_input[k] + at, places + 3 * k * items, 3 * items);
      else memcpy(places + 3 * k * items, prove_input[k] + at, 3 * items);
}
static long unit_bit;
static void flip_table_bit(V *IN) { ((u8 *)BLK(IN, unit_bit >> 20, 0))[unit_bit >> 3 & 131071] ^= 1 << (unit_bit & 7); }
static int entry;
static void change_word(int e, F *w) {
  if (e == entry) *w ^= uf(rnd() | 1);
}
static void report(const char *what, int accepted, int runs) { printf("%s: accepted %d of %d\n", what, accepted, runs), fflush(stdout); }
#define FORCE(s) (prove_hooks.force = 1, claimed = s, gk_pi = start_value, prove(s, 0))

static void cheats(void) {
  char s[1024];
  sprintf(s, "%s/queue", dir), queue = fopen(s, "w");
  sprintf(s, "%s/verdicts", dir), verdicts = fopen(s, "w");
  prove_hooks.inputs = all_honest_bits;
  long n = prove(&st, 0), live_words = tr_nlog, rounds = tr_round;
  reset();
  report("honest", judge(&st, format, n), 1);
  int a = 0, runs = 2000;
  R(i, runs) {
    long at = i < 64 ? i : rnd() % (n - 2); // not the last nonce: no message follows it, so any nonce that is ground passes
    int bit = 1 << rnd() % 8;
    proof[at] ^= bit;
    a += i % 100 ? !top_verify(&T, format, &st, proof, n) : judge(&st, format, n);
    proof[at] ^= bit;
  }
  report("one bit of the proof flipped", a, runs);
  report("proof cut or extended", judge(&st, format, n - 1) + judge(&st, format, n + 1) + judge(&st, format, n - 32), 3);
  a = 0;
  R(k, 8) {
    Statement x = copy(2);
    u8 *l = (u8 *)x.list, t[64];
    if (k == 0) l[32 * (rnd() % st.n)] ^= 1;
    if (k == 1) l[32 * (st.n + rnd() % st.nt)] ^= 1;
    if (k == 2) memcpy(t, l, 32), memcpy(l, l + 64, 32), memcpy(l + 64, t, 32);
    if (k == 3) memcpy(t, l, 32), memcpy(l, l + 32, 32), memcpy(l + 32, t, 32);
    if (k == 4) memmove(l + 32 * (x.n - 2), l + 32 * x.n, 32 * x.nt), x.n -= 2;
    if (k == 5) x.nt--;
    if (k == 6) memcpy(l + 32 * (x.n + x.nt++), l + 32 * x.n, 32); // one more copy of the filler
    if (k == 7) x.n -= 2, x.nt += 2;
    a += judge(&x, format, n);
    free(l);
  }
  report("list or anchors changed, permuted, cut or extended, same proof", a, 8);
  report("another format named", judge(&st, (format + 1) % T.formats, n), 1);

  // lc: the product is solved for up to this layer; ch: the last value of the program's rounds is solved for
  static const int lc[4] = {-1, 0, 5, 99};
  const char *name[] = {"item that no batch holds", "V and S items of a group swapped", "zero item for a dead slot"};
  R(k, 3) {
    a = 0;
    R(v, 8) {
      Statement x = copy(0);
      u8 *l = (u8 *)x.list, t[32];
      long i = rnd() % st.n;
      if (k == 0) l[32 * i] ^= 1;
      if (k == 1) i &= -2, memcpy(t, l + 32 * i, 32), memcpy(l + 32 * i, l + 32 * i + 32, 32), memcpy(l + 32 * i + 32, t, 32);
      if (k == 2) memset(l + 32 * i, 0, 32);
      how = 1;
      if (k < 2) prove_hooks.inputs = all_honest_bits;
      gk_lc = lc[v & 3], gk_ch = v >> 2;
      n = FORCE(&x);
      reset();
      a += judge(&x, format, n);
      free(l);
    }
    report(name[k], a, 8);
  }
  a = 0;
  R(v, 8) how = v & 3, prove_hooks.inputs = flip_live, gk_lc = lc[v & 3], gk_ch = v >> 2, n = FORCE(&st), reset(), a += judge(&st, format, n);
  report("live bit flipped", a, 8);
  a = 0;
  R(v, 8) prove_hooks.inputs = flip_index, gk_ly = v & 3, gk_ch = v >> 2, n = FORCE(&st), reset(), a += judge(&st, format, n);
  report("index names another anchor", a, 8);
  R(k, 2) {
    a = 0;
    R(v, 8) {
      Statement x = copy(0);
      u16 j;
      memcpy(&j, batch[0] + record + 33 * slot(1, 0) + 64, 2);
      ((u8 *)x.list)[32 * (st.n + (j & (1 << T.la) - 1))] ^= 1;
      how = 1, prove_hooks.inputs = all_honest_bits;
      if (k) prove_hooks.table = st.list + 32 * st.n;
      gk_ly = v & 3, gk_ch = v >> 2;
      n = FORCE(&x);
      reset();
      a += judge(&x, format, n);
      free((u8 *)x.list);
    }
    report(k ? "used anchor missing from the table, prover keeps the old table" : "used anchor missing from the table", a, 8);
  }
  a = runs = 0;
  R(v, 8) { // a byte of a batch's proof (of a dead cell, in the toy program): forced through
    long at = record > 32 * items ? 32 * items + rnd() % (record - 32 * items) : record + 66 * (items / 2 - 1);
    batch[0][at] ^= 4;
    const char *why;
    if (!prove(&st, &why)) gk_ch = v & 1, n = FORCE(&st), reset(), a += judge(&st, format, n), runs++;
    batch[0][at] ^= 4;
  }
  report("batch that does not verify, forced", a, runs);
  a = 0;
  R(v, 8) {
    unit_bit = rnd() % (4 * T.P->C << 20);
    if (v & 1) unit_bit = unit_bit & -(4L << 20) | (unit_bit & 63 << 14) | rnd() % 10240; // an input or output of a call
    else unit_bit = (4L * T.P->C << 20) + rnd() % (1 << 20);                               // a hint
    prove_hooks.table_bits = flip_table_bit, gk_ch = v >> 1 & 1, n = FORCE(&st), reset(), a += judge(&st, format, n);
  }
  report("bit of the committed table flipped", a, 8);
  a = runs = 0;
  R(v, 8) {
    tr_skip = v < 2 ? v * (rounds - 1) : rnd() % rounds;
    n = FORCE(&st), reset();
    verify_skip = 1;
    int sound = !top_verify(&T, format, &st, proof, n);
    verify_skip = -1;
    if (top_verify(&T, format, &st, proof, n)) a += judge(&st, format, n), runs += sound;
  }
  report("one round not ground (accepted if the check of ground bits is left out)", a, runs);
  a = 0;
  R(v, 16) {
    do entry = v < 4 ? rnd() % KEY_WORDS : rnd() % live_words;
    while (tr_kind[entry] == LOG_COIN);
    tr_change = change_word, n = FORCE(&st), reset(), a += judge(&st, format, n);
  }
  report("one word changed as it is sent (four in the key), prover goes on", a, 16);

  // controls: each cheat passes once the check that stops it is left out
  R(k, 4) {
    Statement x = copy(0);
    u8 *l = (u8 *)x.list;
    u16 j;
    memcpy(&j, batch[0] + record + 33 * slot(1, 0) + 64, 2);
    long at = record > 32 * items ? 32 * items + 40 : record + 66 * (items / 2 - 1);
    how = 1, prove_hooks.inputs = all_honest_bits;
    if (k == 0 && !f->live) continue;
    if (k == 0) l[0] ^= 1;
    if (k == 1) l[32 * (st.n + (j & (1 << T.la) - 1))] ^= 1, prove_hooks.table = st.list + 32 * st.n;
    if (k == 2) batch[0][at] ^= 4;
    if (k == 3) memset(l + 32 * T.bounded, 0, 32), prove_hooks.inputs = 0;
    int skip = verify_skip = (int[]){30, 32, 4, 41}[k];
    n = FORCE(&x), reset();
    verify_skip = skip;
    sprintf(s, "control, %s", (char *[]){"false item without the checks of the product tree", "false table without the check of the lookup",
                                        "false batch without the check of the program", "zero item without its test"}[k]);
    report(s, judge(&x, format, n), 1);
    reset();
    if (k == 2) batch[0][at] ^= 4;
    free(l);
  }
  fclose(queue), fclose(verdicts);
}

// The statement has bounds, and the first group's equals its index. The cheats list a lower one.
static void bounds(void) {
  char s[1024];
  sprintf(s, "%s/queue", dir), queue = fopen(s, "w");
  sprintf(s, "%s/verdicts", dir), verdicts = fopen(s, "w");
  how = 0, prove_hooks.inputs = all_honest_bits;
  long n = prove(&st, 0), at = 32 * (st.n + anchors(&T, &st));
  reset();
  report("honest", judge(&st, format, n), 1);
  Statement x = copy(0);
  u16 *u = (u16 *)(x.list + at), first = *u;
  int a = 0;
  R(k, 4) *u = first + (int[]){-1, 1, 8192, 32768}[k], a += judge(&x, format, n);
  report("bound changed, same proof", a, 4);
  *u = first;
  a = 0;
  R(k, 3) {
    Statement y = copy(0);
    u8 *l = (u8 *)y.list;
    if (k == 0) l[32 * (y.n + y.nt) - 1] ^= 1;
    if (k == 1) y.nt = anchors(&T, &st);
    if (k == 2) memmove(l + at - 32, l + at, 32 * (y.n + y.nt) - at), y.nt--;
    a += judge(&y, format, n);
    free(l);
  }
  report("mark altered, bounds dropped or table not full, same proof", a, 3);
  *u = first - 1;
  const char *why;
  printf("index above its bound, honest prover: %s\n", prove(&x, &why) ? "proves" : why);
  R(k, 2) { // the prover commits to the listed bound, or to the true one
    a = 0;
    R(v, 8) {
      *u = v & 1 ? first / 2 : first - 1;
      how = 1, prove_hooks.inputs = k ? all_honest_bits : 0;
      gk_lc = (int[]){-1, 0, 5, 99}[v / 2] | -!k, gk_ch = !k && v > 3;
      n = FORCE(&x), reset(), a += judge(&x, format, n);
    }
    report(k ? "index above its bound, larger bound committed" : "index above its bound, listed bound committed", a, 8);
    how = 1, prove_hooks.inputs = k ? all_honest_bits : 0;
    verify_skip = k ? 30 : 4;
    n = FORCE(&x), reset();
    verify_skip = k ? 30 : 4;
    report(k ? "control, without the checks of the product tree" : "control, without the check of the program", judge(&x, format, n), 1);
    reset();
  }
  fclose(queue), fclose(verdicts);
}

// T is a program without the ties of the cells. It lists a part that no item hashes to: first under its own digest,
// then under the digest of the circuit file that OTHER names.
static void other(void) {
  static Top H;
  char s[1024];
  sprintf(s, "%s/queue", dir), queue = fopen(s, "a");
  sprintf(s, "%s/verdicts", dir), verdicts = fopen(s, "a");
  samples = 1000;
  if (top_open(&H, getenv("OTHER"))) exit(3);
  Statement x = copy(0);
  prove(&st, 0);
  long i = slot(1, 0), j = 0;
  while (memcmp(x.list + 32 * j, batch[0] + record + 33 * i, 32)) j += 2;
  ((u8 *)x.list)[32 * j] ^= 1, batch[0][record + 33 * i] ^= 1;
  long n = prove(&x, 0);
  report("false item, program without the ties, under its own digest", n && !top_verify(&T, format, &x, proof, n), 1);
  memcpy(T.digest, H.digest, 32), T.first = H.first;
  n = prove(&x, 0);
  verify_init(&H);
  T = H;
  report("the same under the digest of the true file", judge(&x, format, n), 1);
  fclose(queue), fclose(verdicts);
}

// The clients' program on a batch in its long form (live bits, cells, indices and pads written out), with one byte
// of the transmitted form changed. The queue has both forms.
long gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);
static void long_form(void) {
  char s[1024], a[1024], b[1024];
  sprintf(s, "%s/queue", dir), queue = fopen(s, "w");
  sprintf(s, "%s/verdicts", dir), verdicts = fopen(s, "w");
  F *w = aligned_alloc(64, 16L * (T.P->nword + T.P->nform + 3 & -4));
  long n = prove_record_bytes(), passed = 0, runs = 24;
  R(i, runs) {
    long at = i % 4 == 1 ? record + rnd() % (n - record) : i % 4 == 2 ? rnd() % (32 * items) : rnd() % record;
    if (i == 5) at = n - 1; // an index, which only the lookup reads
    batch[0][at] ^= !!i;
    u8 *in = calloc(1, T.P->nin + 64), *cells = in + record + items / 8;
    memcpy(in, batch[0], record);
    R(j, items / 2) memcpy(cells + 64 * j, batch[0] + record + 66 * j, 64), memcpy(cells + 32 * items + 2 * j, batch[0] + record + 66 * j + 64, 2);
    int ok = !gk_run(T.P, in, w, w + T.P->nword, -1, 0, -1);
    passed += ok;
    sprintf(s, "%s/%ld.items", dir, i), write_file(s, in, 32 * items);
    sprintf(a, "%s/%ld.long", dir, i), write_file(a, in + 32 * items, T.P->nin - 32 * items);
    sprintf(b, "%s/%ld.sent", dir, i), write_file(b, batch[0] + 32 * items, n - 32 * items);
    fprintf(queue, "cli %s %s\nbatch %s %s\n", s, a, s, b);
    fprintf(verdicts, "cli %s %s: %s\nbatch %s %s: %s\n", s, a, ok ? "true" : "false", s, b, ok ? "true" : "false");
    batch[0][at] ^= !!i;
    free(in);
  }
  report("batch in its long form, as sent and with one byte changed (one of them in an index)", passed, runs);
  fclose(queue), fclose(verdicts);
}

// ---- masks at fixed challenges
static void fixed(int round, F *c, long n) {
  R(i, n) {
    u64 d[2] = {round, i}, o[8];
    g_hash(14, 0, d, 2, o);
    memcpy(c + i, o, 16);
  }
}
typedef struct {
  int n;
  F word[LOG_WORDS], plain[LOG_WORDS], *psi, *chi, column[MAX_QUERIES][32];
  int columns;
  long bytes;
  u8 proof[MAX_PROOF + 64];
} View;
static View A, B, *now_;
static void watch(int what, const F *w, long n) {
  if (what == 2) memcpy(now_->column[now_->columns++], w, 512);
  else memcpy(what ? now_->chi : now_->psi, w, 16 * pc_k0);
}
static void view(View *v) {
  if (!v->psi) v->psi = malloc(16 * pc_k0), v->chi = malloc(16 * pc_k0);
  now_ = v, v->columns = 0;
  tr_coins = fixed, pc_watch = watch, prove_hooks.force = 1;
  v->bytes = prove(&st, 0);
  if (!v->bytes) puts("stopped"), exit(1);
  v->n = tr_nlog;
  memcpy(v->word, tr_log, sizeof v->word), memcpy(v->plain, tr_plain, sizeof v->plain), memcpy(v->proof, proof, v->bytes);
  reset();
}
// pieces of the view, by entry of the log
enum { KEY, VALUES, SLOPES, EARLY, AB, S32, E0, LATE, E2, DLAST, UPPER, COIN, PIECES };
static u8 piece[LOG_WORDS];
static int z_entry;
static void label(void) {
  int clear = 0, row = 0;
  R(i, tr_nlog) {
    int k = tr_kind[i];
    piece[i] = k == LOG_COIN ? COIN : k == LOG_ROW ? LATE : k != LOG_CLEAR ? EARLY : UPPER;
    if (k != LOG_CLEAR) continue;
    int c = clear++, e0 = KEY_WORDS + 28 + 2 + 32 + 6 * 14;
    piece[i] = c < KEY_WORDS ? KEY : c < KEY_WORDS + 14 ? VALUES : c < KEY_WORDS + 28 ? SLOPES : c < KEY_WORDS + 30 ? AB
               : c < KEY_WORDS + 62 ? S32 : c < e0 ? SLOPES : c == e0 ? E0 : c == e0 + 1 ? E2 : c < e0 + 16 ? DLAST : UPPER;
    if (c == e0 + 15) z_entry = i + 1;
  }
}
static long flip_at, flip_from, flip_len;
static void flip_mask(u8 *d) { d[flip_at] ^= 1 << rnd() % 8; }
static void count(int *moved, long *chi_pads, long *chi_rest, int *columns) {
  long pads = 256 * (units(&T, f) - 1L << f->g);
  memset(moved, 0, 4 * PIECES);
  R(i, A.n) moved[piece[i]] += !fe(A.word[i], B.word[i]);
  *chi_pads = *chi_rest = *columns = 0;
  R(i, pc_k0)
    if (!fe(A.chi[i], B.chi[i])) ++*(i >= pads && i < pads + 192 ? chi_pads : chi_rest);
  R(i, A.columns) *columns += !!memcmp(A.column[i], B.column[i], 512);
}
enum { O_KEY = 32, O_PADS = O_KEY + 16 * KEY_WORDS, O_LOW = O_PADS + 16 * PAD_INPUTS, O_LAST = O_LOW + (4 << 17), O_ROW = O_LAST + (1 << 17) };
static long place_byte(int c) { return 64 * (32 * (c / 8 * 2 + rnd() % 2) + rnd() % 32) + 8 * (c % 8) + rnd() % 8; }
static int redraw_what;
static F *delta;
static void redraw(u8 *d) {
  u8 *x = malloc(O_ROW + 16 * pc_k0);
  b3(x, O_ROW + 16 * pc_k0, "other masks", 11);
  if (redraw_what & 1) memcpy(d + O_PADS, x + O_PADS, O_LOW - O_PADS);
  if (redraw_what & 2) memcpy(d, x, O_PADS), memcpy(d + O_LOW, x + O_LOW, (4 << 17) + (96 << 10)); // keys, low and pad places
  if (redraw_what & 4) memcpy(d + O_LAST + (96 << 10), x + O_LAST + (96 << 10), 32 << 10);       // ring places
  if (redraw_what & 8) memcpy(d + O_ROW, x + O_ROW, 16 * pc_k0);
  if (redraw_what & 16) memcpy(d + O_LOW, x + O_LOW, 4 << 17);
  if (redraw_what & 32)
    R(i, pc_k0) ((__m128i_u *)(d + O_ROW))[i] ^= delta[i];
  free(x);
}
static void masks(void) {
  view(&A);
  label();
  int singles = tr_np[1], pairs = tr_npairs, late = tr_np[2], each = getenv("FLIPS") ? atoi(getenv("FLIPS")) : 4;
  printf("format %d: singles %d, pairs %d, pad places %d (138 + 3 g = %d), rounds %d\n", f->g, singles, pairs, late,
         138 + 3 * f->g, tr_round);
  long pads = 256 * (units(&T, f) - 1L << f->g);
  // class, and what may not move: a mask of pieces, chi at the pad places, the opened symbols of the table
  static const char *name[] = {"single pad in use", "pad of a pair in use", "unused pad", "factor of the free product",
                               "ring place", "row P at a pad place in use", "table at a pad place", "table at a low place",
                               "row P elsewhere", "column key", "salt key"};
  R(k, 11) {
    int bad = 0, effect = 0;
    R(v, each) {
      long i = rnd();
      i &= ~(1L << 63);
      flip_at = k == 0 ? O_PADS + 16 * (2 * PAD_TRIPLES + i % singles) : k == 1 ? O_PADS + 16 * (i % (2 * pairs))
              : k == 2 ? O_PADS + 16 * (v & 1 ? 2 * pairs + i % (2 * (PAD_TRIPLES - pairs)) : 2 * PAD_TRIPLES + singles + i % (852 - singles))
              : k == 3 ? O_PADS + 16 * (PAD_INPUTS - 2 + (v & 1)) : k == 4 ? O_LAST + place_byte(192 + i % 64)
              : k == 5 ? O_ROW + 16 * (pads + i % late) : k == 6 ? O_LAST + place_byte(i % 192)
              : k == 7 ? O_LOW + (i % 4 << 17) + place_byte(i / 4 % 256)
              : k == 8 ? O_ROW + 16 * (v & 1 ? i % pads : pads + 192 + i % 64) : k == 9 ? O_KEY + 16 * (i % KEY_WORDS) : i % 32;
      prove_hooks.masks = flip_mask;
      view(&B);
      int d[PIECES], col;
      long cp, cr;
      count(d, &cp, &cr, &col);
      int early = d[EARLY], mid = d[AB], ring = d[S32] + d[E0], rest = d[VALUES] + d[SLOPES] + d[E2] + d[DLAST] + d[UPPER];
      bad += d[COIN] || d[KEY] != (k == 9) || early != (k < 2) || k > 3 && mid || k > 4 && ring ||
             k > 4 && d[LATE] != (k == 5) || k > 6 && cp || (k == 5 || k > 7) && (col || d[SLOPES]) ||
             k > 8 && (rest || cr || A.bytes != B.bytes);
      effect += k < 2 ? early : k == 2 ? cr > 0 : k == 3 ? mid == 1 : k == 4 ? ring > 0 : k == 5 ? d[LATE] : k == 6 ? cp == 1
              : k == 7 ? col > 0 : k == 8 ? cr == 1 : !!memcmp(A.proof, B.proof, A.bytes);
    }
    printf("flip, %s: %d runs, %d moved the piece it hides, %d moved a word that must stay\n", name[k], each, effect, bad);
    fflush(stdout);
  }
  int d[PIECES], n[PIECES] = {0};
  R(i, A.n) n[piece[i]]++;
#define MOVED(field) memset(d, 0, sizeof d); R(i, A.n) d[piece[i]] += !fe(A.field[i], B.field[i])
  redraw_what = 15, prove_hooks.masks = redraw, view(&B);
  MOVED(plain);
  printf("(P2) all masks drawn anew: %d of %d words of steps 1 to 4 change before padding", d[EARLY], n[EARLY]);
  MOVED(word);
  printf(", %d after\n", d[EARLY]);
  redraw_what = 10, prove_hooks.masks = redraw, view(&B);
  int steps57 = 0, changed = 0, e = 0;
  while (piece[e] != S32) e++;
  R(i, e + 32)
    if (piece[i] == LATE || piece[i] == AB || piece[i] == S32) steps57++, changed += !fe(A.plain[i], B.plain[i]);
  MOVED(plain);
  printf("(P3), (P4) keys, low places, pad places and P drawn anew: %d of %d words of steps 5 to 7 change before padding, "
         "%d of %d padded words of steps 5 to 8\n", changed, steps57, d[LATE], n[LATE]);
  // another table at the low places, and P moved so that the folded row stays
  redraw_what = 16, prove_hooks.masks = redraw, view(&B);
  F z = A.word[z_entry], c = fm(z ^ F1, finv(z));
  delta = malloc(16 * pc_k0);
  R(i, pc_k0) delta[i] = fm(c, A.psi[i] ^ B.psi[i]);
  redraw_what = 48, prove_hooks.masks = redraw, view(&B);
  int col;
  long cp, cr;
  count(d, &cp, &cr, &col);
  long tail = tr_at[z_entry], same = 0;
  e = z_entry + 1;
  while (tr_kind[e] == LOG_COIN) e++;
  while (tr_kind[e] != LOG_COIN) e++;
  long open = tr_at[e]; // the columns of the table start here
  while (tr_kind[e] == LOG_COIN) e++;
  R(i, A.bytes - 32) same += i >= tail && (i < open || i >= tr_at[e]) && A.proof[32 + i] != B.proof[32 + i];
  printf("(P4) low places drawn anew with the folded row kept: %ld places of the row change, %d of %d later words, %ld later "
         "bytes outside the table's columns and paths; %d of %d columns change\n", cp + cr, d[UPPER], n[UPPER], same, col, A.columns);
}

// ---- stops
static int force_case, forced_round[2];
static void forced(int round, F *c, long n) {
  fixed(round, c, n);
  int k = force_case;
  if (k == 0 && round == 0) c[n / SAMPLES - 1] = F1;
  if (k == 1 && round == 0)
    R(i, 8) c[7 + i] = WF[5 + i];
  if (k == 2 && round == forced_round[0]) *c = uf(~T.P->pad[3] >> T.P->sp - 1 & 1);
  if (k == 3 && round == forced_round[1]) *c = F0;
  if (k == 4 && round > forced_round[1] + 1 && round <= forced_round[1] + 8) *c = WF[round];
  if (k == 5 && round == forced_round[1] + 1) memset(c, 0, 16 * n);
  if ((k == 6 || k == 7) && round == forced_round[1] + 10) *c = uf(k - 6);
}
static int fail_columns(int n, int ok) { return ok && n != 5; }
static void stops(void) {
  view(&A);
  label();
  int at[PIECES];
  R(p, PIECES) at[p] = -1;
  R(i, A.n)
    if (at[piece[i]] < 0) at[piece[i]] = i;
  forced_round[0] = tr_turn[at[AB]] - T.P->sp; // the first round on the slots
  forced_round[1] = tr_turn[at[S32]] - 1;      // the challenge on the six values
  int e = z_entry + 1;
  long root2 = tr_at[z_entry];
  while (tr_kind[e] == LOG_COIN) e++;
  while (tr_kind[e] != LOG_COIN) e++;
  long limit[] = {tr_at[at[VALUES]], tr_at[at[VALUES]], tr_at[at[AB]], tr_at[at[S32]], tr_at[at[E0]], tr_at[at[E0]], root2, root2, tr_at[e]};
  const char *name[] = {"last coordinate of a sample is 1", "place coordinates of a sample lie in the subfield",
                        "the free product's slot has weight 0", "the challenge on the six values is 0",
                        "the seven folds lie in the subfield", "the ring switch's challenges are 0", "the eighth fold is 0",
                        "the eighth fold is 1", "the test on the opened points is made to fail"};
  R(k, 9) {
    const char *why;
    force_case = k, tr_coins = forced, prove_hooks.force = 1;
    if (k == 8) prove_hooks.test = fail_columns;
    long n = prove(&st, &why);
    reset();
    printf("%s: %s; %ld bytes sent, the protected word starts at %ld\n", name[k], n ? "no stop" : why, prove_sent, limit[k]);
  }
  const char *why;
  tr_cap = 64;
  printf("nonces capped at 64: %s\n", prove(&st, &why) ? "no stop" : why);
  reset();
}

// ---- traces
static u64 (*tags)[2]; // the tag, and a checksum of the whole input
static long calls, coins, unground;
static double tries;
static void record_call(const u64 *in) {
  long i = __atomic_fetch_add(&calls, 1, __ATOMIC_RELAXED);
  tags[i][0] = in[0], tags[i][1] = 0;
  R(w, 16) tags[i][1] = (tags[i][1] ^ in[w]) * 0x9e3779b97f4a7c15 + 1;
  if ((in[0] & 15) == G_COIN && !(in[0] >> 16 & 255)) {
    u64 o[8];
    g_call(in, o);
    int bits = in[0] >> 24 & 255;
    tries += 1L << bits;
    coins++, unground += bits < f->margin || o[6] & (1ULL << bits) - 1;
  }
}
static int by_tag(const void *a, const void *b) {
  const u64 *x = a, *y = b;
  return *x != *y ? (*x > *y) - (*x < *y) : (x[1] > y[1]) - (x[1] < y[1]);
}
static void tally(const char *who) {
  long repeats = 0, distinct = 0, kind[16] = {0};
  qsort(tags, calls, 16, by_tag);
  R(i, calls) { // a call that is made twice counts once
    if (i && !by_tag(tags[i], tags[i - 1])) continue;
    repeats += i && tags[i][0] == tags[i - 1][0], kind[tags[i][0] & 15]++, distinct++;
  }
  printf("%s: %ld calls (session %ld, list %ld, absorb %ld, root %ld, coin %ld, column %ld, node %ld), %ld tags repeat; "
         "%ld draws, %ld not ground, 2^%.1f tries expected\n", who, distinct, kind[0], kind[6], kind[1], kind[9], kind[2], kind[4], kind[5], repeats, coins, unground, log2(tries));
  calls = coins = unground = tries = 0;
}
static void trace(void) {
  long n = prove(&st, 0), z = 0;
  R(l, f->levels) z += 9L * f->level[l].cosets << f->level[l].log_coset;
  tags = malloc(f->g > 3 ? 1 << 24 : 32 * z);
  g_trace = record_call;
  const char *e = top_verify(&T, format, &st, proof, n);
  printf("format %d, %s\n", f->g, e ? e : "accepted");
  tally("verifier");
  if (f->g > 3) return;
  prove_hooks.force = 1;
  prove(&st, 0);
  g_trace = 0;
  tally("prover, without the nonces that fail");
}

int main(int c, char **v) {
  long n;
  if (c < 6 || top_open(&T, v[2]) || !read_statement(v[3], &st, salt)) return 2;
  verify_init(&T);
  f = T.format + (format = least_format(&T, st.n));
  prove_init(&T, format);
  dir = v[4];
  items = 1 << T.lb;
  record = prove_record_bytes() - 33 * items;
  for (m = 0; m < c - 5; m++) batch[m] = read_file(v[5 + m], &n);
  reset();
  if (!strcmp(v[1], "cheats")) cheats();
  if (!strcmp(v[1], "bounds")) bounds();
  if (!strcmp(v[1], "long")) long_form();
  if (!strcmp(v[1], "other")) other();
  if (!strcmp(v[1], "masks")) masks();
  if (!strcmp(v[1], "stops")) stops();
  if (!strcmp(v[1], "trace")) trace();
}
