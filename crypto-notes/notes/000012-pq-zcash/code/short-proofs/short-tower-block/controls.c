// controls CIRCUIT STATEMENT BATCH : forgeries in format 0 of the toy program, each against the verifier without one check,
// for the checks that tests.c does not delete. controls.sh builds this file on copies of the verifier and of the prover's
// rounds with hooks: probe sees each residual, and drop can leave out a claim. With LARGER set, it tests the format.
#include "verify-hooks.c"
#include "prove.h"
u8 *read_file(const char *, long *);
int read_statement(const char *, Statement *, u8 *);
long gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);
extern int gk_dl, gk_lc, gk_ly, gk_ch;
extern F (*gk_pi)(const F *), eb_u[8][2048];
extern const F *pc_s;
F list_weight;

static Top T;
static Statement s;
static u8 salt[32], proof[MAX_PROOF + 64], *batch;
static int format;

// ---- what the verifier saw in its last run, for layers 3 to 0
static struct {
  F product, handover, weight, claim; // residuals 2 and 3, the weight of the word that 3 checks, the kept claim
  long third, next;                   // where a' and v' end in the transcript
} seen[4];
static long kept_at;
static int layer;
static F value(Run *r, Pv x) {
  F w[PAD_SLOTS + 8];
  pad_weights(r, x, 0, PAD_SLOTS, w);
  return x.pub ^ dot(w, tr_pairs, PAD_SLOTS);
}
static void probe(Run *r, int check, Pv x) {
  if (r->log) return;
  if (!r->residuals) layer = 4;
  if (check == 2) seen[--layer].product = value(r, x), seen[layer].third = r->at;
  if (check == 3) seen[layer].handover = value(r, x), seen[layer].next = r->at, seen[layer].weight = r->edge[r->first[x.node] + 1].c;
}
static void drop(Run *r, F *p, int n) {
  list_weight = p[n + 4];
  if (verify_skip == 50) memset(p + n, 0, 64);
  if (verify_skip > 50 && verify_skip < 54) p[n + verify_skip - 47] = F0;
  if (r->log) return;
  R(l, 4) seen[l].claim = value(r, r->layer[l].claim);
  kept_at = r->at - 64 - NONCE_BYTES(last_bits);
}

// ---- words changed as they are sent
static struct {
  int entry;
  F by;
} change[16];
static int changes, kept = -1;
static F truth[4];
static int entry_at(long at) {
  int e = 0;
  while (tr_at[e] != at || tr_kind[e] == LOG_COIN) e++;
  return e;
}
static void shift(long at, F by) { change[changes].entry = entry_at(at), change[changes++].by = by; }
static void alter(int e, F *w) {
  R(i, changes)
    if (change[i].entry == e) *w ^= change[i].by;
  if (kept >= 0 && e >= kept && e < kept + 4) { // the true values of the kept claims, under their pads
    int l = e - kept;
    truth[l] = fdot(eb_u[2 + l], pc_s + 2048 * (2 + l), 2048);
    *w = truth[l] ^ tr_pad[2][l];
  }
}
// The call that ties the listed part to its item gets the item as its output.
static void false_call(V *IN) {
  const Pg *P = T.P;
  static F *w, er[128];
  if (!w) w = aligned_alloc(64, 16L * (P->nword + P->nform + 3 & -4));
  long false_rows = gk_run(P, prove_input[0], w, w + P->nword, -1, er, -1);
  R(i, false_rows) {
    u32 f = P->S[2][er[2 * i][0]];
    for (u32 e = P->fo[f]; e < P->fo[f + 1]; e++) {
      u32 loc = P->loc[P->atom[3 * P->ent[2 * e] + 2]], place = loc & 4095, o = loc >> 12;
      if (place < 12 || place > 15) continue;
      R(b, 128) {
        int p = ppos(place, b);
        u64 *x = (u64 *)(BLK(IN, 4 * (o >> 9) + (p >> 11), 0) + 32 * (o & 63) + (p >> 6 & 31)) + (o >> 6 & 7);
        *x ^= (u64)(fu(er[2 * i + 1]) >> b & 1) << (p & 63);
      }
    }
  }
}
static long prove(int skip) {
  Secret k = {{1}, {2}};
  const char *why;
  verify_skip = skip;
  long n = top_prove(&s, salt, (const u8 *[]){batch}, 1, &k, proof, &why);
  top_verify(&T, format, &s, proof, n);
  return n;
}
static void say(const char *what, const char *without, const char *with) {
  printf("%s: %s; with it: %s\n", what, without ? without : "accepted", with ? with : "accepted");
  fflush(stdout);
  gk_ch = gk_ly = gk_dl = changes = 0, gk_lc = kept = -1, gk_pi = 0;
  prove_hooks.table_bits = 0, prove_hooks.inputs = 0;
}
static void report(const char *what, int skip, long n) { // one proof, two verifiers
  verify_skip = skip;
  const char *a = top_verify(&T, format, &s, proof, n);
  verify_skip = -1;
  say(what, a, top_verify(&T, format, &s, proof, n));
}
// A deleted residual changes the weights of the pads, so the same lies are told in one proof for each verifier.
static void both(const char *what, int skip) {
  const char *b = top_verify(&T, format, &s, proof, prove(-1));
  say(what, top_verify(&T, format, &s, proof, prove(skip)), b);
}
static F listed(const F *c) {
  Run r = {.T = &T, .st = &s};
  return list_product(&r, c, 1L << T.lb);
}
static u8 live[1 << 12];
static int restore;
static void same_bits(void) {
  u8 *bits = prove_input[0] + prove_record_bytes() - (33 << T.lb);
  memcpy(restore ? bits : live, restore ? live : bits, 1 << T.lb - 3);
}

int main(int c, char **v) {
  long n, bytes;
  if (c < 4 || top_open(&T, v[1]) || !read_statement(v[2], &s, salt) || least_format(&T, s.n) || T.bounded) return 2;
  verify_init(&T);
  batch = read_file(v[3], &bytes);
  if (getenv("LARGER")) {
    prove_init(&T, format = 1);
    prove_hooks.force = 1;
    report("true list in a larger format, without the test of the format", 40, prove(-1));
    return 0;
  }
  prove_init(&T, 0);
  u8 *list = (u8 *)s.list, *table = list + 32 * s.n, *cell = batch + bytes - (33 << T.lb);
  while (memcmp(cell, list, 32)) cell += 66;
  prove_hooks.inputs = same_bits;
  n = prove(-1);
  restore = 1;
  printf("honest: %s\n", n ? "accepted" : "refused");
  prove_hooks.inputs = 0;
  R(k, 4) {
    Statement x = {list, (long[]){s.n - 1, 0, s.n, s.n}[k], (long[]){s.nt + 1, s.n + s.nt, 0, (1 << T.la) + 1}[k]};
    printf("%s: %s\n", (char *[]){"odd list", "empty list", "no anchor", "one anchor too many"}[k], top_verify(&T, 0, &x, proof, n));
  }
  prove_hooks.force = 1;
  tr_change = alter;

  // the listed part is in no slot, and every product is solved for
  *list ^= 1;
  prove_hooks.inputs = same_bits, gk_pi = listed, gk_lc = 99, gk_dl = 51;
  both("false item without the claim that the list's tree leaves", 51);
  *list ^= 1;

  // a used anchor is not in the table
  u8 *used = table;
  while (memcmp(used, cell + 32, 32)) used += 32;
  *used ^= 1;
  prove_hooks.inputs = same_bits, gk_ly = 1, gk_dl = 52;
  both("false table without the claim on the items' anchors", 52);
  prove_hooks.inputs = same_bits, gk_ly = 2, gk_lc = 99, gk_dl = 53;
  both("false table without the claim on the index bits", 53);
  *used ^= 1;

  // the slot holds the changed part, so the program is false
  *list ^= 1, *cell ^= 1;
  gk_ch = 1;
  both("false tie without the check on the six values", 6);
  gk_ch = 2;
  both("false tie without the check on the ring switch's words", 7);
  gk_ch = 3;
  both("false tie without the last check", 10);
  n = prove(9);
  { // columns are not absorbed, so a word of the last level's columns can be solved for
    F before = last_error, x, y;
    u8 *word = proof + 32 + columns_at;
    memcpy(&x, word, 16);
    y = x ^ F1;
    memcpy(word, &y, 16);
    top_verify(&T, 0, &s, proof, n);
    y = x ^ fm(before, finv(before ^ last_error));
    memcpy(word, &y, 16);
  }
  report("false tie without the check of the roots", 9, n);

  // The batch's item differs in one bit from the hash of the listed part. The program holds and one call is false.
  // The bit is in plane 1, so its error can move from word to word in layers 2 and 1, one proof at a time.
  *list ^= 1, *cell ^= 1;
  batch[(cell - (batch + bytes - (33 << T.lb))) / 66 * 64] ^= 2;
  prove_hooks.force = 0;
  printf("item off by one bit, honest prover: %s\n", prove(-1) ? "proves" : "refuses");
  prove_hooks.force = 1;
  R(k, 3) {
    int skip = (int[]){2, 3, 50}[k];
    prove_hooks.table_bits = false_call;
    prove(skip);
    kept = entry_at(kept_at);
    prove(skip);
    for (int l = 3; l >= 0; l--) {
      if (skip != 2) shift(seen[l].third - 16, seen[l].product), prove(skip);
      if (skip == 50 || !l) continue;
      F x = seen[l].claim ^ truth[l];
      if (l == 3) { // two sum rounds scale the error
        int e = entry_at(seen[l].next - 16) + 3;
        x = fm(x, finv(fm(tr_log[e], tr_log[e + 3])));
      }
      shift(seen[l].next - 32 - 13 * (32 + NONCE_BYTES(1 + T.format->margin)), x), prove(skip);
      if (skip == 2) shift(seen[l].next - 16, fm(seen[l].handover, finv(seen[l].weight))), prove(skip);
    }
    both((char *[]){"false call without the checks on the layers' products", "false call without the checks on the hand-over between layers",
                    "false call without the differences of the claims that are sent twice"}[k], skip);
  }
}
