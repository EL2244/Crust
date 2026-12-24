// usage: gates test T | time | first | cheat T | restarts T | misuse T
// Keys, witnesses and tables come from a generator with a fixed seed.
#include "../../../shared/gate-statement/sample.h"
#include <math.h>
extern "C" void col_keep(void), col_restore(void);
extern "C" unsigned char *col_padding(void), *col_skipped(void);
extern "C" int col_lie;
extern "C" int col_recover(void *);

// The statement as its author publishes it: with the parameters and the digest of the current table.
static void publish(Pub &x) {
  x.par = params;
  table_digest(x.tab);
}
// The entry point of statement_tests.h, whose provers may cheat and may change the table.
template <bool P> static int run(const Wit *w, Pub &x, const u64 *sd) {
  if (!P) return verify(x);
  publish(x);
  return prove(*w, x, sd);
}

alignas(64) static Wit w, w2;
alignas(64) static Pub x, x2;
static u64 sd[4];

struct Times {
  std::vector<double> v;
  void add(u64 ns) { v.push_back(ns / 1e3); }
  void show(const char *name) {
    std::sort(v.begin(), v.end());
    printf("%-34s least %7.1f  median %7.1f us\n", name, v[0], v[v.size() / 2]);
  }
};

// The tag of Lemma 11: a^T T b, with the table as a matrix of 98 rows and 320 columns over K.
static K table_tag(const K *a, const K8 *b) {
  K tag = zero;
  for (int p = 0; p < 98; p++) {
    A3 c = A0;
    for (int o = 0; o < 20; o++)
      if (p < 96) mac(c, Tb(p, o), b[o]), mac(c, K8{TT[o / 2][p].y[o % 2], Z{}}, b[20 + o]);
      else mac(c, TL[p - 96][o], b[o]);
    tag ^= mul(a[p], fin(c));
  }
  return tag;
}

static void time_warm() {
  const int runs = 5001;
  const char *name[] = {"check of the table",        "witness",       "commitment, with the opening", "section B without glue",
                        "glue, with the table pass", "proving, total"};
  const int group[STAGES] = {0, 1, 2, 2, 3, 3, 4, 3, 4, 3, 3, 3, 2};
  Times part[6], ver, tag;
  for (int i = 0; i < runs; i++) {
    sd[2]++;
    u64 t = now_ns(), s[5] = {};
    if (prove(w, x, sd)) abort();
    part[5].add(now_ns() - t);
    for (int j = 0; j < STAGES; j++) s[group[j]] += lap[j];
    for (int g = 0; g < 5; g++) part[g].add(s[g]);
  }
  for (int g = 0; g < 6; g++) part[g].show(name[g]);
  static K a[98];
  static K8 b[40];
  for (K &e : a) e = rk();
  for (K8 &e : b) e = mk8([](int) { return rk(); });
  K sum = zero;
  for (int i = 0; i < runs; i++) {
    u64 t = now_ns();
    sum ^= a[0] = table_tag(a, b);
    tag.add(now_ns() - t);
  }
  tag.show(sum[0] ? "tag of the table" : "");
  for (int i = 0; i < 101; i++) {
    u64 t = now_ns();
    if (verify(x)) abort();
    ver.add(now_ns() - t);
  }
  ver.show("verifying");
}

// A false statement, a code of distance 2 and no skipped corrections: one nonce in 64 passes.
static void adaptive_cheat(int runs) {
  set_parameters(3, 72, 73, 23, 0);
  publish(x);
  int accepted = 0;
  insist = 1, off = -3, w.v[2]++;
  for (int i = 0; i < runs; i++) {
    sd[2]++;
    prove(w, x, sd);
    accepted += !verify(x);
  }
  printf("adaptive mint at distance 2: accepted %d of %d, predicted %.1f\n", accepted, runs, runs / 64.);
}

static void count_restarts(int runs) {
  u64 restarts = 0;
  for (int i = 0; i < runs; i++) {
    if (i % 100 == 0) mkw(w, x, i / 100 % 4 & 1, i / 100 % 4 < 2), publish(x);
    sd[2]++;
    if (prove(w, x, sd)) abort();
    restarts += attempt;
  }
  printf("restarts %llu in %d proofs\n", (unsigned long long)restarts, runs);
}

// Two proofs of one witness under one key, the second after a change. Do they give all 1,309 cells of the witness?
static bool opens(int change) {
  alignas(64) static K rows[23 * 72], witness[1309];
  set_parameters(3, 72, 114, 23, 12);
  mkw(w, x, 1, 1);
  sd[2]++;
  if (run<1>(&w, x, sd) || verify(x)) abort();
  col_keep();
  if (change != 2) set_parameters(3, 72, 114, 23, 10);
  else {
    int c = 0;
    while (c == w.col[0] || c == w.col[1]) c++;
    put(Tb(0, c / 8), c % 8, tb(0, c) ^ one);
  }
  if (change == 3) { // the statement still names the old parameters
    if (prove(w, x, sd)) return false;
  } else if (run<1>(&w, x, sd) || verify(x)) abort();
  for (int i = 0; i < 1309; i++) witness[i] = up[i] ^ cell[i];
  if (!col_recover(rows)) return false;
  for (int i = 0; i < 1309; i++) rows[72 + i] ^= up[i] ^ witness[i];
  for (int i = 0; i < 1309; i++)
    if (rows[72 + i][0] | rows[72 + i][1]) return false;
  return true;
}

static void misuse(int runs) {
  const char *name[] = {0, "z from 12 to 10", "one bit of an unused table entry"};
  for (int change = 1; change <= 2; change++) {
    int n[2] = {};
    for (int lax = 0; lax < 2; lax++) {
      omit = lax * change;
      for (int i = 0; i < runs; i++) n[lax] += opens(change);
    }
    printf("same key, change of %s: witness opened %d/%d, and %d/%d if the seed ignores it\n", name[change], n[0], runs, n[1], runs);
  }
  int n[2] = {};
  omit = 0;
  for (careless = 0; careless < 2; careless++)
    for (int i = 0; i < runs; i++) n[careless] += opens(3);
  careless = 0;
  printf("same key and statement, prover at another z: witness opened %d/%d, and %d/%d if it does not compare parameters\n", n[0], runs,
         n[1], runs);
}

static void refusals(int runs) {
  int table = 0, witness = 0, same = 0;
  alignas(64) static K before[1344];
  for (int i = 0; i < runs; i++) {
    mkw(w2, x2, 1, 1);
    run<1>(&w2, x2, sd);
    memcpy(before, up, sizeof up);
    same += !prove(w2, x2, sd) && !memcmp(before, up, sizeof up);
    u64 &word = ((u64 *)TT)[rn() % (sizeof TT / 8)], bit = 1ULL << rn() % 64;
    word ^= bit;
    table += prove(w2, x2, sd) == WRONG_TABLE && verify(x2);
    word ^= bit;
    w2.v[2]++;
    witness += prove(w2, x2, sd) == INVALID;
  }
  printf("repeated request repeats its messages %d/%d; altered table refused by both %d/%d; invalid witness refused %d/%d\n", same, runs,
         table, runs, witness, runs);
}

// Proofs of valid witnesses that break one rule each, so that one check of the verifier has to refuse them.
static void single_checks(int runs) {
  const char *name[] = {"other parameters in the statement", "other digest of the table", "fee above 51 bits", "era in the tag byte",
                        "no grinding at zeta", "false hashed column", "later zeros skipped", "too few zeros",
                        "unused cell set", "padding set", "skipped correction set"};
  for (int k = 0; k < 11; k++) {
    int accepted = 0, refused = 0;
    for (int i = 0; i < runs; i++) {
      mkw(w2, x2, 1, 1);
      publish(x2);
      if (k == 0) x2.par[1] ^= 1;
      if (k == 1) x2.tab[0][0] ^= 1;
      if (k == 2) x2.misc[0] |= 1ULL << 60;
      if (k == 3) x2.misc[1] |= 1ULL << 60;
      if (k == 8) up[1313] = one;
      refused += k < 4 && prove(w2, x2, sd);
      careless = k < 4 ? 1 : k == 4 ? 2 : 0;
      col_lie = k > 4 && k < 8 ? k - 4 : 0;
      if (prove(w2, x2, sd)) abort();
      careless = col_lie = 0;
      if (k == 9) *col_padding() = 1;
      if (k == 10) *col_skipped() = 1;
      accepted += !verify(x2);
      up[1313] = zero, *col_padding() = 0;
    }
    printf("%s: accepted %d/%d", name[k], accepted, runs);
    if (k < 4) printf(", refused by the prover %d", refused);
    puts("");
  }
}

// The verifier reads only the statement, the table and the proof: a proof still passes after the prover has run on other data.
static void own_data(int runs) {
  alignas(64) static K a[80], b[1344], c[128];
  alignas(64) static Pub first;
  int accepted = 0;
  for (int i = 0; i < runs; i++) {
    mkw(w2, first, 1, 1);
    run<1>(&w2, first, sd);
    col_keep();
    memcpy(a, ms, sizeof ms), memcpy(b, up, sizeof up), memcpy(c, sv, sizeof sv);
    mkw(w2, x2, 0, 0);
    run<1>(&w2, x2, sd);
    col_restore();
    memcpy(ms, a, sizeof ms), memcpy(up, b, sizeof up), memcpy(sv, c, sizeof sv);
    accepted += !verify(first);
  }
  printf("accepted after another run of the prover %d/%d\n", accepted, runs);
}

int main(int argc, char **argv) {
  u64 t0 = now_ns();
  init();
  int bytes = set_parameters(3, 72, 114, 23, 12), nt = argc > 2 ? atoi(argv[2]) : 0;
  u64 setup = now_ns() - t0;
  for (int p = 0; p < 96; p++)
    for (int c = 0; c < 160; c++) put(Tb(p, c / 8), c % 8, rk()), tx(p, c) = p < 94 ? rn() >> 24 : 0;
  for (int i = 0; i < 640; i++) ((u64 *)TL)[i] = rn();
  sd[0] = rn(), sd[1] = rn();
  mkw(w, x, 1, 1);
  publish(x);
  t0 = now_ns();
  int proved = prove(w, x, sd);
  t0 = now_ns() - t0;
  const char *mode = argc > 1 ? argv[1] : "";
  if (!strcmp(mode, "first")) return printf("setup %.0f first %.0f us\n", setup / 1e3, t0 / 1e3), proved;
  if (!strcmp(mode, "cheat")) return adaptive_cheat(nt), 0;
  if (!strcmp(mode, "restarts")) return count_restarts(nt), 0;
  if (!strcmp(mode, "misuse")) return misuse(nt), 0;
  printf("seeds of %d bytes, proof of %d bytes, table of %zu bytes in memory, prove=%d verify=%d\n", col_seed_bytes(), bytes,
         sizeof TT + sizeof TL, proved, verify(x));
  if (!strcmp(mode, "time")) return time_warm(), 0;
  printf("P(0)[0..8]=%016llx\n", Pn(Z{})[0]);
  int accepted = 0;
  for (int i = 0; i < nt * 11; i++) { // one bit of a field of the proof or of the statement
    int l, k = i % 11;
    u8 *q = k < 7    ? col_fld(k, &l)
            : k == 7 ? (l = 16 * 67, (u8 *)ms)
            : k == 8 ? (l = 16 * 1313, (u8 *)up)
            : k == 9 ? (l = 2048, (u8 *)sv)
                     : (l = 256, (u8 *)&x);
    int z = rn() % l, b = 1 << rn() % 8;
    q[z] ^= b;
    accepted += !verify(x);
    q[z] ^= b;
  }
  printf("proof/x flips accepted %d/%d\n", accepted, nt * 11);
  refusals(nt);
  single_checks(nt);
  own_data(nt);
  insist = 1;
  x2 = x;
#include "../../../shared/gate-statement/statement_tests.h"
