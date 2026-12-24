// block-proof: command line.
//   prove CIRCUIT STATEMENT OUT BATCH..   STATEMENT = n, nt (8 bytes each) | n items | nt anchors; optional salt (32 bytes)
//   verify CIRCUIT STATEMENT PROOF [runs]
//   serve CIRCUIT                          reads lines "STATEMENT PROOF" and answers each
//   toy CIRCUIT TAG DIR payments anchors   batches without proofs, for the toy program, and their statement
//   digest CIRCUIT
// CIRCUIT is a circuit file, or a folder with top.fmt and top.prog. If PIN is set, its digest must be that one.
#include "interface.h"
#include "oracle.h"
#include "top.h"
#include <sys/random.h>
#include <sys/resource.h>
#ifndef VERIFIER_ONLY
#include "blake3.h"
#include "prove.h"
#endif
#define R(i, n) for (long i = 0; i < (long)(n); i++)

u8 *read_file(const char *path, long *n) {
  FILE *f = fopen(path, "rb");
  if (!f) {
    printf("no %s\n", path);
    exit(2);
  }
  fseek(f, 0, SEEK_END);
  *n = ftell(f);
  rewind(f);
  u8 *b = calloc(1, *n + 128);
  if (fread(b, 1, *n, f) != *n) exit(2);
  fclose(f);
  return b;
}
void write_file(const char *path, const void *p, long n) {
  FILE *f = fopen(path, "wb");
  if (!f || fwrite(p, 1, n, f) != n) exit(2);
  fclose(f);
}
// 0 if the file is not a statement
int read_statement(const char *path, Statement *s, u8 *salt) {
  long n;
  u8 *b = read_file(path, &n);
  u64 h[2];
  memcpy(h, b, 16);
  *s = (Statement){b + 16, h[0], h[1]};
  if (n < 16 || (h[0] | h[1]) >> 32 || (n -= 16 + 32 * (h[0] + h[1])) & ~32) return 0;
  memcpy(salt, b + 16 + 32 * (h[0] + h[1]), 32);
  return 1;
}
static int by_time(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : 1; }
static const char *check(const Top *T, const char *statement, const char *proof, int runs, double *ms) {
  Statement s;
  u8 salt[32];
  long n;
  if (!read_statement(statement, &s, salt)) return "statement file";
  u8 *p = read_file(proof, &n);
  const char *e = 0;
  double t[1000];
  runs = runs < 1 ? 1 : runs > 1000 ? 1000 : runs;
  R(i, runs) {
    double t0 = now();
    e = top_verify(T, least_format(T, s.n), &s, p, n);
    t[i] = now() - t0;
  }
  qsort(t, runs, 8, by_time);
  *ms = t[runs / 2];
  free(p);
  free((u8 *)s.list - 16);
  return e;
}
static double peak_gb(void) {
  struct rusage u;
  getrusage(RUSAGE_SELF, &u);
  return u.ru_maxrss / 1e6;
}

#ifndef VERIFIER_ONLY
static int prove(const Top *T, int c, char **v) {
  Statement s;
  Secret k;
  u8 salt[32], *proof = malloc(MAX_PROOF + 64);
  const u8 *batch[64];
  const char *why;
  long n;
  int m = c - 5;
  if (!read_statement(v[3], &s, salt) || m > 64) return 2;
  int format = least_format(T, s.n);
  if (format < 0) return puts("the list fits no format"), 1;
  double t0 = now();
  prove_init(T, format);
  double init = now() - t0;
  R(i, m)
    if (batch[i] = read_file(v[5 + i], &n), n != prove_record_bytes()) return printf("%s: length\n", v[5 + i]), 2;
  // the long-lived seed comes from the file SEED names; FRESH fixes the other word, for tests
  memset(&k, 0, sizeof k);
  if (getenv("SEED")) memcpy(k.seed, read_file(getenv("SEED"), &n), 32);
  if (getenv("FRESH")) strncpy((char *)k.fresh, getenv("FRESH"), 32);
  else if (getrandom(k.fresh, 32, 0) != 32) return 2;
  R(i, getenv("RUNS") ? atoi(getenv("RUNS")) : 1) {
    t0 = now();
    tr_gt = tr_tries = 0;
    n = top_prove(&s, salt, batch, m, &k, proof, &why);
    for (int retry = 0; !n && prove_began && retry < 3; retry++) { // a stop or a failed check: new masks
      Secret last = k;
      b3(k.fresh, 32, &last, sizeof last);
      n = top_prove(&s, salt, batch, m, &k, proof, &why);
    }
    if (!n) return printf("no proof: %s\n", why), 1;
    printf("format %d items %ld anchors %ld batches %d: %ld bytes, %.0f ms (witness %.0f commit %.0f layers %.0f program "
           "%.0f open %.0f check %.0f; grinding %.0f ms, %.0f tries), set-up %.0f ms, %.2f GB\n",
           format, s.n, s.nt, m, n, now() - t0, prove_ms[0], prove_ms[1], prove_ms[2], prove_ms[3], prove_ms[4],
           prove_ms[5], tr_gt, tr_tries, init, peak_gb());
    extern double pc_tm[12], gk_tm[12];
    if (getenv("VERB"))
      R(j, 20) printf("%.0f%c", j < 10 ? pc_tm[j] : gk_tm[j - 10], j % 10 == 9 ? '\n' : ' ');
    memset(gk_tm, 0, sizeof gk_tm);
  }
  write_file(v[4], proof, n);
  return 0;
}
// One group a payment, 1,024 groups a batch. Items and anchors are pseudorandom; slots beyond the list are dead.
static int toy(const Top *T, char **v) {
  long n, payments = atol(v[5]), nt = atol(v[6]), items = 1 << T->lb, cells = items / 2, groups = payments;
  u32 key[16], *tag = (u32 *)read_file(v[3], &n), o[16];
  b3c(B3IV, tag, 0, 64, B3S, key);
  u8 *st = calloc(1, 48 + 64 * groups + 32 * nt), *list = st + 16, *table = list + 64 * groups,
     *b = malloc(65 * items);
  memcpy(st, (u64[]){2 * groups, nt}, 16);
  b3(table, 32 * nt, "anchors", 7);
  char path[1024];
  R(k, (groups + cells - 1) / cells) {
    b3(b, 65 * items, &k, 8);
    R(i, cells) {
      u8 *cell = b + 32 * items + 66 * i;
      u16 j = *(u16 *)(cell + 64) % nt;
      memcpy(cell + 32, table + 32 * j, 32);
      memcpy(cell + 64, &j, 2);
      u32 m[16];
      memcpy(m, cell, 64);
      b3c(key, m, 0, 64, B3E | B3R, o);
      memcpy(b + 64 * i, o, 32);
      long at = k * cells + i;
      if (at < groups) memcpy(list + 64 * at, cell, 32), memcpy(list + 64 * at + 32, b + 64 * i + 32, 32);
    }
    sprintf(path, "%s/batch.%ld", v[4], k);
    write_file(path, b, 65 * items);
  }
  sprintf(path, "%s/statement", v[4]);
  write_file(path, st, 16 + 64 * groups + 32 * nt);
  return 0;
}
#endif

#ifndef NO_MAIN
int main(int c, char **v) {
  static Top T;
  if (c < 3) return 2;
  double t0 = now(), ms;
  const char *e = top_open(&T, v[2]);
  char hex[65];
  R(i, 32) sprintf(hex + 2 * i, "%02x", T.digest[i]);
  if (!e && getenv("PIN") && strcmp(hex, getenv("PIN"))) e = "not the pinned circuit digest";
  if (e) return printf("refused at load: %s\n", e), 3;
  if (!strcmp(v[1], "digest")) return puts(hex), 0;
  verify_init(&T);
  if (!strcmp(v[1], "verify") && c > 4) {
    double start = now() - t0;
    e = check(&T, v[3], v[4], c > 5 ? atoi(v[5]) : 1, &ms);
    printf("%s%s, %.2f ms (start-up %.0f ms, %.2f GB)\n", e ? "refused: " : "accepted", e ? e : "", ms, start, peak_gb());
    return !!e;
  }
  if (!strcmp(v[1], "serve")) {
    char a[1024], b[1024];
    puts("ready");
    for (fflush(stdout); scanf("%1023s %1023s", a, b) == 2; fflush(stdout)) {
      e = check(&T, a, b, 1, &ms);
      printf("%s%s, %.2f ms\n", e ? "refused: " : "accepted", e ? e : "", ms);
    }
    return 0;
  }
#ifndef VERIFIER_ONLY
  if (!strcmp(v[1], "prove") && c > 5) return prove(&T, c, v);
  if (!strcmp(v[1], "toy") && c > 6) return toy(&T, v);
#endif
  return 2;
}
#endif
