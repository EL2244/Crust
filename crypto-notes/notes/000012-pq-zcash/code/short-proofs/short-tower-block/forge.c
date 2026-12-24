// forge CIRCUIT STATEMENT OUT BATCH : a false proof for a format 0 that opens only two columns of the table.
// The first listed part is changed, so that no item hashes to it and the claim on the folded row is false. The prover adds to that row a word that
// repairs the claim, is 0 at the samples, and vanishes on 2^13 points in each half of the code. It then tries nonces
// until both columns fall among those points.
#include "verify.c"
#include "prove.h"
u8 *read_file(const char *, long *);
void write_file(const char *, const void *, long);
int read_statement(const char *, Statement *, u8 *);
static int armed;
static long tried;
static Top T;
static Statement s;
static u8 proof[MAX_PROOF + 64];

// the verifier's claim before the eighth fold, from the bytes sent so far
static F claim(void) {
  Run *r = aligned_alloc(64, sizeof *r + 63 & -64);
  start(r, &T, 0, &s);
  r->b = proof + 32, r->at = 0, r->len = MAX_PROOF;
  memcpy(r->state, g_sid, 32);
  front(r);
  middle(r);
  F v = r->folded;
  free(r);
  return v;
}

static void repair(int what, const F *row, long n) {
  if (what != 1) return;
  const F *m = tr_log + tr_nlog - 17;
  F a[15][16], c = point(64) ^ F1, *chi = (F *)row;
  // word i is X_(16384 + 400 i) + c X_(8192 + 400 i)
  R(i, 15) {
    long u = 16384 + 400 * i, v = u - 8192;
    R(p, SAMPLES) a[p][i] = eq_index(pc_samples[p] + 7, 17, u) ^ fm(c, eq_index(pc_samples[p] + 7, 17, v));
    a[14][i] = pc_weights[u] ^ fm(c, pc_weights[v]);
  }
  R(p, SAMPLES) a[p][15] = F0;
  a[14][15] = quad(claim(), m, m[16]) ^ fdot(pc_weights, chi, n);
  R(i, 15) {
    int p = i;
    while (p < 15 && fz(a[p][i])) p++;
    if (p == 15) top_stop("singular system");
    F t[16], x = finv(a[p][i]);
    R(j, 16) t[j] = fm(x, a[p][j]), a[p][j] = a[i][j];
    memcpy(a[i], t, sizeof t);
    R(k, 15)
      if (k != i) {
        x = a[k][i];
        R(j, 16) a[k][j] ^= fm(x, t[j]);
      }
  }
  R(i, 15) chi[16384 + 400 * i] ^= a[i][15], chi[8192 + 400 * i] ^= fm(c, a[i][15]);
  armed = 1;
}
static long pick(const u64 *call, int bits, long n, long least) {
  if (!armed || n != 3 + SAMPLES) return least;
  armed = 0;
  u64 m[16], o[8];
  memcpy(m, call, 128);
  for (m[11] = least; m[11] >> 8 * NONCE_BYTES(bits) == 0; m[11]++) {
    g_call(m, o);
    if (o[6] & (1ULL << bits) - 1) continue;
    m[0] += 1 << 16, g_call(m, o), m[0] -= 1 << 16;
    tried++;
    if (!(o[2] & 0x0007e0000007e000)) return m[11];
  }
  return -1;
}
int main(int c, char **v) {
  static u8 salt[32];
  long n = 0;
  const char *why;
  if (c < 5 || top_open(&T, v[1]) || !read_statement(v[2], &s, salt) || T.format->level->queries != 2) return 2;
  verify_init(&T);
  prove_init(&T, 0);
  u8 *batch = read_file(v[4], &n);
  u8 *cell = batch + n - (33 << T.lb), *list = (u8 *)s.list;
  while (memcmp(cell, list, 32)) cell += 66;
  *cell ^= 1, *list ^= 1;
  Secret k = {{1}};
  printf("honest prover: %s\n", top_prove(&s, salt, (const u8 *[]){batch}, 1, &k, proof, &why) ? "proof" : why);
  prove_hooks.force = 1, pc_watch = repair, tr_nonce = pick;
  while (!(n = top_prove(&s, salt, (const u8 *[]){batch}, 1, &k, proof, &why))) k.fresh[0]++;
  why = top_verify(&T, 0, &s, proof, n);
  printf("forger, after %ld draws of the columns: %s\n", tried, why ? why : "accepted");
  write_file(v[3], proof, n);
}
