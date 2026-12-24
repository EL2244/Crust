// Prover and checker of one format of recursive step. It loads the format, then answers commands on standard input.
//   step format [verifier.pg [pads]]     the verifier is needed to check, and with the pad graph to prove under masks
//   p inputs out [secret]   proves; inputs holds the runs' inputs, repeated to fill the format; out = statement | proof.
//                           For the block proof, out = Cm, shift, key (160 bytes) | proof
//   c file [flips]          checks statement | proof
//   o file out            checks, and writes the values that the verifier's program exports
//   v list block [flips]    validates a block proof against a list of items
// Answers: "ok" or "bad", processor milliseconds, bytes, then attempts or accepted flips of one bit (from a fixed seed).
// "step d file" and "step f format" print digests.
#include "interface.h"
#include "blake3.h"
#include "programs.h"
#include "formats.h"
#include <sys/random.h>
#include <setjmp.h>
#include <signal.h>
#include <time.h>
#define R(i, n) for (long i = 0; i < (long)(n); i++)
#include "native.h"
void *gk_px(const Pg *), tabck(const Pg *, Pg **), tb_ndg(u8 *), ly_init(int), ly_trace(V *, const V *),
    ly_prove(Tr *, Wt *, F *), gk_init(Fm *), gk_prove(Tr *, const Pg *, const V *, const F *, Wt *, F *);
long gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);
int eb(Tr *, Wt *, F *, int), gk_wit(const Pg *, V *, const u8 *const *, F *, u8 *);
extern int Gord, Gpl, Gdup, pc_rk, gk_ch;
extern const u32 *ly_ct;
extern const u64 NDG[4];
extern V *gk_raw;
extern u32 *gk_dg;
extern void (*gk_k1)(F *), (*pc_kap)(F *);
extern F *pc_P, *pc_sl, pc_key[40];
extern long pc_k0;
extern double gk_tm[12];
static Fm f;
static Pg *P, *VP;
static V *IN;
static Wt w[6];
static F s[8 * 2048], *vw, er[128];
static u8 *out, *in[1024], ok[1024];
static long tries;
static double cpu(void) {
  struct timespec t;
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
  return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}
static u8 *rd(const char *n, long *z) {
  FILE *g = fopen(n, "rb");
  if (!g) return *z = 0, (u8 *)0;
  fseek(g, 0, 2);
  *z = ftell(g);
  rewind(g);
  u8 *p = aligned_alloc(64, *z + 4096 & -64);
  *z = fread(p, 1, *z, g);
  fclose(g);
  return p;
}
static FILE *wr(const char *n) {
  FILE *g = fopen(n, "wb");
  if (!g) perror(n), exit(3);
  return g;
}
static long run(const u8 *p) { return gk_run(VP, p, vw, vw + VP->nword, -1, er, -1); }
// the block prover's randomness: BLAKE3's output stream under a key, 1,024 bytes at a time
static u32 key[8];
static void stream(void *o, long n, u32 lane) {
  _Pragma("omp parallel for")
  R(i, (n + 1023) / 1024) {
    V k[8], m[16], r[16], t[16];
    R(j, 8) k[j] = _mm512_set1_epi32(key[j]);
    R(j, 16) m[j] = _mm512_set1_epi32(j ? 0 : lane);
    b3c16(k, m, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(16 * i)), 64, B3S | B3E | B3R | B3K, r, r + 8);
    b3t16((u8 *)r, 64, t);
    memcpy((u8 *)o + 1024 * i, t, n - 1024 * i < 1024 ? n - 1024 * i : 1024);
  }
}
// The verifier holds each value as a public part plus a form in the pads. The graph of these forms is read backward, with
// the verifier's own values on the transcript so far, to get the weight of each pad in the merged residual.
static void dual(int pl, F *k) {
  run(out);
  const F *fv = vw + VP->nword;
  const u32 *d = gk_dg, *p = d + 5 + 2 * d[3];
  F *c = calloc(16, d[4]), y;
#define TERMS(x) \
  for (u32 n = *p++; n--; p += 5) memcpy(&y, p + 1, 16), c[*p] ^= fm(y, x);
  TERMS(pl == 1 ? F1 : F0)
  TERMS(pl == 2 ? F1 : F0)
  for (long i = d[4]; i--;) {
    const u32 *q = p;
    p += 5;
    if (*q == 5) abort(); // packed layers under masks are not used
    if (*q < 3 && pl == 1) k[q[3]] ^= c[i];
    if (*q == 3 && pl == 2) k[q[1]] ^= c[i];
    R(t, q[4]) {
      F x = fm(c[i], fv[*p++]);
      TERMS(x)
    }
  }
  free(c);
}
static void dual1(F *k) { dual(1, k); }
static void dual2(F *k) { dual(2, k); }
static void init(void) {
  fm_set(&f, -1);
  Gpl = f.pl;
  Gord = Gdup = 0;
  KQ = f.h[5];
  ly_init(1);
  gk_init(&f);
  ly_ct = P->ct;
  fm_set(&f, 1);
  R(i, 6) w[i].top = calloc(16, GnU + 8);
  out = big(16 * f.ns + (2 << 20));
  poolz = poolz + 4095 & -4096L;
  pool_ = big(poolz + ((long)(GCL << GNH) + 4) * TS * 64);
  IN = big(INBYTES(GLN));
  gk_raw = (V *)(pool_ + poolz);
  pc_pool();
  if (f.mask) {
    pc_P = big(16L * CH << GLN + 5);
    tr_pad[1] = big(P->nin); // an aligned copy of the pads at the end of the input
    tr_pad[2] = pc_P + 256 * (GnU - 1);
    if (f.cs) pc_sl = big(80L * f.h[9] << f.h[10]);
    in[0] = big(P->nin + 64);
    gk_k1 = dual1;
    pc_kap = dual2;
  }
}
#ifdef HOOKS
#include "cheats.h"
#endif
// The provers abort on a challenge that they cannot use (refusals.py lists these). We then start again, with fresh masks
// or with a salt in a committed word that no form reads.
static sigjmp_buf again;
static void stopped(int s) { siglongjmp(again, 1); }
static void salt(void) {
  long h = 0;
  R(i, P->nword) h += P->loc[i] % 4096 - 20 < 32u;
  V *o = BLK(IN, 4 * GnEu + P->H - 1, 0) + 2046;
  if (h < 8192L * P->H) ((u64 *)o)[7] = tries - 1;
}
static long prove(const u8 *x, long n, const char *secret) {
  long z = P->nin - (f.mask ? 16 * (gk_dg[0] + 2) : 0), hd = 16 * f.ns;
  double tm[8] = {cpu()};
  if (n < z || n % z) return 0;
  F *st = (F *)out;
  signal(SIGABRT, stopped);
  tries = 0;
  sigsetjmp(again, 1);
  while (++tries < 99) {
    if (f.mask) { // fresh bytes, the prover's secret if it has one, the format and the witness
      u8 b[128] = {0};
      if (getrandom(b, 32, 0) != 32) exit(9);
      if (secret) b3(b + 32, 32, secret, strlen(secret));
      memcpy(b + 64, f.fd, 32);
      b3(b + 96, 32, x, z);
      b3(key, 32, b, 128);
      memcpy(*in, x, z);
      stream(*in + z, P->nin - z, 0);
      memcpy(tr_pad[1], *in + z, P->nin - z);
      stream(pc_P, 16 * pc_k0, 1);
      R(u, 5) stream(BLK(IN, u < 4 ? u - 4 : GnU - 5, 0), 2048 * 64, 2 + u);
      if (f.cs) stream(pc_key, 16 * 37, 7), stream(pc_sl, 80L * f.h[9] << f.h[10], 8);
    } else
      R(k, 1 << f.g) in[k] = (u8 *)x + k % (n / z) * z;
    memset(out, 0, VP ? VP->nin + 64 : hd);
#ifdef HOOKS
    if (getenv("TABLE")) false_table(Q0 ? Q0 : P, atoi(getenv("TABLE")));
#endif
    int bad = gk_wit(P, IN, (void *)in, st, ok);
#ifdef HOOKS
    if (getenv("FORCE")) bad = 0, gk_ch = atoi(getenv("FORCE"));
#endif
    if (bad) break;
    if (!f.mask) salt();
    tm[1] = cpu();
    ly_trace(IN, gk_raw);
#ifdef HOOKS
    if (getenv("CALL")) false_call(st, atoi(getenv("CALL")));
#endif
    tm[2] = cpu();
    Tr t;
    tr_init(&t, out + hd, 2 << 20, 0);
    extern u32 tr_n0;
    tr_n0 = tr_pl = tr_np[1] = tr_np[2] = pc_rk = 0;
    pc_commit(&t, IN);
    tm[3] = cpu();
    F d[16];
    R(i, 16) d[i] = uf(i);
    g_dig(st, f.ns, f.rank, (u8 *)d);
    tr_pub(&t, d, 256);
    tr_pl = !!f.mask;
    ly_prove(&t, w + 2, s + 4096);
#ifdef HOOKS
    if (getenv("STOP") && tries <= atoi(getenv("STOP"))) abort();
#endif
    tm[4] = cpu();
    gk_prove(&t, P, IN, st, w, s);
    tm[5] = cpu();
    eb(&t, w, s, 1);
    pc_open(&t, IN, w);
    tm[6] = cpu();
    long m = t.n;
    tr_free(&t);
    if (getenv("VERB"))
      fprintf(stderr, "witness %.0f trace %.0f commit %.0f layers %.0f program %.0f open %.0f\n", tm[1] - tm[0],
              tm[2] - tm[1], tm[3] - tm[2], tm[4] - tm[3], tm[5] - tm[4], tm[6] - tm[5]);
#ifdef HOOKS
    if (getenv("FAIL")) pc_rk |= tries <= atoi(getenv("FAIL"));
#endif
    if (!pc_rk) return signal(SIGABRT, SIG_DFL), hd + m; // after a failed test of the challenges nothing is sent
  }
  signal(SIGABRT, SIG_DFL);
  return 0;
}
static u64 rs = 88172645463325252ULL;
static u64 rn(void) {
  rs ^= rs << 13;
  rs ^= rs >> 7;
  rs ^= rs << 17;
  return rs * 0x2545F4914F6CDD1DULL;
}
static long validate(const u8 *l, long n, const u8 *b, long z) {
  static u8 *x;
  if (!x) x = big(VP->nin + 64);
  if (!f.mask || f.ns != B_WORDS || z != VP->nin - 64 || n % 32) return 1;
  challenge(b, l, n / 32, (F *)x + B_GAMMA);
  fingerprint((F *)x + B_GAMMA, l, n / 32, (F *)x + B_PI);
  memcpy(x + 64, b, z);
  return run(x);
}
static int hex(const u8 *d) {
  R(i, 32) printf("%02x", d[i]);
  puts("");
  return 0;
}
int main(int c, char **v) {
  long n, z;
  u8 d[32];
  setbuf(stdout, 0);
  f_init();
  if (c < 2 || c < 3 && !v[1][1]) return puts("step format [verifier.pg [pads]]"), 2;
  if (!strcmp(v[1], "d")) {
    u8 *p = rd(v[2], &n);
    if (!p) return perror(v[2]), 3;
    b3(d, 32, p, n);
    return hex(d);
  }
  if (!strcmp(v[1], "f")) {
    fm_load(&f, v[2]);
    return hex((u8 *)f.fd);
  }
  fm_load(&f, v[1]);
  P = f.P[0];
  tb_init();
  tb_ndg(d);
  if (memcmp(d, NDG, 32)) return puts("gate tables differ"), 6;
  R(i, TMAX)
    if (f.low[i]) tb_prog(i, f.low[i]);
  if (c > 2) {
    VP = pg_load(v[2]);
    tabck(VP, f.low);
    if (memcmp(VP->pad + 4, f.fd, 32) || !strchr("mv", VP->ty->k)) return puts("program is for another format"), 6;
    ty_walk(VP, f.low);
    ty_recount();
#ifdef HOOKS
    if (!getenv("DEL"))
#endif
      if (*VP->ty->z) return puts("type: deleted check"), 10;
    if (!reg("check", VP->dg, 0)) return puts("verifier program is not pinned"), 4;
    gk_px(VP);
    vw = big(16L * (VP->nword + VP->nform + 4));
  }
#ifdef HOOKS
  tr_lazy = !!getenv("LAZY");
  ly_mend = !!getenv("WIRES");
  if (getenv("EMPTY")) empty(getenv("EMPTY"));
  other_format();
#endif
  if (c > 3) gk_dg = (u32 *)rd(v[3], &n);
  puts("ready");
  char l[999], a[3][300], k;
  for (int up = 0; fgets(l, 999, stdin);) {
    int m = sscanf(l, "%c %299s %299s %299s", &k, a[0], a[1], a[2]) - 1;
    if (m < 1) *a[0] = 0;
    if (k == 'p' && !up++) init();
    u8 *x = rd(a[0], &n), *y = 0;
    long r = 0, fl = 0;
    double t = cpu();
    if (k == 'p' && x && m > 1) {
      r = prove(x, n, m > 2 ? a[2] : 0);
      t = cpu() - t;
      long o = f.mask && f.ns == B_WORDS ? 64 : 0;
      FILE *g = wr(a[1]);
      if (r) fwrite(out + o, 1, r -= o, g);
      fclose(g);
    } else if (k == 'c' && x && VP) {
      r = n == VP->nin && !run(x) ? n : 0;
      t = cpu() - t;
      if (r && m > 1)
        R(i, atoi(a[1])) {
          long j = rn() % n;
          u8 b = 1 << rn() % 8;
          x[j] ^= b, fl += !run(x), x[j] ^= b;
        }
    } else if (k == 'o' && x && VP && m > 1) {
      r = n == VP->nin && !run(x) ? n : 0;
      t = cpu() - t;
      FILE *g = wr(a[1]);
      for (u32 j = 1; r && j < VP->npub; j++)
        R(i, VP->nword)
          if (VP->loc[i] % 4096 == 52 + j) fwrite(vw + i, 16, 1, g);
      fclose(g);
    } else if (k == 'v' && x && VP && m > 1 && (y = rd(a[1], &z))) {
      t = cpu();
      r = validate(x, n, y, z) ? 0 : z;
      t = cpu() - t;
      if (r && m > 2)
        R(i, atoi(a[2])) {
          long j = rn() % z;
          u8 b = 1 << rn() % 8;
          y[j] ^= b, fl += !validate(x, n, y, z), y[j] ^= b;
        }
    }
#ifdef HOOKS
    if (k == 't' && x && m > 1) r = trace(x, a[1]);
    if (k == 'x' && x && VP && m > 1) r = mend(x, n, a[1]), t = cpu() - t;
#endif
    printf("%s %.2f %ld %ld\n", r ? "ok" : "bad", t, r, k == 'p' ? tries : fl);
    free(x);
    free(y);
  }
}
