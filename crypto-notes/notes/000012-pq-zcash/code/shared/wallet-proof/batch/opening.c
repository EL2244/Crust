// The batch format, the commitment and step 5 (end batching), on the commitment of ../../proof-node/batch.
#include "interface.h"
#include "programs.h"
#include "formats.h"

typedef struct {
  int g, live, tiles, margin;
  long words;
  char program[128];
} Shape; // as in params.h

// The globals that commit.c reads
int CH, KQ, Gg, Ga[2] = {1}, GnEu, GnU, GLN, GNH, GCL, C0, C1, H0, H1, GNL = 1;
u8 *pool_;
size_t poolz;
extern F pc_xi[6], pc_s32[32];
extern const F *pc_s;

int CH_, CL_, LCP_, kb_ch;
F kb_u[2][2048], kb_s[2][2048];
static V *table; // the committed lanes, 32 to a slot
static Wt claim[2];

static void eq_table(const F *r, int n, F *o) {
  o[0] = F1;
  for (int t = 0; t < n; t++)
    for (int i = (1 << t) - 1; i >= 0; i--) {
      F x = fm(o[i], r[t]);
      o[2 * i] = fx(o[i], x);
      o[2 * i + 1] = x;
    }
}

static void set_shape(const Shape *s, const char *levels, int prover) {
  f_init();
  g_rank = 1;
  Gg = s->g;
  GnU = CH_ = s->tiles;
  CL_ = s->live;
  for (LCP_ = 0; 1 << LCP_ < s->tiles;) LCP_++;
  long blocks = (long)s->tiles << s->g;
  for (GLN = 8; blocks > 2L << GLN;) GLN++;
  CH = blocks + (1 << GLN - 3) - 1 >> GLN - 3;
  pc_init(GLN, s->margin, levels, prover);
}

// The file is a format record of 1,024 bytes and a tag block of 64. FD hashes a name, the network, the branch, the
// levels with the digest of the circuit's other files, the numbers, and the digests of program and schedule.
void format_write(const Shape *s, const char *levels, const u8 *digests, const u8 *files, const u8 *tag,
                  const char *out) {
  static Fm f;
  set_shape(s, levels, 0);
  f.rank = f.nl = 1;
  f.g = s->g;
  f.gx = s->margin;
  f.neu = s->live;
  f.nU = s->tiles;
  f.ns = s->words;
  pc_hdr(f.h);
  memcpy(f.h + 72, files, 32);
  struct {
    char name[32];
    u64 net, branch;
    int h[80], q[16];
    u8 d[64];
  } b = {"pq/proof/node/fmt-k", reg1("net"), reg1("branch")};
  memcpy(b.h, f.h, 320);
  memcpy(b.q, &f, 64);
  memcpy(b.d, digests, 64);
  b3(f.fd, 32, &b, sizeof b);
  strncpy(f.sh, s->program, 127);
  FILE *o = fopen(out, "wb");
  fwrite(&f, sizeof f, 1, o);
  fwrite(tag, 64, 1, o);
  fclose(o);
  printf("levels");
  for (int l = 0; l < f.h[4]; l++) {
    int *q = f.h + 8 + 8 * l;
    printf(" | n %ld t %d g %d, %d samples %d", (long)q[1] << q[2], q[3], q[4], q[5] + s->margin, q[6]);
  }
  printf(" | last %d, least bits %.2f\nFD ", f.h[5], pc_bits);
  for (int i = 0; i < 32; i++) printf("%02x", ((u8 *)f.fd)[i]);
  puts("");
}

// The levels as pc_init reads them, from a record: a level without samples is decoded uniquely.
static void levels_of(const Fm *f, char *s) {
  for (int l = 0; l < f->h[4]; l++) {
    const int *q = f->h + 8 + 8 * l;
    s += sprintf(s, "(%d,%d,%d,%d)", q[0], l ? __builtin_ctz(q[1]) - LCP : q[1], q[4],
                 q[5] + (q[7] ? 200 : q[6] ? 0 : 100));
  }
}

// Sets the levels up for a shape. With prover set, it also allocates the commitment. h gets the numbers of the levels.
void shape_open(const Shape *s, const char *levels, int prover, int *h) {
  setenv("KEEP", "1", 0);
  set_shape(s, levels, prover);
  pc_hdr(h);
  if (!prover) return;
  for (int i = 0; i < 2; i++) claim[i].top = calloc(16, 64);
  poolz = poolz + 4095 & -4096L;
  pool_ = big(poolz);
  table = big(INBYTES(GLN));
  pc_pool();
}

void format_open(const char *file, int prover, Shape *s) {
  static Fm f;
  FILE *g = fopen(file, "rb");
  if (!g || fread(&f, sizeof f, 1, g) != 1) printf("no format in %s\n", file), exit(1);
  fclose(g);
  *s = (Shape){f.g, f.neu, f.nU, f.gx, f.ns};
  memcpy(s->program, f.sh, 127);
  char levels[256];
  int h[80];
  levels_of(&f, levels);
  shape_open(s, levels, prover, h);
  if (memcmp(h, f.h, 4 * 72)) puts("the levels of the format are not those that the solver finds"), exit(1);
  memcpy(g_fd, f.fd, 32);
}

// IN holds the given number of groups of eight copies, and the others repeat them.
void batch_commit(Tr *t, const V *IN, long groups) {
#pragma omp parallel for
  for (long g = 0; g < 1 << Gg; g++) {
    for (int u = 0; u < GnU; u++) {
      V *d = BLK(table, u, g);
      const V *s = IN + (g % groups * GnU + u) * 1600;
      for (int h = 0; h < 64; h++)
        for (int i = 0; i < 25; i++) _mm512_stream_si512(d + 32 * h + i, s[25 * h + i]);
    }
    _mm_sfence();
  }
  pc_commit(t, table);
}

// The layers' weights: 24 coordinates of a point, then 512 weights within a tile
static void take_claim(Wt *w, const F *from) {
  memcpy(w->rl, from, 16 * Gg);
  eq_table(from + Gg, LCP_, w->top);
  memcpy(w->in, from + 24, 8192);
}

// Step 5 on the two claims that sb_prove leaves in kb_u and kb_s
void batch_open(Tr *t, const void *w1, const void *w2) {
  static F S[2][2048], e[64];
  F mu = tr_ch(t, 0), m[2], xi[11], *s = kb_s[0];
  take_claim(claim, w1);
  take_claim(claim + 1, w2);
  memset(claim[1].top + CL_, 0, 16 * (64 - CL_));
  for (int k = 0; k < 2; k++) memset(kb_u[k] + 1600, 0, 16 * 448);
  for (int i = 0; i < 1600; i++) kb_u[1][i] = fm(kb_u[1][i], mu);
  memcpy(S, kb_s, sizeof S);
  for (int i = 0; i < 11; i++) {
    int half = 1024 >> i;
    m[0] = m[1] = F0;
    for (int k = 0; k < 2; k++)
      for (int j = 0; j < half; j++) {
        m[0] ^= fm(kb_u[k][j], S[k][j]);
        m[1] ^= fm(kb_u[k][j] ^ kb_u[k][j + half], S[k][j] ^ S[k][j + half]);
      }
    tr_send(t, m, 2);
    xi[i] = tr_ch(t, 1);
    for (int k = 0; k < 2; k++)
      for (int j = 0; j < half; j++) {
        kb_u[k][j] ^= fm(xi[i], kb_u[k][j] ^ kb_u[k][j + half]);
        S[k][j] ^= fm(xi[i], S[k][j] ^ S[k][j + half]);
      }
  }
  m[0] = S[0][0];
  m[1] = S[1][0];
  if (kb_ch >= 2) m[0] ^= kb_u[1][0], m[1] ^= kb_u[0][0];
  tr_send(t, m, 2);
  F nu = tr_ch(t, 0);
  for (int i = 0; i < 1600; i++) s[i] ^= fm(nu, kb_s[1][i]);
  for (int i = 0; i < CL_; i++) claim[1].top[i] = fm(nu, claim[1].top[i]);
  // The six coordinates outside a symbol, and the 32 values inside one
  F outside[6] = {xi[0], xi[1], xi[2], xi[5], xi[6], xi[7]};
  for (int i = 0; i < 6; i++) pc_xi[i] = outside[5 - i];
  eq_table(outside, 6, e);
  pc_s = s;
  for (int c = 0; c < 32; c++) {
    F x = F0;
    for (int g = 0; g < 64; g++) x ^= fm(e[g], s[64 * (g / 8 * 4 + c / 8) + g % 8 * 8 + c % 8]);
    pc_s32[c] = x;
  }
  if (kb_ch == 3) { // the shift of the closing values moves into the first of the 32 values
    F inside[5] = {xi[3], xi[4], xi[8], xi[9], xi[10]};
    eq_table(inside, 5, e);
    pc_s32[0] ^= fm(kb_u[1][0] ^ fm(nu, kb_u[0][0]), finv(e[0]));
  }
  tr_send(t, pc_s32, 32);
  pc_open(t, table, claim);
}
