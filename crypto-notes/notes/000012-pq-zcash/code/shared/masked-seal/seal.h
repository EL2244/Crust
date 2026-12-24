// The masked seal: types and interfaces shared by prover and verifier.
#ifndef SEAL_H
#define SEAL_H
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wunused-variable"
#include <setjmp.h>
#include "field.h"
#include "field8.h"
typedef uint32_t u32;
typedef struct { u64 w[4]; } Dg;

// ---- formats (Sections S1 and S3) ----
typedef struct { int R, nv, np, t, gq, gf, r0; u64 N, k; } Level;   // gf leaves out the margin X; r0 only at the last level
typedef struct {
  int id, n, X;                 // number, slots, margin
  int LN, hb, jj, NU, PB, MU, blk, ub;   // lg slots, bits of p' less 5, max(0, 7 - LN), units a block, bits of p, mask units, blocks, bits of (row, place in unit)
  int nlv; Level lv[4];
} Format;
#define LOW 1024
#define PADS 2048
#define RING (LOW + PADS)

// ---- the hash G and the transcript (Section S2): hash.c ----
static inline u64 tag(u64 kind, u64 tree, u64 ht, u64 j, u64 g, u64 ix) { return kind | tree << 4 | ht << 8 | j << 16 | g << 24 | ix << 32; }
void G(const u64 in[16], u64 out[8]);          // in = tag, chaining value, data
void G8(const V in[16], V out[8]);             // eight calls, one in each 64-bit lane
void G8d(const V in[16], V out[4]);            // the same, digests only
Dg tree96(int kind, const u8 *b, size_t len);  // root of the tree with 96-byte leaves (kinds 6 and 7)
typedef struct {
  int prover;                   // writes the proof if set, else reads it
  u8 *b; size_t pos, len;       // the proof, after the salt
  Dg sid, st; u32 step;         // session id, state, number of the next step
  u64 q[8]; int nq;             // waiting lanes
  int stop; u64 budget;         // prover: a failed test, and what is left of the cap on grinding
  jmp_buf out;                  // prover: end of the attempt; verifier: rejection
} Tr;
void tr_start(Tr *, Dg sid);
void tr_bytes(Tr *, void *p, size_t n);        // write or read, with no hashing
void tr_absorb(Tr *, const F *w, int n);       // hash, with no bytes in the proof
void tr_words(Tr *, F *w, int n);              // both
void tr_root(Tr *, Dg *root, int tree, int height);
void tr_draw(Tr *, int g, F *c, int n);        // n challenges behind g grinding bits
static inline F tr_coin(Tr *t, int g) { F c; tr_draw(t, g, &c, 1); return c; }
static inline void tr_check(Tr *t, int ok) { if (!ok) longjmp(t->out, 1); }   // the verifier's checks; the prover makes them too
static inline void tr_test(Tr *t, int ok) { if (!ok) t->stop = 1; }           // the prover's tests: the next write ends the attempt

// ---- a claim: a word and a linear form on the pads ----
typedef struct {
  F v; int j;                   // public part, next pad
  int n, ns; struct { int pad, epoch; F c; } e[2 * PADS]; F s[2 * PADS];   // entries, and the factors applied since
  const F *pi;                  // prover: the row pi
} Claim;
static inline void cl_add(Claim *c, F x) { c->v = fx(c->v, x); }
static inline void cl_scale(Claim *c, F x) { c->v = fm(c->v, x); if (c->ns < 2 * PADS) c->s[c->ns++] = x; }
static inline void cl_on(Claim *c, int pad, F a) { if (c->n < 2 * PADS) { c->e[c->n].pad = pad; c->e[c->n].epoch = c->ns; c->e[c->n++].c = a; } }
static inline void cl_take(Claim *c, F a, F m) { c->v = fx(c->v, fm(a, m)); cl_on(c, c->j++, a); }
// send n true words under the next pads (prover), or read them; m holds the sent words afterwards
static inline void cl_send(Tr *t, Claim *c, F *m, int n) { if (t->prover) for (int i = 0; i < n; i++) m[i] = fx(m[i], c->pi[LOW + c->j + i]); tr_words(t, m, n); }
// sum round (a = y) or cross round (a = 0), after m was sent and y drawn
static inline void cl_quad(Claim *c, F y, F a, const F *m) { cl_scale(c, y); cl_take(c, F1, m[0]); cl_take(c, fx(a, fs(y)), m[1]); }
void cl_form(const Claim *c, F lam[PADS]);     // the form, written out

// ---- the committed table and its opening (steps 0 and 7 to 9): commit.c, open.c ----
typedef struct { u64 (*f)[64]; F *pi; } Table;   // place I of f is a column of 128 symbols, in the byte order of Section S2
// the weight Omega = sum over t of eq(pt[t], (row, place in unit)) h[t][unit], and the challenges of the ring switch
typedef struct { F sg[33]; F pt[2][24]; F *h[2]; int nh; } Weight;
typedef struct Commit Commit;
void masks(const Format *, Table *, const u64 k2[8], Dg sid);            // low, pad and ring places of f, and pi
Commit *commit0(Tr *, const Format *, const Table *);                    // step 0 and the constant words; no table for the verifier
// steps 7 to 9; prover: X[t][rho][c] = sum over places I of eq(pt[t] + 7, I in unit) h[t][unit] f(c, rho, I)
void opening(Tr *, const Format *, Commit *, Claim *, const Weight *, F (*X)[128][32]);
void commit_free(Commit *);
u64 grind_budget(const Format *);
// the derived numbers of a format; lv = (folds, less 7 at level 0; N / 2^(nu - 4); t; gq; gf; samples; seed pairs) for each level
void format_fill(Format *, int id, int n, int X, int hb, int positions, int nlv, const u32 lv[][7]);
// the prover's keys (Section 6): keys.c
void key1(u64 k1[8], int attempt, const u8 o[56], const u8 secret[32], Dg code);
void key2(u64 k2[8], const u64 k1[8], Dg sid, Dg dg);
void dg_chain8(const V *lanes, int n, V out[4]);   // the chains of eight slots over n lanes each
Dg dg_join(const Dg *slot, int n);
Dg code_digest(const u8 *b, size_t len);
int level_test(const Format *, int l, const u64 advice[5]);              // Lemma 3, in integers
extern F SYM[32];                                                        // the basis e_c of B
void seal_init(void);
// With -DWITH_LANE a slot holds one program, the list holds one item a group, and a lane takes the place of step 1's draw. It returns the
// challenges of that draw, and the claim sum over slots and lane words of weight[word] sum_z bit[z] (bit z of the word) = v.
#ifdef WITH_LANE
enum { ITEMS = 1 };
int lane_load(const u8 *section, size_t len, const u32 **lanes);   // the number of words; lanes of In, then of Out
V *lane_words(int LN);                                             // prover: word i of slots 8 g to 8 g + 7 goes to entry (i << LN - 3) + g
int lane_draw(Tr *, int LN, int n, int X, F *w, F *v, F *weight, F *bit, E *totals);
#else
enum { ITEMS = 2 };
#endif
#ifdef PROFILE   // time since the last mark
static u64 lap0;
#define LAP(name) (fprintf(stderr, "  %-12s %7.1f ms\n", name, lap0 ? (nanos() - lap0) / 1e6 : 0), lap0 = nanos())
#else
#define LAP(name)
#endif
// A cheating prover, for tests: CHEAT names one false message, and AT the level, fold or draw where it is sent.
enum { SKIP_GRINDING = 1, LONG_NONCE, FALSE_VALUE, FALSE_SLOPE, OTHER_TABLE, FALSE_PRODUCT, FALSE_ROW, CHEATS };
#ifdef TEST
static int CHEAT, AT;
#define CHEATS_AT(c, at) (t->prover && CHEAT == (c) && AT == (at))
static int applies(const Format *f) {   // in steps 0 and 7 to 9
  int g = AT == 2 + f->X; for (int l = 0; l < f->nlv; l++) g |= AT == f->lv[l].gq || AT == f->lv[l].gf + f->X;
  switch (CHEAT) {
    case SKIP_GRINDING: return g;
    case LONG_NONCE: return g && AT < 24;
    case FALSE_VALUE: case OTHER_TABLE: return AT < f->nlv - 1;
    case FALSE_SLOPE: return AT < 8 || (AT % 8 && AT / 8 < f->nlv - 1 && AT % 8 < f->lv[AT / 8].R);
    default: return !AT; }
}
#else
#define CHEATS_AT(c, at) 0
#endif
static inline int lg(u64 n) { return n <= 1 ? 0 : 64 - __builtin_clzll(n - 1); }
// eq table, first challenge = low bit
static void eqlo(const F *r, int n, F *o) { o[0] = F1; for (int t = 0; t < n; t++) for (int i = 0; i < 1 << t; i++) { F x = fm(o[i], r[t]); o[(1 << t) + i] = x; o[i] = fx(o[i], x); } }
#endif
