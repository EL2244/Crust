// The block proof: formats, statements, and the interfaces of verifier and prover. Include after interface.h.
#ifndef TOP_H
#define TOP_H
#include "programs.h"
enum {
  PAD_SLOTS = 936,  // 28 triples (pad, pad, product), then 852 single pads
  PAD_TRIPLES = 28,
  PAD_INPUTS = 910, // words that the prover chooses: the pads, and the two factors of the free product
  ROW_PADS = 256,   // places of the last segment, where the row P holds the later pads
  KEY_WORDS = 37,   // the Hankel matrix of the coset columns
  SALT_WORDS = 5,
  COLUMN_WORDS = 38, // 32 words of symbols, the value of P, the salt
  MAX_LEVELS = 9,
  MAX_QUERIES = 128,
  SAMPLES = 14,
  LOG_WORDS = 1 << 13,
  MAX_PROOF = 1 << 18
};
#define NONCE_BYTES(bits) (((bits) + 15) / 8)

// One record of the format section, 448 bytes.
typedef struct {
  u32 fold, cosets, log_coset, queries, query_bits, fold_bits, samples, zero;
} Level;
typedef struct {
  u32 g, three, one, live;             // 2^g clients; live = 1: list by live bits, 0: by position
  u32 margin, chunks, fb0, ln, levels; // extra ground bits; message = chunks * 2^(ln + 5) places
  u32 last, g2, one2;                  // length of the last vector
  Level level[MAX_LEVELS];
  char shape[112];
} Format;

typedef struct {
  Pg *P;
  const Format *format;
  int formats, first; // first = number of the first of these formats in the circuit file
  int lb, la;         // 2^lb items a batch, 2^la anchors
  int bounded;        // each cell has a public bound on the index of its anchor
  u8 digest[32];
  void *constants; // the calls' constants, as the verifier reads them
} Top;

// n items, then nt anchors, 32 bytes each
typedef struct {
  const u8 *list;
  long n, nt;
} Statement;

// With bounds, the nt words after the items may end in a mark of ones. They are then a full table, 16 bits for each
// cell and the mark. Without the mark, every bound is the last anchor.
static inline int marked(const Top *T, const Statement *s) {
  const u64 *last = (const u64 *)(s->list + 32 * (s->n + s->nt - 1));
  return T->bounded && !~(last[0] & last[1] & last[2] & last[3]);
}
static inline long anchors(const Top *T, const Statement *s) { return s->nt - (marked(T, s) ? (s->n + 31) / 32 + 1 : 0); }
static inline int table_fits(const Top *T, const Statement *s) {
  long na = s->nt < 1 ? 0 : anchors(T, s);
  return na >= 1 && (marked(T, s) ? na == 1 << T->la : na <= 1 << T->la);
}
static inline u32 bound(const Top *T, const Statement *s, long cell) {
  long na = anchors(T, s);
  const u8 *b = s->list + 32 * (s->n + na) + 2 * cell;
  return na < s->nt ? b[0] | b[1] << 8 : na - 1;
}

static inline int log2_up(long n) {
  int k = 0;
  while (1L << k < n) k++;
  return k;
}
static inline int units(const Top *T, const Format *f) { return 4 * T->P->C + T->P->H + (3 >> f->g) + 2; }
static inline int unit_shift(const Format *f) { return (3 >> f->g) + 1; }
static inline long room(const Top *T, const Format *f) {
  return (f->live ? 2L + (f->g > 0) : 4L) << f->g + T->lb - 2;
}
// the first format with room for n items, or -1
static inline int least_format(const Top *T, long n) {
  for (int i = 0; i < T->formats; i++)
    if (n <= room(T, T->format + i)) return i;
  return -1;
}

// load.c: from a circuit file, or from a folder of parts (top.fmt, top.prog). 0, or what is wrong
const char *top_open(Top *T, const char *path);
const char *top_read(Top *T, const u8 *file, size_t bytes);

// verify.c: proof = salt (32 bytes) | transcript. 0 = accepted, otherwise the first reason
void verify_init(Top *T);
const char *top_verify(const Top *T, int format, const Statement *s, const u8 *proof, long bytes);
// the prover replays its own log to learn how its pads are weighted
void replay_start(const Top *T, int format, const Statement *s, const F *log);
void replay_front(F *weights, F *beta_list); // PAD_SLOTS weights, and the power of beta on the list's claim
void replay_middle(F *weights);              // ROW_PADS weights
extern int verify_skip;                      // tests: a check that the verifier leaves out

// prove.c
typedef struct {
  u8 seed[32], fresh[32];
} Secret;
void prove_init(const Top *T, int format);
// batches: m records (items | proof | 66 bytes a cell). Returns the length, or 0 with *why set
long top_prove(const Statement *s, const u8 *salt, const u8 *const *batch, int m, const Secret *k, u8 *proof,
               const char **why);
void top_stop(const char *why); // ends the attempt

// transcript.c
extern F *tr_pairs, tr_log[LOG_WORDS];
extern int tr_npairs, tr_nlog;
enum { LOG_CLEAR, LOG_SINGLE, LOG_ROW, LOG_PAIR, LOG_COIN };
// tests: a round that is not ground, a cap on nonces, challenges set by hand (no grinding), a word changed as it is sent
extern int tr_skip, tr_cap, tr_round, tr_at[LOG_WORDS], tr_turn[LOG_WORDS];
extern u8 tr_kind[LOG_WORDS];
extern F tr_plain[LOG_WORDS];
extern void (*tr_coins)(int round, F *coins, long n), (*tr_change)(int entry, F *word);
extern u8 g_sid[32];
extern double tr_gt, tr_tries;
void tr_root(Tr *t, const u8 *root, int tree, int depth);
#endif
