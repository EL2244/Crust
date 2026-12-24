// What ../../keccak-batch/layers.c and the batch prover share. The statics of field.h are per file, so each part calls f_init().
#include "field.h"
typedef uint16_t u16;
typedef uint32_t u32;
#define HR 24 // rounds of a Keccak call

// The shape: CH_ tiles of 64 slots are committed, the first CL_ of them are live, and LCP_ bits number the tiles.
#define SHAPE_AT_RUN_TIME
extern int CH_, CL_, LCP_;
// Called when a challenge falls where the layers cannot go on. The prover then tries again with another salt.
#define STOP batch_stop
void batch_stop(void);
// The layers take their large tables from memory that steps 1 and 2 no longer need.
void *late_memory(size_t n);
#ifdef NODE
#define big(n) ((n) > 1 << 25 ? late_memory(n) : big(n))
#endif

// The transcript and hashes of ../../proof-node/batch/blake3.c
typedef struct {
  u8 st[32];
  u8 *pf;
  size_t n, len;
  u8 *buf;
  size_t nb;
  int ver, bad;
  long calls;
  u32 rd;
} Tr;
void b3(void *out, size_t ol, const void *in, size_t n);
void g_dig(const F *w, long n, u32 rank, u8 *o);
void tr_init(Tr *t, u8 *pf, size_t len, int ver);
void tr_free(Tr *t);
void tr_pub(Tr *t, const void *p, size_t n);
void tr_sendb(Tr *t, void *p, size_t n);
void tr_raw(Tr *t, void *p, size_t n);
void tr_xof(Tr *t, int g, F *o, size_t n);
static inline void tr_send(Tr *t, F *a, int n) { tr_sendb(t, a, 16 * (size_t)n); }
static inline F tr_ch(Tr *t, int g) {
  F o;
  tr_xof(t, g, &o, 1);
  return o;
}

// The layers. With 2^LN copies, lane l of slot c in copy i is word i % 8 of IN[(i / 8 * 64 CH_ + c) * 25 + l].
typedef struct {
  F r[24], in[512];
} Wt; // weights eq(r, tile) * in[place in the tile]
void sb_init(int LN);
void sb_repeat(int LN, int skip);
void sb_fold(const V *IN, const V *OUT, const F *r, F *Sin, F *Sout);
void sb_prove(Tr *t, const V *IN, const F *r, F *Sin, F *Sout, F *Uin, F *Uout, F v, Wt *w1, Wt *w2);
extern F kb_u[2][2048], kb_s[2][2048]; // weights and folded table of the two claims that the layers leave
extern int kb_ch;                      // tests: 1 to 3 select false closing claims

// opening.c: the format, the commitment and step 5
typedef struct {
  int g, live, tiles, margin; // 2^(g+3) copies, live and committed tiles, margin X
  long words;                 // 16-byte words in the statement
  char program[128];
} Shape;
void format_write(const Shape *s, const char *levels, const u8 *digests, const u8 *files, const u8 *tag, const char *out);
void shape_open(const Shape *s, const char *levels, int prover, int *h);
void format_open(const char *file, int prover, Shape *s);
void batch_commit(Tr *t, const V *IN, long groups);
void batch_open(Tr *t, const Wt *w1, const Wt *w2);
