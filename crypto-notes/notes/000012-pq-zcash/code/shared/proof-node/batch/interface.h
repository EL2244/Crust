// shared interface. fields.h statics are per file: every part calls f_init().
#include "fields.h"
#include "forms.h"
typedef uint16_t u16;
typedef uint32_t u32;
extern int CH, KQ, Gg, Ga[2], GnEu, GnU, GLN, GNH, GCL;
extern u8 *pool_;
extern size_t poolz;
extern int C0, C1, H0, H1, GNL, Gmo, tr_pl, tr_np[3];
extern F *tr_pad[3], tr_true[4096];
extern u32 g_fd[8], g_rank;
enum { KA_K = 1, KB_K, KS_K, KL_K, KN_K, KD_K };
#define GFL 27
#define GHI 0x7170
#define GCT(k, s) ((k) | (s) << 8 | g_rank << 16 | (u64)GHI << 32)
#define LCP 4
#ifndef TS
#define TS 2056 // tile stride in V (2048 + pad)
#endif
#define INP(IN, grp, tile, h) ((IN) + ((long)(grp) * CH + (tile)) * TS + (h) * 32) // 32 lanes, u64 slot = client&7
#define INBYTES(LN) ((((long)CH << ((LN) - 3)) + CH + 1) * TS * 64)
void b3(void *out, size_t ol, const void *in, size_t n);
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
void tr_init(Tr *t, u8 *pf, size_t len, int ver);
void tr_free(Tr *t);
void tr_pub(Tr *t, const void *p, size_t n);
void tr_sendb(Tr *t, void *p, size_t n);
void tr_raw(Tr *t, void *p, size_t n);
void tr_pair(Tr *, const F *);
void tr_xof(Tr *t, int g, F *o, size_t n);
static inline void tr_send(Tr *t, F *a, int n) { tr_sendb(t, a, 16 * (size_t)n); }
static inline F tr_ch(Tr *t, int g) {
  F o;
  tr_xof(t, g, &o, 1);
  return o;
}
// weights of the claims on the committed tiles
#ifndef NW
#define NW 4 // claims
#endif
typedef struct {
  F rl[16], in[512], *top;
} Wt;
AI V *BLK(const V *IN, long U, long al) {
  long B = (U + Gmo << Gg) + al;
  return (V *)INP(IN, B & (1L << GLN - 3) - 1, B >> GLN - 3, 0);
}
#define NEED(n) \
  if (poolz < (size_t)(n)) poolz = n;
extern double pc_tm[12], pc_bits;
void pc_init(int, int, const char *, int), pc_hdr(int *), pc_pool(void);
void pc_commit(Tr *t, const V *IN);
void pc_open(Tr *t, const V *IN, const Wt *w);
