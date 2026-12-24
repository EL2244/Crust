// The integer side of a link: the box's Build with its digits kept, the noiseless queries and the quotients.
#pragma once
#include <stdint.h>
typedef struct {
  int a, L, G, k, sparse, seg; // 2^a rows in the cube, bytes in a row, slots, panels in a group
  int np, pn, first;           // panels, lg of their cube, and the first 16-byte word (sparse) or element (exact) of the slice
  int per;                     // exact code: elements of a row in the slice
  long R;
  uint32_t seed[8], salt[8];
  long held;                   // tests: rows committed, if more than R
} Slice;
enum { SM_A = 0, SM_B = 6, SM_S = 12, SM_RS = 18, SM_RA = 21, SM_RB = 24, SM_REM = 27, SM_QQ = 32, SM_QX = 40 };
#define LINK_Q 9007199229485057LL
#define HINT_OFFSET ((1LL << 21) - (1LL << 52 | 1LL << 35 | 1 << 18))
#ifdef __cplusplus
extern "C" {
#endif
void lb_open(const Slice *, const uint8_t *rows, int threads); // rows may be null (the wallet)
void lb_close(void);
void lb_build(uint8_t *dg, uint8_t *sm, uint32_t *hint);       // dg[kappa][nu][i][m], sm[nu][i][64], hint[group][i]
void lb_coded(uint8_t *d);                                      // exact: d[row][nu][c]; sparse: d[slot][rank][nu][c]
void lb_queries(const uint32_t *seed, const uint8_t *d, uint8_t *w2, int64_t *w); // w2[s][nu][i][128], w[t][e][i]
void lb_mask(int e, int64_t *o);                                // keys chi_0..4, 1, lambda_0, lambda_1, mu_0, mu_1, rows
void lb_phi(const uint32_t *seed, int64_t *phi);
void lb_code(const uint32_t **pos, const uint8_t **pow);        // pos[band][place] = row, pow[band][row]
int lb_check_hints(const uint32_t *hint);                       // against the box's own Build
extern int lb_fault;
#ifdef __cplusplus
}
#endif
