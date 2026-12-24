// top_api.h: what a block proof reads of a merge proof. Field elements are 16 bytes in the tower basis.
#pragma once
#include <stddef.h>
typedef struct { int oneSlot, f, G, t, dep, rho, mu, ps, cb, NL, ng, za, N2, NQ, ms, m2, nc0, nr, dp, cp, cw, L[8], B[8], c0[8]; } nd_shape;
typedef unsigned char nd_k[16];
/* All that Check reads of the record but the seeds: the label (name), roots d and places, opened positions pos, the evaluation y, the slot
   values a, and the challenges with what is computed from them (nv is a challenge). LA is a function of r1. */
typedef struct {
  unsigned char ty, depth, name[32], d[8][64]; unsigned short place[8], pos[64];
  nd_k y, a[4], r1, nv, r2, t, r3, th, u13[16], a1[64], uu[64], uh[64], ud[64], LA[64];
} nd_record;
typedef struct {
  int (*shape)(int ty, nd_shape*);                                           /* 0 for a merge type */
  void (*record)(void* rec, nd_record*);
  const void* (*seeds)(void* rec, size_t* n);                                /* the first challenge; valid until the next call */
  void (*columns)(void* rec, nd_k* w);                                       /* w[4 NL q + j]: the weight of symbol j of column q */
  void (*fold)(void* rec, const nd_k* e, nd_k* out);                         /* out[68 h + 4 lane + s] = sum of e[(h t + q) cb + block] times those weights, h < 2 */
  int (*calls)(void* rec, const unsigned char* body, size_t n, void* In);    /* Check's verdict (-1: wrong length); In gets nc0 + nr dp states */
} nd_top;
