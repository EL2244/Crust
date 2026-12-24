// kernel API. n=NR rows, d=64 lanes; a column is int8_t[NR*64], row-major. All F in Montgomery form; a cell s is the
// field element s.
#pragma once
#include "field.h"
const int LN = 11, NR = 1 << LN, NC = NR * 64, KAP = 4, DD = 136;
typedef const int8_t* Col;
extern F* KA;     // KA[(rho*NR+i)*64+u] = hashF(TAGA,index)
extern F* KB;     // KB[i*64+u] = a 64-bit word of hashF(TAGB,index mod NC/2)
extern F TW[64];  // ntt64 twiddles: k=1; for(len=32;len>=1;len/=2) for(s=0;s<64;s+=2*len){z=TW[k++]; for j in
                  // [s,s+len): t=z*a[j+len]; a[j+len]=a[j]-t; a[j]+=t;}  (negacyclic, X^64+1)
void keygen();
extern void (*key_edit)();  // if set, runs on KA and KB before keygen derives its tables
void ntt64(F* a);
void commit(const Col* cols, int k,
            F* U);  // U[j*256+rho*64+slot] = ntt64( sum_i KA[rho][i](X)*col_j[i](X) mod X^64+1 ), exact
void prehash(const F* el, int cnt, int row0,
             F* T);  // bit column x: row row0+4e+q, lane u = bit u of el[e].l[q]; T[0..63] = sum_{i,h<2} (sum_{u<32}
                     // KB[i*64+32h+u]X^u)*(sum_{u<32} x[i][32h+u]X^u) UNREDUCED in F[X] (T[63]=0)
void fold(const Col* cols, int k, const int8_t* c,
          int32_t* z);  // z[i] = sum_j c_j(X)*col_j[i](X) mod X^64+1, c[j*64+u] in [-2,2]
void evalV(const Col* cols, int k, const F* w, F* V);  // V[j*64+u] = sum_i w[i]*col_j[i*64+u]
// two-level shortness test: y = sum zeta_{32+t2}(T^9) zeta_{t1}(T^4) u_{t1,t2}(T), u = 256 consecutive cells of
// z[2*NC]; bit t of ze[j] = coefficient j of zeta_t; y[NR+8]
void shortness(const int16_t* z, const u64* ze, i64* y);
void lanes16(const int16_t* z, const F* w, F* f);  // f[i] = sum_u w[u]*z[i*64+u]
void lanesb(const u64* b, const F* w, F* f);       // f[i] = sum_u w[u]*bit u of b[i], i<NR
void lanesB(const F* w, int lo, int hi, F* f);     // f[i] = sum_{lo<=u<hi} w[u-lo]*KB[i*64+u]
void rowsB(const F* w, F* o);                      // o[u] = sum_i w[i]*KB[i*64+u]
// sumcheck terms over the LN row variables, LOW bit first. round() gives the coefficients of the round polynomial,
// bind(r) fixes the variable.
struct SqSC {
  void* s;
  void init(const int16_t* z, const F* k2);
  void round(F* c3);
  void bind(const F& r);
};  // sum_i sum_{I<2} k2[I] sum_u z~_I(i,u)^2; degree 2
struct BoolSC {
  void* s;
  void init(const u64* const* b, int nb, const F* ka, const F* e, const F& tau);
  void round(F* c4);
  void bind(const F& r);
};  // sum_i pw~(i) sum_j ka[j] sum_u e[u]^2 b~(b~-1), pw = multilinear extension of tau^i; degree 3
#define TAGA "A p=2^254+c d=64 kap=4 n=2048"
#define TAGB "B q=2^64-59 over Z d=32 kap=1 n=2x2048"
