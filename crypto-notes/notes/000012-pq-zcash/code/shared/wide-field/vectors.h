// vector helpers (kernels.cpp; IFMA or its emulation by FMA). In-place use (o==a) is allowed everywhere.
#pragma once
#include "field.h"
extern double commit_maxerr;
void vfold(F*o,const F*a,int n,const F&r); // o[i]=a[2i]+r(a[2i+1]-a[2i]), i<n
void vmul(F*o,const F*a,const F*b,int n); void vscale(F*o,const F*a,const F&r,int n); void vaxpy(F*o,const F*a,const F*b,const F&r,int n); // o=a+r*b
F vdot(const F*a,const F*b,int n);
void vpair(const F*a,const F*b,int npairs,F*c0,F*c2,const F*w); // c0=sum w_i a[2i]b[2i], c2=sum w_i (a[2i+1]-a[2i])(b[2i+1]-b[2i]); w may be null
void vrows(const F*a,const F*b,int m,int npairs,F*c0,F*c2); // same with rows of m entries: pairs are rows 2i,2i+1
void vfoldrows(F*o,const F*a,int m,int n,const F&r); // row i = row 2i + r(row 2i+1 - row 2i)
void vsbox(const F*a,const F*w,int npairs,F*c6); // coefficients of sum w_i (a[2i]+X(a[2i+1]-a[2i]))^5
void veq(F*t,const F*r,int n); // t[x]=prod_b (bit b of x ? r[b] : 1-r[b]), 2^n entries
void vpow(F*t,const F&x,int n); // t[i]=x^i, i<n
// checks given commitments without recomputing them, by a private random functional phi (entries from urandom, below 2^254; error at most 2^-254 per false commitment)
extern int commit_redone; void chkinit(); void chkcols(const int8_t*const*c,int k,F*o); // o[j]=phi(A col_j)
F chkU(const F*U); bool commit_check(const int8_t*const*c,int k,const F*U); // phi(U[256]); all k equal
void prehashN(int n,const F*const*el,const int*cnt,const int*row0,F*const*T); // n<=8 prehash calls in one key sweep
void vpmul(F*o,const F*a,const F*b,int n); // a*b mod X^n-1, n=64..8192
void vlin(F*o,const F*const*a,const F*w,int m,int n,int step,bool acc); // o[i] (+)= sum_{s<m} w[s]*a[s][i*step], m<=64, 8|n
void ntt64T(F*a); // transpose of ntt64
extern bool commit_defer; // commit() checks every commitment it returns under phi unless this is set
void lanesBN(int n,const F*const*w,const int*lo,const int*hi,F*const*f); // n<=4 lanesB calls in one sweep
