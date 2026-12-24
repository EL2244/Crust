// Microseconds (tenth percentile and median of 2,048) of the steps in which the padded forms differ from the plain ones. "bench NAME COUNT" repeats one step, for an instruction counter.
#include "code.c"
#include <openssl/evp.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static u8 X[1752],ct[1568],co[184],in[2048];static word w,v;static EVP_MD_CTX*c;static EVP_MD*sh,*bl;static volatile int sink;
static void shake(int n,u8*o,int k){EVP_DigestInit_ex(c,sh,0);EVP_DigestUpdate(c,in,136+n);EVP_DigestFinalXOF(c,o,k);}   // the work of cSHAKE256
static void blake(const u8*m,int n,int k){u8 o[64];for(int i=0;i<k;i+=64){EVP_DigestInit_ex(c,bl,0);EVP_DigestUpdate(c,m,n);EVP_DigestFinal_ex(c,o,0);}sink=o[0];}
static void unc(){uc_unc(X,&w);uc_ct(&w,ct);} static void lift(){uc_lift(ct,co,&v);} static void inv(){uc_inv(&v,X);} static void eq(){sink=uc_eq(&w,&v);}
static void kc(){shake(144,co,184);} static void kf(){shake(32,X,1736);} static void bc(){blake(in,128+112,184);} static void bf(){blake(in,128,1752);}
static void ys(){blake(X,1568,32);} static void yl(){blake(X,1688,32);}
static void mscan(){unc();kc();lift();eq();} static void menc(){kc();lift();inv();} static void kenc(){bc();lift();inv();}
static void mk8(){u64 B[4];unc();uc_bound(w.v,B);for(int j=0;j<8;j++)kc(),uc_lift_at(ct,co,B,&v),eq();}
static struct{const char*n;void(*f)();}T[]={{"unc",unc},{"lift",lift},{"inverse",inv},{"compare",eq},{"mks-coins",kc},{"mks-fill",kf},{"mks-scan-form-s",mscan},{"mks-scan-form-k",mk8},{"mks-enc",menc},
 {"ks-coins",bc},{"ks-fill",bf},{"ks-digest-1568",ys},{"ks-digest-1688",yl},{"ks-enc",kenc}};
static int cmp(const void*a,const void*b){return *(double*)a>*(double*)b?1:-1;}
int main(int n,char**a){c=EVP_MD_CTX_new();sh=EVP_MD_fetch(0,"SHAKE256",0);bl=EVP_MD_fetch(0,"BLAKE2B-512",0);kf();kc();unc();lift();static double t[2048];
 for(unsigned k=0;k<sizeof T/sizeof*T;k++){if(n>2){if(!strcmp(a[1],T[k].n))for(int i=atoi(a[2]);i--;)T[k].f();continue;}
  for(int i=0;i<2048;i++){struct timespec s,e;in[140]=i;in[141]=i>>8;kf();kc();unc();lift();clock_gettime(CLOCK_MONOTONIC,&s);T[k].f();clock_gettime(CLOCK_MONOTONIC,&e);t[i]=(e.tv_sec-s.tv_sec)*1e6+(e.tv_nsec-s.tv_nsec)/1e3;}
  qsort(t,2048,8,cmp);printf("%-16s %6.2f %6.2f\n",T[k].n,t[204],t[1024]);}}
