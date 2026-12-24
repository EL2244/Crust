/* Parts of FIPS 204 and a byte-wise Keccak sponge. SET is 87 or 65. The reductions and the transforms are those of shared/device-kit. */
#include "../../../shared/device-kit/ntt.h"
#ifndef __thumb2__
#include <string.h>
#endif
#define MLDSA_Q 8380417
#define MLDSA_GAMMA2 ((MLDSA_Q-1)/32)
#define MLDSA_K (SET/10)
#define MLDSA_L (SET%10)
#define MLDSA_TAU (SET==87?60:49)
#define MLDSA_ETA (SET==87?2:4)
#define MLDSA_CTILDEBYTES (SET==87?64:48)
#ifdef __thumb2__
#include "arith_m4.h"
#else
typedef struct{uint64_t a[25];unsigned r,i;}kctx;
static void keccak(uint64_t*a){static const uint8_t ro[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};uint64_t b[25],c[5];unsigned s=1;
 for(int r=0;r<24;r++){for(int x=0;x<5;x++)c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
  for(int i=0;i<25;i++){uint64_t d=c[(i+1)%5],t=a[i]^c[(i+4)%5]^(d<<1|d>>63);b[i/5+5*((2*(i%5)+3*(i/5))%5)]=t<<ro[i]|t>>(-ro[i]&63);}
  for(int i=0;i<25;i++)a[i]=b[i]^(~b[i/5*5+(i+1)%5]&b[i/5*5+(i+2)%5]);
  for(int j=0;j<7;j++){a[0]^=(uint64_t)(s&1)<<((1<<j)-1);s=s<<1^(s>>7)*0x171;}}}
static void k_init(kctx*h,unsigned r){memset(h,0,sizeof*h);h->r=r;}
static void k_abs(kctx*h,const uint8_t*p,unsigned n){while(n--){((uint8_t*)h->a)[h->i++]^=*p++;if(h->i==h->r)keccak(h->a),h->i=0;}}
static void k_end(kctx*h,uint8_t d){((uint8_t*)h->a)[h->i]^=d;((uint8_t*)h->a)[h->r-1]^=128;h->i=h->r;}
static void k_fin(kctx*h){k_end(h,31);}  /* SHAKE */
static void k_finc(kctx*h){k_end(h,4);}  /* cSHAKE */
static void k_sq(uint8_t*o,unsigned n,kctx*h){while(n--){if(h->i==h->r)keccak(h->a),h->i=0;*o++=((uint8_t*)h->a)[h->i++];}}
#endif
static void zeroize(void*p,unsigned n){memset(p,0,n);__asm__ volatile(""::"r"(p):"memory");}
// Decompose (Algorithm 36) for r in [0,q): returns r1 and stores r0.
// n is (r + gamma2 - 1) / (2 gamma2) rounded down; the reciprocal is exact below 2^24. n = 16 is the standard's special case.
static inline int32_t split(int32_t *low, int32_t r) {
  const uint32_t inv = (uint32_t)((1ull << 43) / (2 * MLDSA_GAMMA2) + 1);
  int32_t n = (int32_t)((uint64_t)(uint32_t)(r + MLDSA_GAMMA2 - 1) * inv >> 43);
  *low = r - n * (2 * MLDSA_GAMMA2) - (n >> 4);
  return n & 15;
}
// SampleInBall (Algorithm 29).
static void in_ball(int32_t *c, const uint8_t *seed) {
  kctx h;
  uint8_t sign[8], j;
  k_init(&h, 136), k_abs(&h, seed, MLDSA_CTILDEBYTES), k_fin(&h);
  k_sq(sign, 8, &h);
  memset(c, 0, 256 * sizeof *c);
  for (int n = 0; n < MLDSA_TAU; n++) {
    int i = 256 - MLDSA_TAU + n;
    do k_sq(&j, 1, &h); while (j > i);
    c[i] = c[j];
    c[j] = 1 - 2 * (sign[n >> 3] >> (n & 7) & 1);
  }
}
// t mod 5 for t < 15: 13/64 exceeds 1/5 by 1/320, too little to move the quotient.
static inline unsigned mod5(unsigned t) { return t - 5 * (13 * t >> 6); }
