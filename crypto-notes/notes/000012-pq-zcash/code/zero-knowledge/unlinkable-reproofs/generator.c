// Tree generator, timed. Arity 2^LG (LG = 1, or 3 as in the prototype, which resolves three index bits by two ternary calls), N = 56*2^12 leaves, t = 56, labels of 13 words of GF(2^64), salts of 9 words.
// gcc -O3 -march=native -DLG=3 generator.c. Pools: polynomials of degree < 56*2^LG in the Cantor basis, evaluated by an additive transform on cosets of 64*2^LG points.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <immintrin.h>
typedef uint64_t u; enum{W=13,E=9,R=1<<LG,H=12/LG-1,K=56*R,C=64*R,N=56<<12};
static inline __m128i cl(u a,u b){return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);}
static inline u red(__m128i x){u h=_mm_extract_epi64(x,1),l=_mm_cvtsi128_si64(x);h^=(h>>60)^(h>>61)^(h>>63);return l^h^(h<<1)^(h<<3)^(h<<4);}
static inline u mul(u a,u b){return red(cl(a,b));}
u beta[20],*om,seed[(H+1)*K*W+H*((2*R-1)*W-1)];
u pt(u j){u r=0;for(int i=0;j;i++,j>>=1)if(j&1)r^=beta[i];return r;}
void pool(u*lab,const u*c,int n,int w){static u a[C][W];
 for(int s=0;s<n;s+=C){memset(a,0,sizeof a);memcpy(a,c,K*W*8);
  for(int i=5+LG;i>=0;i--)for(int b=0;b<C;b+=2<<i){u t=om[(s+b)>>i];for(int j=b;j<b+(1<<i);j++)for(int k=0;k<w;k++){a[j][k]^=mul(t,a[j+(1<<i)][k]);a[j+(1<<i)][k]^=a[j][k];}}
  for(int j=0;j<C&&s+j<n;j++)for(int k=0;k<w;k++)lab[(size_t)(s+j)*W+k]^=a[j][k];}}
int main(){ // Cantor basis: beta_i^2+beta_i=beta_{i-1}; iterate x->x^2+x from an element of trace one
 u x=1ull<<63,ch[64];for(;;x++){u y=x;for(int i=0;i<64;i++){ch[i]=y;y=mul(y,y)^y;}if(ch[63]==1)break;}
 for(int i=0;i<20;i++)beta[i]=ch[63-i];
 om=malloc(N*8);for(int j=0;j<N;j++)om[j]=pt(j);
 u*A=calloc((size_t)N*W,8),*B=calloc((size_t)N*W,8);for(size_t i=0;i<sizeof seed/8;i++)seed[i]=((u)rand()<<42)^((u)rand()<<21)^rand();
 {u c[K*W];memset(c,0,sizeof c);c[3*W]=1;pool(A,c,2*C,1);int ok=1;for(int j=0;j<2*C;j++)ok&=A[j*W]==mul(om[j],mul(om[j],om[j])^om[j]);printf("basis polynomial X_3 = x(x^2+x): %d\n",ok);if(!ok)return 1;}
 double best=1e9;for(int r=0;r<9;r++){struct timespec t0,t1;clock_gettime(CLOCK_MONOTONIC,&t0);
  u*s=seed,*p=A,*q=B;int n=N>>(LG*H);memcpy(p,s,n*W*8);s+=K*W;
  for(int i=H-1;i>=0;i--){int w=i?W:E;u*T=s,*b=s+R*W-1;s+=(2*R-1)*W-1;
   for(int j=0;j<n;j++){u*l=p+(size_t)j*W,*o=q+(size_t)R*j*W;memcpy(o,l,W*8);
    for(int m=0;m<(R-1)*W;m+=W)for(int k=m;k<m+w;k++){__m128i z=_mm_setzero_si128();for(int c=0;c<W;c++)z=_mm_xor_si128(z,cl(T[k+c],l[c]));o[W+k]=red(z)^b[k];}}
   n*=R;pool(q,s,n,w);s+=K*W;u*z=p;p=q;q=z;}
  clock_gettime(CLOCK_MONOTONIC,&t1);double d=(t1.tv_sec-t0.tv_sec)*1e3+(t1.tv_nsec-t0.tv_nsec)/1e6;if(d<best)best=d;if(r==8)printf("check %lx\n",p[W*12345+3]);}
 printf("seed %zu bytes, salts %d bytes, best of 9: %.1f ms\n",sizeof seed,N*E*8,best);}
