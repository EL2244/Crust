// cc -O2 -o filter filter.c -lm
// Salted Golomb-coded set (three codings, a second layer of k bits) and a ribbon filter: bits a key above b, false hits. usage: filter N b [k] [ribbon shard]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64; typedef unsigned __int128 u128; typedef uint32_t u32; typedef uint8_t u8;
// sm is SplitMix64. H stands in for the keyed hash of a filter: only its uniformity matters here.
static u64 sm(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
u64 K0,K1; static u64 H(u64 i){return sm(sm(sm(2*i)^K0)^sm(2*i+1)^K1);} // tag i = 16 pseudo-random bytes
static void rsort(u64*a,u64*t,size_t n){for(int s=0;s<64;s+=16){size_t*c=calloc(65537,8);for(size_t i=0;i<n;i++)c[(a[i]>>s&65535)+1]++;for(int i=0;i<65536;i++)c[i+1]+=c[i];for(size_t i=0;i<n;i++)t[c[a[i]>>s&65535]++]=a[i];u64*x=a;a=t;t=x;free(c);}}
static int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
typedef struct{u8*p;size_t n;u64 acc;int k;}BW; static inline void put(BW*w,u64 v,int b){while(b>32){put(w,v>>(b-32)&0xffffffff,32);b-=32;v&=(1ULL<<b)-1;} w->acc=w->acc<<b|v;w->k+=b;while(w->k>=8){w->k-=8;w->p[w->n++]=w->acc>>w->k;}}
static void fl(BW*w){if(w->k)put(w,0,8-w->k);}
typedef struct{u8*p;size_t n;u64 acc;int k;}BR; static inline void fill(BR*r){while(r->k<=56){r->acc|=(u64)r->p[r->n++]<<(56-r->k);r->k+=8;}}
static inline u64 get(BR*r,int b){if(!b)return 0;fill(r);u64 v=r->acc>>(64-b);r->acc<<=b;r->k-=b;return v;}
static inline u64 un(BR*r){u64 q=0;for(;;){fill(r);u64 x=~r->acc;int z=x?__builtin_clzll(x):64;if(z<r->k&&z<56){r->acc<<=z+1;r->k-=z+1;return q+z;}r->acc<<=48;r->k-=48;q+=48;}}
// binary arithmetic coder with fixed 16-bit probabilities
/* The output is one long base-256 fraction. The encoder keeps an interval [lo, lo + w) of it, where lo holds the 56 bits that follow
   the bytes written so far. Between calls 2^48 <= w <= 2^56, so rounding w down to a multiple of 2^16 costs under 2^-31 bits a step.
   A 0 takes the lower part of the interval and a 1 the upper part. p0 / 65536 is the chance of a 0, with 1 <= p0 <= 65535. */
#define AC_ONE ((u64)1 << 56)
#define AC_MIN ((u64)1 << 48)
typedef struct { u8 *out; size_t n; u64 lo, w; } Enc;
typedef struct { const u8 *in; u64 gap, w; } Dec;  /* gap: the coded value minus the encoder's lo, always below w */
static inline void enc_start(Enc *e, u8 *out) { *e = (Enc){out, 0, 0, AC_ONE}; }
/* Adds x to lo. An overflow is added into the written bytes; the interval stays inside [0, 1), so it never runs off the front. */
static inline void enc_add(Enc *e, u64 x) {
  e->lo += x;
  if (e->lo < AC_ONE) return;
  e->lo -= AC_ONE;
  size_t i = e->n;
  do e->out[--i]++; while (e->out[i] == 0);
}
static inline void enc_shift(Enc *e) { e->out[e->n++] = (u8)(e->lo >> 48); e->lo = e->lo % AC_MIN << 8; }
static inline void enc_bit(Enc *e, u32 p0, int bit) {
  u64 cut = (e->w >> 16) * p0;
  if (bit) { enc_add(e, cut); e->w -= cut; } else e->w = cut;
  for (; e->w < AC_MIN; e->w <<= 8) enc_shift(e);
}
/* Rounds lo up to a multiple of 2^40 and writes its top two bytes. As w >= 2^48, any bytes after them stay inside the interval. */
static inline size_t enc_end(Enc *e) {
  enc_add(e, -e->lo % ((u64)1 << 40));
  enc_shift(e); enc_shift(e);
  return e->n;
}
/* The decoder reads at most 5 bytes past the end; their values do not matter. */
static inline void dec_start(Dec *d, const u8 *in) {
  *d = (Dec){in, 0, AC_ONE};
  for (int i = 0; i < 7; i++) d->gap = d->gap << 8 | *d->in++;
}
static inline int dec_bit(Dec *d, u32 p0) {
  u64 cut = (d->w >> 16) * p0;
  int bit = d->gap >= cut;
  if (bit) { d->gap -= cut; d->w -= cut; } else d->w = cut;
  for (; d->w < AC_MIN; d->w <<= 8) d->gap = d->gap << 8 | *d->in++;
  return bit;
}
int main(int c,char**v){size_t N=atol(v[1]);int b=atoi(v[2]),k=c>3?atoi(v[3]):0,rib=c>4?atoi(v[4]):0;K0=sm(N*77+b);K1=sm(K0);u64 F=(u64)N<<b;
 u64*h=malloc(N*8),*t=malloc(N*8);for(size_t i=0;i<N;i++)h[i]=H(i);if(N>20000)rsort(h,t,N);else qsort(h,N,8,cmp);
 u64*x=t;for(size_t i=0;i<N;i++)x[i]=((u128)h[i]*F)>>64;
 u8*buf=malloc(N*(b+k+6)/8+4096),*b2=malloc(N*(b+6)/8+4096);size_t best=-1;int P=0;
 for(int p=b-1;p<=b;p++){u64 s=0,pr=0;for(size_t i=0;i<N;i++){s+=((x[i]-pr)>>p)+1+p;pr=x[i];}if(s<best)best=s,P=p;}
 // Golomb with M = round(ln2 2^b), truncated binary: counted
 u64 M=llround(0.6931*pow(2,b)),gb=0,pr=0;int lb=64-__builtin_clzll(M-1);u64 cut=(1ULL<<lb)-M;for(size_t i=0;i<N;i++){u64 g=x[i]-pr;pr=x[i];gb+=g/M+1+(g%M<cut?lb-1:lb);}
 BW w={buf,0,0,0};pr=0;for(size_t i=0;i<N;i++){u64 g=x[i]-pr;pr=x[i];u64 q=g>>P;while(q>=32){put(&w,0xffffffff,32);q-=32;}put(&w,((1ULL<<q)-1)<<1,q+1);put(&w,g&((1ULL<<P)-1),P);}fl(&w);memset(buf+w.n,0,64);
 // range-coded: gap geometric, bits independent; top 4 remainder bits and unary coded, low bits raw
 double th_=1/(1+pow(2,-b));int L=b>4?b-4:0;u32 pb[64];for(int i=0;i<b;i++){double y=pow(th_,pow(2,i));pb[i]=lround(65536/(1+y));}u32 pu=lround(65536*(1-pow(th_,pow(2,b))));
 Enc e;enc_start(&e,b2);BW w2={malloc(N*(L+1)/8+4096),0,0,0};pr=0;for(size_t i=0;i<N;i++){u64 g=x[i]-pr;pr=x[i];for(u64 q=g>>b;q;q--)enc_bit(&e,pu,1);enc_bit(&e,pu,0);for(int j=b-1;j>=L;j--)enc_bit(&e,pb[j],g>>j&1);put(&w2,g&((1ULL<<L)-1),L);}enc_end(&e);fl(&w2);memset(w2.p+w2.n,0,64);memset(b2+e.n,0,64);
 {Dec d;dec_start(&d,b2);BR r={w2.p,0,0,0};u64 s=0;for(size_t i=0;i<N;i++){u64 g=0;while(dec_bit(&d,pu))g++;for(int j=b-1;j>=L;j--)g=g<<1|dec_bit(&d,pb[j]);g=g<<L|get(&r,L);s+=g;if(s!=x[i]){puts("range decode FAIL");return 1;}}}
 printf("N %zu b %d | rice P%d %zu B +%.3f | golomb +%.3f | range %zu B +%.3f |",N,b,P,w.n,w.n*8./N-b,gb*1./N-b,e.n+w2.n,(e.n+w2.n)*8./N-b);
 // layer: next k bits of the same hash, raw, rank order
 u8*ly=0;if(k){ly=malloc(N*k/8+64);BW y={ly,0,0,0};for(size_t i=0;i<N;i++)put(&y,(((u128)h[i]*F)>>(64-k))&((1ULL<<k)-1),k);fl(&y);
  u64 s=0,s2=0;pr=0;for(size_t i=0;i<N;i++){u64 z=((u128)h[i]*F)>>(64-k);s+=((z-pr)>>(b+k-1))+b+k;s2+=((z-pr)>>(b+k))+b+k+1;pr=z;}if(s2<s)s=s2;printf(" layer k%d %zu B; two layers +%.3f, one filter +%.3f |",k,y.n,(w.n+y.n)*8./N-b-k,s*1./N-b-k);}
 size_t mx=0,run=0;double sq=0;for(size_t i=0;i<N;i++){run++;if(i+1==N||x[i+1]!=x[i]){sq+=run*run;if(run>mx)mx=run;run=0;}}printf(" run at true hit mean %.4f max %zu |",sq/N,mx);
 int Qs[3]={128,1024,65536};for(int a=0;a<3;a++){int Q=Qs[a],tr=N<8?N:8;u64*q=malloc(Q*8),*qh=malloc(Q*8);for(int i=0;i<Q;i++)qh[i]=i<tr?H(i*(N/tr)):H(N+a*100000+i);qsort(qh,Q,8,cmp);for(int i=0;i<Q;i++)q[i]=((u128)qh[i]*F)>>64;
  BR r={buf,0,0,0};u64 s=0;int j=0,hit=0,hit2=0;int last=-1,l2=-1;for(size_t i=0;i<N;i++){u64 g=un(&r)<<P;g|=get(&r,P);s+=g;while(j<Q&&q[j]<s)j++;for(int m=j;m<Q&&q[m]==s;m++){if(m>last)hit++,last=m;if(k){size_t o=i*k;u64 z=0;for(int u=0;u<8;u++)z=z<<8|ly[o/8+u];z=z>>(64-k-o%8)&((1ULL<<k)-1);if(z==((((u128)qh[m]*F)>>(64-k))&((1ULL<<k)-1))&&m>l2)hit2++,l2=m;}}}
  printf(" Q%d false %d (exp %.1f)",Q,hit-tr,(Q-tr)*(1-exp(-pow(2,-b))));if(k)printf(" after layer %d (%.2f)",hit2-tr,(Q-tr)*pow(2,-b-k));printf(";");free(q);free(qh);}
 if(rib){// ribbon retrieval, width 128, shards of about rib keys by top hash bits; m grows until solvable; 4 B a shard
  size_t S=(N+rib-1)/rib,i=0,tot=0;u128*A=malloc(16*(3*rib+512));u32*B=malloc(4*(3*rib+512));u32*Z=malloc(4*(N*1.3+S*300+512));size_t*off=malloc(8*(S+1));off[0]=0;
  for(size_t s=0;s<S;s++){size_t j=i;while(j<N&&(((u128)h[j]*S)>>64)==s)j++;size_t n=j-i;for(size_t m=n<128?128:n;;m+=4){memset(A,0,16*m);int ok=1;for(size_t u=i;u<j&&ok;u++){u64 g=sm(h[u]^m);size_t st=((u128)g*(m-127+64))>>64;st=st<32?0:st-32;if(st>m-128)st=m-128;u128 co=((u128)sm(g)<<64|sm(g+1))|1;u32 r=sm(h[u]+5)>>(64-b);
     for(;;){if(!A[st]){A[st]=co;B[st]=r;break;}co^=A[st];r^=B[st];if(!co){ok=r==0;break;}u64 lo=co;int z=lo?__builtin_ctzll(lo):64+__builtin_ctzll(co>>64);st+=z;co>>=z;}}
    if(ok){u32*z=Z+tot;for(size_t u=m;u-->0;){u32 r=A[u]?B[u]:(u32)(sm(u)>>(64-b));u128 co=A[u]>>1;for(size_t p=u+1;co;){u64 lo=co;int y=lo?__builtin_ctzll(lo):64+__builtin_ctzll(co>>64);p+=y;r^=z[p];p++;co=co>>y>>1;}z[u]=r;}tot+=m;off[s+1]=tot;break;}}i=j;}
  int f=0,miss=0,Q=65536;for(int a=0;a<Q;a++){u64 y=a<1000?H(a%N):H(N+a),s=((u128)y*S)>>64;size_t m=off[s+1]-off[s];u64 g=sm(y^m);size_t st=((u128)g*(m-127+64))>>64;st=st<32?0:st-32;if(st>m-128)st=m-128;u128 co=((u128)sm(g)<<64|sm(g+1))|1;u32 r=0;for(int p=0;p<128;p++)if(co>>p&1)r^=Z[off[s]+st+p];int ok=r==(u32)(sm(y+5)>>(64-b));if(a<1000)miss+=!ok;else f+=ok;}
  printf(" ribbon shard %d: %.0f B, x%.4f, +%.3f bits, Q65536 miss %d false %d (exp %.1f)",rib,tot*b/8.+4.*S,tot*1./N,(tot*b+32.*S)/N-b,miss,f,(Q-1000)*pow(2,-b));}
 puts("");}
