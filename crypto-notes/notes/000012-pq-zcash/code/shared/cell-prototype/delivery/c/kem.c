// Diversified KEM at q = 65537, prototype; see build.sh. Keccak in LN indexed lanes gives every XOF and PRF; with ORACLES the including file supplies xof, hb and name.
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
#include <immintrin.h>
#include TAB
typedef uint8_t u8;typedef uint16_t u16;typedef uint32_t u32;typedef uint64_t u64;typedef int32_t i32;typedef int64_t i64;
#define N 256
#define Q 65537
#define HQ 32768
#ifndef ORACLES
static const u64 RCK[24]={1,0x8082,0x800000000000808aULL,0x8000000080008000ULL,0x808b,0x80000001,0x8000000080008081ULL,0x8000000000008009ULL,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800a,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001,0x8000000080008008ULL};
static const int RO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
typedef u64 v8 __attribute__((vector_size(8*LN)));
#define ROL(x,n) ((n)?((x)<<(n))|((x)>>(64-(n))):(x))
static long NK;static void kec(v8*a){NK+=LN;for(int r=0;r<24;r++){v8 c[5],b[25];
 #pragma GCC unroll 5
 for(int x=0;x<5;x++)c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
 #pragma GCC unroll 25
 for(int i=0;i<25;i++){int x=i%5,y=i/5;v8 t=a[i]^c[(x+4)%5]^ROL(c[(x+1)%5],1);b[y+5*((2*x+3*y)%5)]=ROL(t,RO[i]);}
 #pragma GCC unroll 25
 for(int i=0;i<25;i++){int x=i%5,y=i-x;a[i]=b[i]^(~b[y+(x+1)%5]&b[y+(x+2)%5]);}
 a[0]^=RCK[r];}}
static void xof(int tag,void*o,int n,const void*in,int l){u64 w[34]={0};memcpy(w,in,l);v8 a[25]={0};for(int j=0;j<LN;j++)a[16][j]=tag+256*j+((u64)l<<16);for(int i=0;i<16;i++)a[i]^=w[i];if(l>128){kec(a);for(int i=0;i<16;i++)a[i]^=w[16+i];}
 for(u8*p=o;n>0;p+=136*LN,n-=136*LN){kec(a);memcpy(p,a,n<136*LN?n:136*LN);}}
static void hb(u8*o,const u8*b,int n){v8 a[25]={0};a[24]+=99;for(;n>0;n-=136*LN,b+=136*LN){v8 t[17]={0};memcpy(t,b,n<136*LN?n:136*LN);for(int i=0;i<17;i++)a[i]^=t[i];kec(a);}xof(7,o,32,a,32*LN);}
#endif
static inline i32 red(i32 x){return (i32)(int16_t)x-((x+HQ)>>16);}
static inline i32 fr(i32 x){x=red(x);return x+((x>>31)&Q);} // [0,q)
static i32 W[2][8][128],P[2][N],Tu[KS*N],Tv[N];
static i64 pw(i64 b,int e){i64 r=1;for(;e;e>>=1,b=b*b%Q)if(e&1)r=r*b%Q;return r;}static i32 ce(i64 x){return x>HQ?x-Q:x;}
static inline void st(i32*restrict y,const i32*restrict x,const i32*restrict w){for(int i=0;i<128;i++){y[2*i]=red(x[i]+x[i+128]);y[2*i+1]=red(red(x[i]-x[i+128])*w[i]);}}
static inline void is(i32*restrict x,const i32*restrict y,const i32*restrict w){for(int i=0;i<128;i++){i32 t=red(y[2*i+1]*w[i]);x[i]=red(y[2*i]+t);x[i+128]=red(y[2*i]-t);}}
static void ntt(i32*a){i32 t[N];for(int i=0;i<N;i++)a[i]=red(red(a[i])*P[0][i]);for(int s=0;s<8;s+=2){st(t,a,W[0][s]);st(a,t,W[0][s+1]);}for(int i=0;i<N;i++)a[i]=red(a[i]);}
static void inv(i32*a){i32 t[N];for(int i=0;i<N;i++)a[i]=red(a[i]);for(int s=7;s>0;s-=2){is(t,a,W[1][s]);is(a,t,W[1][s-1]);}for(int i=0;i<N;i++)a[i]=red(a[i]*P[1][i]);}
static inline void mac(i32*restrict o,const i32*restrict a,const i32*restrict b){for(int i=0;i<N;i++)o[i]+=red(a[i]*b[i]);}
static inline u32 rd(int B,u32 y,u32 j,u32 t){u32 x=(y<<B)+j+t,h=x>>16;h-=(x&65535)<h;return h&((1<<B)-1);} // floor(x/q) mod 2^B, x<2^31
static inline i32 lf(int B,i32 b,i32 t){return (Q*b-t+HQ)>>B;}
static void gauss(i32*restrict e,const u32*restrict x,const u64*y,int n){i32 es[n],pc[n];i64 f[16]={0},y0[16],y1[16],y2[16];
 for(int b=0;b<n;b+=64){i32 c[64]={0},z[64];for(int i=0;i<64;i++)z[i]=x[b+i]>>1;for(int j=0;j<N1;j++)for(int i=0;i<64;i++)c[i]+=z[i]>=C1[j];memcpy(e+b,c,256);}
 for(int i=0;i<16;i++){y0[i]=y[i]>>1;y1[i]=y[16+i]>>1;y2[i]=y[32+i]>>1;}
 for(int j=0;j<N2;j++)for(int i=0;i<(JJ+LN-1)/LN*LN;i++)f[i]+=(y0[i]>C2[j][0])|((y0[i]==C2[j][0])&((y1[i]>C2[j][1])|((y1[i]==C2[j][1])&(y2[i]>=C2[j][2]))));
 i32 c=0;for(int i=0;i<n;i++){es[i]=e[i]==N1;c+=es[i];pc[i]=c&-es[i];}
 for(int j=0;j<JJ;j++){i32 d=f[j]-N1;for(int i=0;i<n;i++)e[i]+=d&-(pc[i]==j+1);}
 for(int i=0;i<n;i++){i32 s=-(x[i]&1);e[i]=(e[i]^s)-s;}}
static void unp(i32*a,const u8*b,int B,int n){for(int i=0;i<n;i++){u32 w;memcpy(&w,b+(i*B>>3),4);a[i]=w>>(i*B&7)&((1<<B)-1);}}
static void pk(u8*b,const i32*a,int B,int n){for(int i=0;i<n;i+=8,b+=B){unsigned __int128 w=0;for(int j=0;j<8;j++)w|=(unsigned __int128)a[i+j]<<(j*B);memcpy(b,&w,16);}}
static void encode(u8*w,const u8*rho){int p=1;for(int i=0;i<4;i++)w[i]=rho[0]&1;for(int L=4;L<N;L*=2){u8 par=0;for(int i=0;i<L-1;i++,p++){u8 b=(rho[p>>3]>>(p&7))&1;w[L+i]=b;par^=b;}w[2*L-1]=par;for(int i=0;i<L;i++)w[i]^=w[L+i];}}
static inline void dec_up(int32_t*restrict w,int32_t*restrict m,const int32_t*restrict l,const int L){int32_t par=0,mn=1<<30;
 for(int i=0;i<L;i++){int32_t y=l[L+i]+((l[i]^-w[i])+w[i]),s=y>>31,k=(((y^s)-s)<<8)|i;m[i]=-s;par^=s;mn=k<mn?k:mn;}
 mn&=255;for(int i=0;i<L;i++){int32_t b=m[i]^(par&(i==mn));m[i]=b;w[L+i]=b;w[i]^=b;}}
static void decode(u8*rho,int32_t*w,const int32_t*lam){int32_t l[2*N] __attribute__((aligned(64))),m[N+8] __attribute__((aligned(64)));memcpy(l+N,lam,4*N); // level of length L at l[L..2L)
 #pragma GCC unroll 8
 for(int L=N/2;L>=4;L/=2)for(int i=0;i<L;i++){int32_t y=l[2*L+i],z=l[3*L+i],sy=y>>31,sz=z>>31,a=(y^sy)-sy,b=(z^sz)-sz,c=a<b?a:b,s=sy^sz;l[L+i]=(c^s)-s;}
 int32_t b=-((l[4]+l[5]+l[6]+l[7])>>31);w[0]=w[1]=w[2]=w[3]=m[0]=b;
 dec_up(w,m+1,l+8,4);dec_up(w,m+4,l+16,8);dec_up(w,m+11,l+32,16);dec_up(w,m+26,l+64,32);dec_up(w,m+57,l+128,64);dec_up(w,m+120,l+256,128);m[247]=0;
#ifdef __AVX512F__
 for(int i=248;i<256;i++)m[i]=0;u16 t[16];for(int i=0;i<16;i++){__m512i x=_mm512_load_si512(m+16*i);t[i]=_mm512_test_epi32_mask(x,x);}memcpy(rho,t,31);
#else
 for(int i=0;i<31;i++){u8 t=0;for(int j=0;j<8;j++)t|=m[8*i+j]<<j;rho[i]=t;}
#endif
}
#define LB (32*KR*BK)
#define LU (32*KS*BU)
#define LC (LU+32*BV+16)
typedef struct{u8 sd[32];i32 s[KS*N];}K;typedef struct{i32 A[KR*KS*N],t[KR*N];}X;
static void kg(K*k){u32 x[KS*N+96];xof(1,x,sizeof x,k->sd,32);gauss(k->s,x,(u64*)(x+KS*N),KS*N);for(int i=0;i<KS;i++)ntt(k->s+i*N);}
static void xp(X*x,const u8*a){u16 w[KR*(KS+1)*N];xof(2,w,sizeof w,a,48);for(int i=0;i<KR*KS*N;i++)x->A[i]=red(w[i]+1);for(int i=0;i<KR*N;i++)x->t[i]=w[KR*KS*N+i];}
#ifndef ORACLES
static void name(u8*a,const K*k){u8 t[48];memcpy(t,k->sd,32);memcpy(t+32,a,16);xof(3,a+16,32,t,48);}
#endif
static void addr(u8*b,const K*k,const X*x,const u8*a){u32 w[KR*N+96+LB/4+1];u8 t[80];memcpy(t,k->sd,32);memcpy(t+32,a,48);xof(4,w,sizeof w,t,80);i32 e[KR*N],j[KR*N];gauss(e,w,(u64*)(w+KR*N),KR*N);unp(j,(u8*)(w+KR*N+96),BK,KR*N);
 for(int r=0;r<KR;r++){i32 y[N]={0};for(int c=0;c<KS;c++)mac(y,x->A+(r*KS+c)*N,k->s+c*N);inv(y);for(int i=0;i<N;i++)e[r*N+i]=rd(BK,fr(y[i]+e[r*N+i]),j[r*N+i],x->t[r*N+i]);}pk(b,e,BK,KR*N);}
#define NP (KR+KS+1)
static void enc(u8*c,const X*x,const u8*a,const u8*b,const u8*mu,const u8*ad){u8 t[144],g[NP*64*ETA+LC],w[N];memcpy(t,mu,32);memcpy(t+32,ad,32);xof(5,c+LC-16+16,16,t,64);memcpy(t+64,a,48);hb(t+112,b,LB);xof(6,g,sizeof g,t,144);
 i32 r[NP*N],j[(KS+1)*N],bt[KR*N],u[(KS+1)*N];unp(r,g,2*ETA,NP*N);for(int i=0;i<NP*N;i++){i32 z=r[i],s=-ETA;for(int e=0;e<2*ETA;e++)s+=z>>e&1;r[i]=s;}
 unp(j,g+NP*64*ETA,BU,KS*N);unp(j+KS*N,g+NP*64*ETA+LU,BV,N);unp(bt,b,BK,KR*N);for(int i=0;i<KR*N;i++)bt[i]=lf(BK,bt[i],x->t[i]);for(int i=0;i<KR;i++){ntt(r+i*N);ntt(bt+i*N);}encode(w,mu);
 for(int k=0;k<=KS;k++){i32 y[N]={0};for(int i=0;i<KR;i++)mac(y,r+i*N,k<KS?x->A+(i*KS+k)*N:bt+i*N);inv(y);
  if(k<KS)for(int i=0;i<N;i++)u[k*N+i]=rd(BU,fr(y[i]+r[(KR+k)*N+i]),j[k*N+i],Tu[k*N+i]);else for(int i=0;i<N;i++)u[k*N+i]=rd(BV,fr(y[i]+r[(KR+k)*N+i]),j[k*N+i],Tv[i])^w[i]<<(BV-1);}
 u8 m[16];memcpy(m,c+LC,16);pk(c,u,BU,KS*N);pk(c+LU,u+KS*N,BV,N);for(int i=0;i<16;i++)c[LC-16+i]=a[i]^m[i];}
static i32 LAM[N];
static int dec(u8*a,u8*mu,const K*k,const u8*c,const u8*ad){i32 u[KS*N],v[N],y[N]={0},w[N];unp(u,c,BU,KS*N);unp(v,c+LU,BV,N);for(int i=0;i<KS*N;i++)u[i]=lf(BU,u[i],Tu[i]);for(int i=0;i<KS;i++){ntt(u+i*N);mac(y,u+i*N,k->s+i*N);}inv(y);
 for(int i=0;i<N;i++){i32 z=fr(lf(BV,v[i],Tv[i])-y[i]);z-=Q&((HQ-z)>>31);i32 s=z>>31;LAM[i]=Q-4*((z^s)-s);}mu[31]=0;decode(mu,w,LAM);
 u8 t[64],b[LB+16],c2[LC+32];memcpy(t,mu,32);memcpy(t+32,ad,32);xof(5,a,16,t,64);for(int i=0;i<16;i++)a[i]^=c[LC-16+i];name(a,k);X x;xp(&x,a);addr(b,k,&x,a);enc(c2,&x,a,b,mu,ad);u8 d=0;for(int i=0;i<LC;i++)d|=c[i]^c2[i];return !d;}
#ifndef ORACLES
static u64 ct;static void rnd(void*o,int n){ct++;xof(8,o,n,&ct,8);}static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e6+t.tv_nsec/1e3;}
int main(int ac,char**av){i64 ps=pw(3,128);for(int i=0;i<N;i++){P[0][i]=ce(pw(ps,i));P[1][i]=ce(pw(ps,512-i)*pw(256,Q-2)%Q);}for(int s=0;s<8;s++)for(int i=0;i<128;i++){int e=2*((i>>s)<<s);W[0][s][i]=ce(pw(ps,e));W[1][s][i]=ce(pw(ps,512-e));}
 for(int i=0;i<(KS+1)*N;i++){u32 z;do{rnd(&z,4);z&=131071;}while(z>=Q);*(i<KS*N?Tu+i:Tv+i-KS*N)=z;}
 {int bad=0;int Bs[3]={BK,BU,BV};for(int h=0;h<3;h++){int B=Bs[h];u32 t=12345;static long cn[1<<15];memset(cn,0,sizeof cn);for(u32 y=0;y<Q;y++)for(u32 j=0;j<1u<<B;j++)cn[rd(B,y,j,t)]++;for(int i=0;i<1<<B;i++)bad+=cn[i]!=Q;static long c2[Q];memset(c2,0,sizeof c2);for(i32 b=0;b<1<<B;b++)for(i32 t=0;t<Q;t++)c2[fr(lf(B,b,t))]++;for(int i=0;i<Q;i++)bad+=c2[i]!=1<<B;}printf("rounding and lifting uniform, exhaustive: bad %d\n",bad);}
 {u32 x[N+96];i32 e[N];rnd(x,sizeof x);for(int i=0;i<JJ;i++)x[7*i+3]|=~1u;gauss(e,x,(u64*)(x+N),N);printf("forced escapes:");for(int i=0;i<JJ;i++)printf(" %d",e[7*i+3]);double s=0,s4=0;for(int t=0;t<20000;t++){rnd(x,sizeof x);gauss(e,x,(u64*)(x+N),N);for(int i=0;i<N;i++){double z=e[i]*e[i];s+=z;s4+=z*z;}}s/=5.12e6;printf("; var %.2f kurt %.3f\n",s,s4/5.12e6/s/s);}
 int ok=0,f[6]={0},M=20000;double ss=0;K k,k2;X x;u8 a[48],a2[48],o[48],b[LB+16],mu[32],m2[32],ad[32],c[LC+32],d[LC+32];
 for(int t=0;t<M;t++){if(t%20==0){rnd(k.sd,32);kg(&k);rnd(k2.sd,32);kg(&k2);}rnd(a,16);name(a,&k);xp(&x,a);addr(b,&k,&x,a);rnd(mu,32);mu[30]&=127;mu[31]=0;rnd(ad,32);enc(c,&x,a,b,mu,ad);
  ok+=dec(o,m2,&k,c,ad)&&!memcmp(o,a,48)&&!memcmp(mu,m2,32);for(int i=0;i<N;i++){double z=(Q-abs(LAM[i]))/4./Q;ss+=z*z;}
  if(t%10==0){f[0]+=dec(o,m2,&k2,c,ad);memcpy(d,c,LC);d[t%LC]^=1;f[1]+=dec(o,m2,&k,d,ad);rnd(a2,16);name(a2,&k);memcpy(d,c,LC);for(int i=0;i<16;i++)d[LC-16+i]^=a[i]^a2[i];f[2]+=dec(o,m2,&k,d,ad);
   enc(d,&x,a2,b,mu,ad);f[3]+=dec(o,m2,&k,d,ad);b[5]^=1;enc(d,&x,a,b,mu,ad);f[4]+=dec(o,m2,&k,d,ad);ad[0]^=1;f[5]+=dec(o,m2,&k,c,ad);ad[0]^=1;}}
 printf("c %d ek %d ok %d/%d sd/q %.4f forgeries of 2000: %d %d %d %d %d %d\n",LC,LB,ok,M,sqrt(ss/M/N),f[0],f[1],f[2],f[3],f[4],f[5]);
 if(ac<2)return 0; // any argument: timings, least mean of ten calls
 double best[4]={1e9,1e9,1e9,1e9};rnd(d,LC);u32 w[KR*N+96];i32 e[KR*N];rnd(w,sizeof w);long nk=0;for(int r=0;r<1500;r++)for(int h=0;h<4;h++){NK=0;double t=now();for(int i=0;i<10;i++){if(h<2)ok+=dec(o,m2,&k,h?d:c,ad);else if(h==2){gauss(e,w,(u64*)(w+KR*N),KR*N);w[0]+=e[9];}else{xp(&x,a);enc(c+0,&x,a,b,mu,ad);}}t=(now()-t)/10;if(!h)nk=NK/10;if(t<best[h])best[h]=t;}
 printf("us: Dec valid %.1f random %.1f, sampler %.1f, Enc %.1f; Keccak lanes %ld\n",best[0],best[1],best[2],best[3],nk);}
#endif
