// Uniform code for ML-KEM-1024 ciphertexts: Unc, Lift and the inverse of Unc. The source has no branch, index or division on data.
// Lifting compressed coefficients to random preimages and packing them is the idea of Kemeleon (Günther, Stebila and Veitch, ePrint 2024/1086).
#include <stdint.h>
#include <string.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint64_t u64; typedef unsigned __int128 u128;
#define UQ 3329ULL
#define UM (UQ*UQ*UQ*UQ*UQ)
#define RECIP(d) ((u64)(~(u128)0/(d)))               // low word of floor((2^128-1)/d), d with its top bit set; a compile-time constant
typedef struct{u16 l[1024];u8 v[256];u64 z[4];}word;   // (l, v, z); states stay below 2^246
static inline u64 lt(u64 a,u64 b){return (u64)(((u128)a-b)>>64);}   // all ones iff a < b
// (hi, lo) / d for hi < d by the reciprocal (Möller and Granlund, "Improved division by invariant integers", 2011); the remainder replaces hi
static inline u64 div21(u64*hi,u64 lo,u64 d,u64 r){u128 p=(u128)r**hi+((u128)*hi<<64|lo);u64 q=(u64)(p>>64)+1,m=lo-q*d,k=lt((u64)p,m);
 q+=k;m+=k&d;k=~lt(m,d);q-=k;m-=k&d;*hi=m;return q;}
// a = floor((2^57 z + t) / d), t < 2^57; returns the remainder
static inline u64 div57(u64*a,const u64*z,u64 t,u64 d,u64 r){u64 h=z[3]>>7;
 a[3]=div21(&h,z[3]<<57|z[2]>>7,d,r);a[2]=div21(&h,z[2]<<57|z[1]>>7,d,r);a[1]=div21(&h,z[1]<<57|z[0]>>7,d,r);a[0]=div21(&h,z[0]<<57|t,d,r);return h;}
// o = a m + c; returns the fifth word
static inline u64 muladd(u64*o,const u64*a,u64 m,u64 c){for(int i=0;i<4;i++){u128 p=(u128)a[i]*m+c;o[i]=(u64)p;c=p>>64;}return c;}
static inline u64 divq(u64 x){return (u128)x*(u64)(((u128)1<<75)/UQ+1)>>75;}   // x / q for x < 2^59
static inline u64 zero(u64 v){return (v-1)>>63;}
static inline u64 lo(u64 u){return (2*UQ*u-UQ+4095)>>12;}
static inline u64 bits(const u8*b,int p,int n){u64 x=0;for(int i=0;i<(p%8+n+7)/8;i++)x|=(u64)b[p/8+i]<<8*i;return x>>p%8&((1ULL<<n)-1);}
static inline void put(u8*b,int p,int n,u64 x){x<<=p%8;for(int i=0;i<(p%8+n+7)/8;i++)b[p/8+i]|=x>>8*i;}

void uc_unc(const u8*X,word*w){u64 z[4]={0},a[4];memcpy(z,X,24);
 for(int i=0;i<256;i++){u64 e=div57(a,z,bits(X+24,52*i,52)<<5,UM<<5,RECIP(UM<<5))>>5,n=divq(e),y=e-n*UQ;
  for(int j=0;j<4;j++){e=n;n=divq(e);w->l[4*i+j]=e-n*UQ;}
  u64 v=(y-1+zero(y))*5042>>19,o=zero(v);w->v[i]=v;muladd(z,a,104+o,y-(104*v+1-o));}
 memcpy(w->z,z,32);}
// the ciphertext (Cp(l), v)
void uc_ct(const word*w,u8*ct){u64 a=0;int n=0;
 for(int i=0;i<1024;i++){a|=divq(4096*w->l[i]+UQ)>>1<<n;for(n+=11;n>=8;n-=8)*ct++=a,a>>=8;}
 for(int i=0;i<256;i++){a|=(u64)w->v[i]<<n;for(n+=5;n>=8;n-=8)*ct++=a,a>>=8;}}
void uc_bound(const u8*v,u64*B){u64 a[4];B[0]=B[1]=B[2]=0;B[3]=1;
 for(int i=0;i<256;i++){div57(a,B,0,UM<<5,RECIP(UM<<5));muladd(B,a,104+zero(v[i]),0);}}
// coins: beta (128 B), then tau (56 B)
// B0: the bound for ct's v where the caller has it (it serves every scope), else null
void uc_lift_at(const u8*ct,const u8*coins,const u64*B0,word*w){u64 B[4],t[7],p[11]={0},a=0;int n=0;
 for(int i=0;i<1024;i++){for(;n<11;n+=8)a|=(u64)*ct++<<n;u64 u=a&2047;a>>=11;n-=11;w->l[i]=lo(u)+((lo(u+1)-lo(u)-1)&coins[i/8]>>i%8);}
 for(int i=0;i<256;i++){for(;n<5;n+=8)a|=(u64)*ct++<<n;w->v[i]=a&31;a>>=5;n-=5;}
 if(B0)memcpy(B,B0,32);else uc_bound(w->v,B);
 memcpy(t,coins+128,56);
 for(int i=0;i<7;i++){u64 c=0;for(int j=0;j<4;j++){u128 s=(u128)t[i]*B[j]+p[i+j]+c;p[i+j]=(u64)s;c=s>>64;}p[i+4]=c;}
 memcpy(w->z,p+7,32);}
void uc_lift(const u8*ct,const u8*coins,word*w){uc_lift_at(ct,coins,0,w);}
// the preimage under Unc of an output of Lift
void uc_inv(const word*w,u8*X){u64 z[4],a[4],n[4];memcpy(z,w->z,32);memset(X,0,1688);
 for(int i=255;i>=0;i--){u64 v=w->v[i],o=zero(v),r=RECIP(104ULL<<57)^(-o&(RECIP(104ULL<<57)^RECIP(105ULL<<57))),e=0;
  u64 y=(div57(a,z,0,(104+o)<<57,r)>>57)+104*v+1-o;
  for(int j=3;j>=0;j--)e=(e+w->l[4*i+j])*UQ;
  u64 h=muladd(n,a,UM,e+y);put(X+24,52*i,52,n[0]&((1ULL<<52)-1));
  z[0]=n[0]>>52|n[1]<<12;z[1]=n[1]>>52|n[2]<<12;z[2]=n[2]>>52|n[3]<<12;z[3]=n[3]>>52|h<<12;}
 memcpy(X,z,24);}
int uc_eq(const word*a,const word*b){const u8*x=(const u8*)a,*y=(const u8*)b;u64 d=0;for(unsigned i=0;i<sizeof*a;i++)d|=x[i]^y[i];return zero(d);}
