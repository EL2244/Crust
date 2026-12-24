// ML-KEM-1024 test code; matrix sampling branches on the public seed only.
#include <stdint.h>
#include <string.h>
#define KK 4
#define DU 11
#define DV 5
#define Q 3329
#define EK (384*KK+32)
#define CT (32*(DU*KK+DV))
typedef uint8_t u8; typedef uint64_t u64; typedef uint32_t P[256];
#include "ct.h"
static inline uint32_t dq(uint32_t x){return (u64)x*2642262849u>>43;} // x / q, all x < 2^31 (inputs stay below 2^27)
static inline uint32_t mq(uint32_t x){return x-dq(x)*Q;}
static void kf(u64*a){static const int ro[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};u64 b[25],c[5];u8 l=1;
 for(int r=0;r<24;r++){for(int x=0;x<5;x++)c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
  _Pragma("GCC unroll 25") for(int j=0;j<25;j++){int i=(j%5+3*(j/5))%5+5*(j%5);u64 e=c[(i+1)%5],v=a[i]^c[(i+4)%5]^(e<<1|e>>63);b[j]=ro[i]?v<<ro[i]|v>>(64-ro[i]):v;}
  _Pragma("GCC unroll 25") for(int i=0;i<25;i++)a[i]=b[i]^(~b[i/5*5+(i+1)%5]&b[i/5*5+(i+2)%5]);
  for(int j=0;j<7;j++){if(l&1)a[0]^=1ULL<<((1<<j)-1);l=l<<1^(l>>7)*0x71;}}}
static void sp(int rate,u8 d,const u8*m,long n,u8*o,long k){u64 a[25]={0};u8*s=(u8*)a;int p=0;for(long i=0;i<n;i++){s[p++]^=m[i];if(p==rate)kf(a),p=0;}s[p]^=d;s[rate-1]^=128;for(long i=0;i<k;i++){if(i%rate==0)kf(a);o[i]=s[i%rate];}}
static int z[128],g[128];static int br(int i){int r=0;for(int j=0;j<7;j++)r|=(i>>j&1)<<(6-j);return r;}static int pw(int e){int r=1;while(e--)r=r*17%Q;return r;}
static void ini(){if(!z[0])for(int i=127;i>=0;i--)g[i]=pw(2*br(i)+1),z[i]=pw(br(i));}
static void ntt(uint32_t*f){int i=1;for(int l=128;l>=2;l/=2)for(int s=0;s<256;s+=2*l){uint32_t w=z[i++];for(int j=s;j<s+l;j++){uint32_t t=mq(w*f[j+l]);f[j+l]=mq(f[j]+Q-t);f[j]=mq(f[j]+t);}}}
static void inv(uint32_t*f){int i=127;for(int l=2;l<=128;l*=2)for(int s=0;s<256;s+=2*l){uint32_t w=z[i--];for(int j=s;j<s+l;j++){uint32_t t=f[j];f[j]=mq(t+f[j+l]);f[j+l]=mq(w*(f[j+l]+Q-t));}}for(int j=0;j<256;j++)f[j]=mq(f[j]*3303);}
static void mac(uint32_t*h,uint32_t*a,uint32_t*b){for(int i=0;i<128;i++){uint32_t*x=a+2*i,*y=b+2*i;h[2*i]=mq(h[2*i]+x[0]*y[0]+mq(x[1]*y[1])*g[i]);h[2*i+1]=mq(h[2*i+1]+x[0]*y[1]+x[1]*y[0]);}}
static void mat(uint32_t*a,const u8*rho,int i,int j){u8 s[34],b[168*8];memcpy(s,rho,32);/* rho: rejection sampling, FIPS 203 */s[32]=j;s[33]=i;sp(168,31,s,34,b,504);int n=0,m=504;for(int p=0;n<256;p+=3){if(p==m)sp(168,31,s,34,b,m=sizeof b);int x=b[p]|(b[p+1]&15)<<8,y=b[p+1]>>4|b[p+2]<<4;if(x<Q)a[n++]=x;if(y<Q&&n<256)a[n++]=y;}}
static void cbd(uint32_t*f,const u8*s,int n){u8 m[33],b[128];memcpy(m,s,32);m[32]=n;sp(136,31,m,33,b,128);for(int i=0;i<256;i++){int v=b[i/2]>>4*(i&1);f[i]=mq((v&1)+(v>>1&1)-(v>>2&1)-(v>>3&1)+Q);}}
static void en(u8*o,uint32_t*f,int d){uint32_t a=0;int n=0;for(int i=0;i<256;i++){a|=(d<12?dq((f[i]<<d)+Q/2)&((1<<d)-1):f[i])<<n;for(n+=d;n>=8;n-=8)*o++=a,a>>=8;}}
static void de(uint32_t*f,const u8*b,int d){uint32_t a=0;int n=0;for(int i=0;i<256;i++){for(;n<d;n+=8)a|=(uint32_t)*b++<<n;uint32_t v=a&((1<<d)-1);a>>=d;n-=d;f[i]=d<12?(v*Q+(1<<(d-1)))>>d:mq(v);}}
typedef struct{u8 h[32];P a[KK+1][KK];}E;typedef struct{E e;P s[KK];u8 z[32];}D;_Static_assert(sizeof(D)<=KM_KEY,"");
static void ex(E*x,const u8*ek){sp(136,6,ek,EK,x->h,32);for(int j=0;j<KK;j++){de(x->a[KK][j],ek+384*j,12);for(int i=0;i<KK;i++)mat(x->a[i][j],ek+384*KK,j,i);}}
static void cap(E*X,const u8*m,u8*c,u8*K){u8 x[64],r[64];P y[KK],u,a,e;memcpy(x,m,32);memcpy(x+32,X->h,32);sp(72,6,x,64,r,64);memcpy(K,r,32);for(int i=0;i<KK;i++)cbd(y[i],r+32,i),ntt(y[i]);
 for(int i=0;i<=KK;i++){memset(u,0,sizeof u);for(int j=0;j<KK;j++)mac(u,X->a[i][j],y[j]);inv(u);cbd(e,r+32,KK+i);if(i==KK)de(a,m,1);for(int j=0;j<256;j++)u[j]=mq(u[j]+e[j]+(i==KK?a[j]:0));en(c+32*DU*i,u,i<KK?DU:DV);}}
void km_key(void*k,u8*ek,const u8*d,const u8*zz){ini();D*y=k;u8 m[33],r[64];P e,a;memcpy(m,d,32);m[32]=KK;sp(72,6,m,33,r,64);for(int i=0;i<KK;i++)cbd(y->s[i],r+32,i),ntt(y->s[i]);
 for(int i=0;i<KK;i++){cbd(e,r+32,KK+i);ntt(e);for(int j=0;j<KK;j++)mat(a,r,i,j),mac(e,a,y->s[j]);en(ek+384*i,e,12);}memcpy(ek+384*KK,r,32);ex(&y->e,ek);memcpy(y->z,zz,32);}
void km_enc(u8*c,u8*K,const u8*ek,const u8*m){ini();E x;ex(&x,ek);cap(&x,m,c,K);}
void km_dec(u8*K,const void*k,const u8*b){D*y=(D*)k;P u,w={0};u8 m[32],c[32+CT],J[32];for(int i=0;i<KK;i++)de(u,b+32*DU*i,DU),ntt(u),mac(w,y->s[i],u);inv(w);de(u,b+32*DU*KK,DV);for(int j=0;j<256;j++)u[j]=mq(u[j]+Q-w[j]);en(m,u,1);
 cap(&y->e,m,c,K);u8 q=eqm(c,b,CT);memcpy(c,y->z,32);memcpy(c+32,b,CT);sp(136,31,c,32+CT,J,32);for(int i=0;i<32;i++)K[i]=J[i]^(q&(K[i]^J[i]));}
