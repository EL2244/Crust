// BLAKE3 (scalar, 16 lanes), the tagged hash, and Gts: one block of TurboSHAKE128, the ledger's hash for epoch trees
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <immintrin.h>
#include "../../../shared/keccakf.h"
typedef uint64_t u64;typedef uint32_t u32;typedef uint16_t u16;typedef uint8_t u8;typedef u32 vx __attribute__((vector_size(64),aligned(1)));typedef struct{u8 b[32];}W;
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};static const int P3[16]={2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};
#define R3(x,n) (((x)>>(n))|((x)<<(32-(n))))
#define G3(a,b,c,d,x,y) a+=b+x;d=R3(d^a,16);c+=d;b=R3(b^c,12);a+=b+y;d=R3(d^a,8);c+=d;b=R3(b^c,7);
#define RND(T) _Pragma("unroll") for(int r=0;r<7;r++){G3(v[0],v[4],v[8],v[12],m[0],m[1])G3(v[1],v[5],v[9],v[13],m[2],m[3])G3(v[2],v[6],v[10],v[14],m[4],m[5])G3(v[3],v[7],v[11],v[15],m[6],m[7])\
 G3(v[0],v[5],v[10],v[15],m[8],m[9])G3(v[1],v[6],v[11],v[12],m[10],m[11])G3(v[2],v[7],v[8],v[13],m[12],m[13])G3(v[3],v[4],v[9],v[14],m[14],m[15])T t[16];_Pragma("unroll") for(int i=0;i<16;i++)t[i]=m[P3[i]];_Pragma("unroll") for(int i=0;i<16;i++)m[i]=t[i];}
static __thread u64 NC; // compressions
static inline void cmp1(u32*cv,const void*b,u64 ctr,u32 len,u32 fl){u32 v[16],m[16];memcpy(m,b,64);for(int i=0;i<8;i++)v[i]=cv[i];for(int i=0;i<4;i++)v[8+i]=IV[i];v[12]=ctr;v[13]=ctr>>32;v[14]=len;v[15]=fl;RND(u32)for(int i=0;i<8;i++)cv[i]=v[i]^v[i+8];NC++;}
static inline __attribute__((always_inline)) void cmp16(vx*cv,const vx*b,vx ctr,u32 len,u32 fl){vx v[16],m[16],z={0};for(int i=0;i<16;i++)m[i]=b[i];for(int i=0;i<8;i++)v[i]=cv[i];for(int i=0;i<4;i++)v[8+i]=z+IV[i];v[12]=ctr;v[13]=z;v[14]=z+len;v[15]=z+fl;RND(vx)for(int i=0;i<8;i++)cv[i]=v[i]^v[i+8];}
static void chunk(const u8*p,size_t n,u64 c,u32 root,u32*cv){memcpy(cv,IV,32);size_t i=0;for(;i+64<n;i+=64)cmp1(cv,p+i,c,64,i?0:1);u8 b[64]={0};memcpy(b,p+i,n-i);cmp1(cv,b,c,n-i,(i?0:1)|2|root);}
void b3(const u8*p,size_t n,u8*o){u32 cv[8];if(n<=1024){chunk(p,n,0,8,cv);memcpy(o,cv,32);return;}size_t k=(n+1023)/1024,i=0;u32(*a)[8]=malloc(32*k);
#ifdef __AVX512F__
 for(;(i+16)*1024<=n;i+=16){vx c[8],m[16],z={0},ix={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};for(int j=0;j<8;j++)c[j]=z+IV[j];for(int b=0;b<16;b++){for(int j=0;j<16;j++)m[j]=(vx)_mm512_i32gather_epi32((__m512i)(ix*256),p+i*1024+b*64+j*4,4);cmp16(c,m,ix+(u32)i,64,(b?0:1)|(b==15?2:0));}for(int l=0;l<16;l++)for(int j=0;j<8;j++)a[i+l][j]=c[j][l];}
#endif
 for(;i<k;i++)chunk(p+i*1024,n-i*1024<1024?n-i*1024:1024,i,0,a[i]);
 while(k>1){size_t j=0;for(;2*j+1<k;j++){memcpy(cv,IV,32);cmp1(cv,a[2*j],0,64,4|(k==2?8:0));memcpy(a[j],cv,32);}if(k&1)memcpy(a[j++],a[k-1],32);k=j;}memcpy(o,a[0],32);free(a);}
static u32 CV[256][8];static W CHAIN,ZW;static u64 NET;
static void pre(int t,u8*b){memset(b,0,64);memcpy(b,"pq-hash",8);memcpy(b+16,&t,4);memcpy(b+24,&NET,8);memcpy(b+32,&CHAIN,32);}
void h_init(const u8*chain,u64 net){memcpy(&CHAIN,chain,32);NET=net;for(int t=0;t<256;t++){u8 b[64];pre(t,b);memcpy(CV[t],IV,32);cmp1(CV[t],b,0,64,1);}}
void Ht(int t,const void*in,int n,void*o){const u8*p=in;if(n>960||!n){u8*b=malloc(n+64);pre(t,b);memcpy(b+64,p,n);b3(b,n+64,o);free(b);return;}u32 cv[8];memcpy(cv,CV[t],32);int i=0;for(;i+64<n;i+=64)cmp1(cv,p+i,0,64,0);if(n-i==64)cmp1(cv,p+i,0,64,10);else{u8 b[64]={0};memcpy(b,p+i,n-i);cmp1(cv,b,0,n-i,10);}memcpy(o,cv,32);}
static inline W H2(int t,const W*a,const W*b){W x[2]={*a,*b},o;Ht(t,x,64,&o);return o;}
static inline W lim(u64 a,u64 b,u64 c,u64 d){W w;u64 x[4]={a,b,c,d};memcpy(&w,x,32);return w;}
static inline int eq(const W*a,const W*b){return !memcmp(a,b,32);}
static void kp12(u64*s){keccak_rounds(s,12,12);} // TurboSHAKE's permutation, the last twelve rounds of Keccak-f
void Gts(const void*k,const void*Q,u64 p,int dom,void*o){u64 s[25]={0};memcpy(s,k,32);memcpy(s+4,Q,128);s[20]=p|(u64)(dom^0x80)<<56;kp12(s);memcpy(o,s,32);}
static inline int lg(u64 x){return x?63-__builtin_clzll(x):0;} static inline int clg(u64 x){return x>1?64-__builtin_clzll(x-1):0;}
