// SHAKE256, and the same permutation on eight states at once
#include <stdint.h>
#include <string.h>
typedef uint64_t u;typedef u u8x __attribute__((vector_size(64)));
static u rc[24];static long calls;
static void keccak_init(void){for(int r=0,x=1;r<24;r++)for(int j=0;j<7;j++){if(x&1)rc[r]|=1ULL<<((1<<j)-1);x=(x<<1^(x>>7)*0x71)&255;}}
#define R(x,n) ((x)<<(n)|(x)>>(64-(n)))
#define PERM(name,T) static void name(T*s){T b[25],c[5],d;static const int rho[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};calls++;\
 for(int r=0;r<24;r++){\
  _Pragma("GCC unroll 5")for(int x=0;x<5;x++)c[x]=s[x]^s[x+5]^s[x+10]^s[x+15]^s[x+20];\
  _Pragma("GCC unroll 5")for(int x=0;x<5;x++){d=c[(x+4)%5]^R(c[(x+1)%5],1);\
   _Pragma("GCC unroll 5")for(int y=0;y<5;y++){T t=s[x+5*y]^d;b[y+5*((2*x+3*y)%5)]=x+y?R(t,rho[x+5*y]):t;}}\
  _Pragma("GCC unroll 25")for(int i=0;i<25;i++)s[i]=b[i]^(~b[i-i%5+(i+1)%5]&b[i-i%5+(i+2)%5]);\
  s[0]^=rc[r];}}
PERM(perm,u)
PERM(perm8,u8x)
static void shake(uint8_t*o,long ol,const uint8_t*m,long ml){u s[25]={0};uint8_t*p=(uint8_t*)s;
 for(;ml>=136;ml-=136,m+=136){for(int i=0;i<136;i++)p[i]^=m[i];perm(s);}
 for(int i=0;i<ml;i++)p[i]^=m[i];
 p[ml]^=0x1f;p[135]^=0x80;
 for(;ol>0;ol-=136,o+=136){perm(s);memcpy(o,p,ol<136?ol:136);}}
// SHAKE256 of the empty string, from both permutations
static int keccak_ok(void){uint8_t b[8];u8x s[25]={0};shake(b,8,b,0);s[0]^=0x1f;s[16]^=1ULL<<63;perm8(s);u x=s[0][5];return !memcmp(b,"\x46\xb9\xdd\x2b\x0b\xa8\x8d\x13",8)&&!memcmp(b,&x,8);}
