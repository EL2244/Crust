// gcc -O3 -march=native -DW=16 client.c   (W = 4, 8 or 16 lanes; W = 4 also runs AES-CTR and measures the counter's rate)
// Client kernels: BLAKE3 compression across lanes, AES in counter mode.
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <immintrin.h>
#include <x86intrin.h>
typedef uint32_t u32; typedef uint64_t u64;
typedef u32 V __attribute__((vector_size(4*W)));typedef unsigned char B __attribute__((vector_size(4*W)));
#define IN static inline __attribute__((always_inline))
#define BEST(R,body) ({u64 b_=~0ULL;for(int r_=0;r_<R;r_++){u64 t_=__rdtsc();body;t_=__rdtsc()-t_;if(t_<b_)b_=t_;}b_;})
IN V ror(V x,int r){
#if W<16
 if(r==8||r==16){B m;
#pragma GCC unroll 32
  for(int i=0;i<4*W;i++)m[i]=(i&~3)|((i+r/8)&3);
  return (V)__builtin_shuffle((B)x,m);}
#endif
 return x>>r|x<<(32-r);}
static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
static const unsigned char S[7][16]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},{2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},{3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1},{10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6},{12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4},{9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7},{11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13}};
#define G(a,b,c,d,x,y) v[a]+=v[b]+x;v[d]=ror(v[d]^v[a],16);v[c]+=v[d];v[b]=ror(v[b]^v[c],12);v[a]+=v[b]+y;v[d]=ror(v[d]^v[a],8);v[c]+=v[d];v[b]=ror(v[b]^v[c],7);
__attribute__((noinline)) void cmp(V*h,const V*m,u32 len,u32 fl){V v[16],z={0};for(int i=0;i<8;i++)v[i]=h[i];for(int i=0;i<4;i++)v[8+i]=z+IV[i];v[12]=z;v[13]=z;v[14]=z+len;v[15]=z+fl;
#pragma GCC unroll 7
 for(int r=0;r<7;r++){const unsigned char*s=S[r];G(0,4,8,12,m[s[0]],m[s[1]])G(1,5,9,13,m[s[2]],m[s[3]])G(2,6,10,14,m[s[4]],m[s[5]])G(3,7,11,15,m[s[6]],m[s[7]])
  G(0,5,10,15,m[s[8]],m[s[9]])G(1,6,11,12,m[s[10]],m[s[11]])G(2,7,8,13,m[s[12]],m[s[13]])G(3,4,9,14,m[s[14]],m[s[15]])}
 for(int i=0;i<8;i++)h[i]=v[i]^v[i+8];}
V M[64*16],h[8];
__m128i X[1920],Y[1920],Z[1920],K[15];
__attribute__((noinline)) void ctr(int R){for(int i=0;i<1920;i+=8){__m128i b[8];for(int j=0;j<8;j++)b[j]=_mm_set_epi64x(7,i+j)^K[0];
 for(int r=1;r<R;r++)for(int j=0;j<8;j++)b[j]=_mm_aesenc_si128(b[j],K[r]);for(int j=0;j<8;j++)Z[i+j]=X[i+j]^_mm_aesenclast_si128(b[j],K[R]);}}
int main(){V z={0};for(int i=0;i<8;i++)h[i]=z+IV[i];cmp(h,M,0,11);
 printf("W%d blake3 empty vector %s\n",W,(h[0][0]==0xb94913af&&h[1][W-1]==0xa6a1f9f5&&h[7][1]==0x62321fe4)?"OK":"BAD");
 for(int i=0;i<8;i++)h[i]=z+IV[i];M[0]=z+0x636261;cmp(h,M,3,11);printf("abc vector %s\n",(h[0][0]==0xacb33764&&h[1][0]==0x33514638)?"OK":"BAD");
 u64 t=BEST(500,for(int i=0;i<64;i++)cmp(h,M+16*i,64,0));printf("W%d blake3 %.1f cycles/call (lane-major input, no transpose) %x\n",W,(double)t/64/W,h[0][0]);
 if(W==4){u64 s=12345;for(int i=0;i<1920;i++){u64 a[4];for(int j=0;j<4;j++){s^=s<<13;s^=s>>7;s^=s<<17;a[j]=s;}X[i]=_mm_set_epi64x(a[0],a[1]);Y[i]=_mm_set_epi64x(a[2],a[3]);if(i<15)K[i]=Y[i];}
  printf("AES-CTR 30720 B: 10r %lu, 14r %lu cycles (random round keys)\n",BEST(300,ctr(10)),BEST(300,ctr(14)));
  struct timespec a,b;clock_gettime(CLOCK_MONOTONIC,&a);t=__rdtsc();do clock_gettime(CLOCK_MONOTONIC,&b);while((b.tv_sec-a.tv_sec)*1e9+b.tv_nsec-a.tv_nsec<2e8);
  printf("counter %.2f GHz\n",(__rdtsc()-t)/((b.tv_sec-a.tv_sec)*1e9+b.tv_nsec-a.tv_nsec));}}
