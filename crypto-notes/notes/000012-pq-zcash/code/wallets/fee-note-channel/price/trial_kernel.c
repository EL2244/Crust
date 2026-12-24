// clang -O3 -march=native -DL=16 trial_kernel.c -o trial_kernel && ./trial_kernel 4096 262144 22   (keys, rows, tag bits; L = BLAKE3 lanes)
// trial kernel: q keys x R rows; row = random 16-byte block, compare t bits of tag
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <immintrin.h>
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
static uint64_t s=88172645463325252ULL;static uint64_t rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
// AES-256 key expansion (FIPS 197): a round key is the running XOR of the words of the key two rounds back, plus the substituted last word
static inline __m128i step(__m128i a,__m128i t){a^=_mm_slli_si128(a,4);a^=_mm_slli_si128(a,8);return a^t;}
#define ST(i,rc) K[i]=step(K[i-2],_mm_shuffle_epi32(_mm_aeskeygenassist_si128(K[i-1],rc),0xff));\
 if(i<14)K[i+1]=step(K[i-1],_mm_shuffle_epi32(_mm_aeskeygenassist_si128(K[i],0),0xaa));
static inline void expand(const uint8_t*k,__m128i*K){K[0]=_mm_loadu_si128((void*)k);K[1]=_mm_loadu_si128((void*)(k+16));
ST(2,1)ST(4,2)ST(6,4)ST(8,8)ST(10,16)ST(12,32)ST(14,64)}
#define CH 1024
static uint64_t aes_x1(const uint8_t*keys,int q,const __m128i*in,const __m128i*tg,long R,uint32_t m){uint64_t h=0;__m128i M=_mm_set_epi32(0,0,0,m);
 for(long c=0;c<R;c+=CH)for(int k=0;k<q;k++){const __m128i*K=(const __m128i*)(keys+240L*k);
  for(long i=c;i<c+CH;i+=8){__m128i x[8];for(int j=0;j<8;j++)x[j]=_mm_xor_si128(in[i+j],K[0]);
   for(int r=1;r<14;r++)for(int j=0;j<8;j++)x[j]=_mm_aesenc_si128(x[j],K[r]);
   for(int j=0;j<8;j++)h+=_mm_testz_si128(_mm_xor_si128(_mm_aesenclast_si128(x[j],K[14]),tg[i+j]),M);}}return h;}
#ifdef __VAES__
static uint64_t aes_x2(const uint8_t*keys,int q,const __m128i*in,const __m128i*tg,long R,uint32_t m){uint64_t h=0;__m256i M=_mm256_set1_epi32(m);
 for(long c=0;c<R;c+=CH)for(int k=0;k<q;k++){const __m128i*K0=(const __m128i*)(keys+240L*k);__m256i K[15];for(int r=0;r<15;r++)K[r]=_mm256_broadcastsi128_si256(K0[r]);
  for(long i=c;i<c+CH;i+=16){__m256i x[8];for(int j=0;j<8;j++)x[j]=_mm256_xor_si256(_mm256_load_si256((void*)(in+i+2*j)),K[0]);
   for(int r=1;r<14;r++)for(int j=0;j<8;j++)x[j]=_mm256_aesenc_epi128(x[j],K[r]);
   for(int j=0;j<8;j++){__m256i d=_mm256_and_si256(_mm256_xor_si256(_mm256_aesenclast_epi128(x[j],K[14]),_mm256_load_si256((void*)(tg+i+2*j))),M);
    h+=__builtin_popcount(_mm256_movemask_ps((__m256)_mm256_cmpeq_epi32(d,_mm256_setzero_si256()))&0x11);}}}return h;}
#ifdef __AVX512F__
static uint64_t aes_x4(const uint8_t*keys,int q,const __m128i*in,const __m128i*tg,long R,uint32_t m){uint64_t h=0;__m512i M=_mm512_set1_epi32(m);
 for(long c=0;c<R;c+=CH)for(int k=0;k<q;k++){const __m128i*K0=(const __m128i*)(keys+240L*k);__m512i K[15];for(int r=0;r<15;r++)K[r]=_mm512_broadcast_i32x4(K0[r]);
  for(long i=c;i<c+CH;i+=32){__m512i x[8];for(int j=0;j<8;j++)x[j]=_mm512_xor_si512(_mm512_load_si512((void*)(in+i+4*j)),K[0]);
   for(int r=1;r<14;r++)for(int j=0;j<8;j++)x[j]=_mm512_aesenc_epi128(x[j],K[r]);
   for(int j=0;j<8;j++)h+=__builtin_popcount(_mm512_mask_testn_epi32_mask(0x1111,_mm512_xor_si512(_mm512_aesenclast_epi128(x[j],K[14]),_mm512_load_si512((void*)(tg+i+4*j))),M));}}return h;}
#endif
#endif
// keyed BLAKE3, one compression, 16-byte message, L lanes over rows
#ifndef L
#define L 16
#endif
typedef uint32_t v __attribute__((vector_size(4*L)));
static const uint32_t IV[4]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A};
static const uint8_t SG[7][16]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},{2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},{3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1},{10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6},{12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4},{9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7},{11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13}};
#define RO(x,n) ((x>>n)|(x<<(32-n)))
#define AD(a,i) if(i<4)a+=m[i];
#define G(a,b,c,d,i,j) a+=b;AD(a,i) d^=a;d=RO(d,16);c+=d;b^=c;b=RO(b,12);a+=b;AD(a,j) d^=a;d=RO(d,8);c+=d;b^=c;b=RO(b,7);
static inline __attribute__((always_inline)) v b3(const uint32_t*k,const v*m){v x[16];v z={0};for(int i=0;i<8;i++)x[i]=z+k[i];for(int i=0;i<4;i++)x[8+i]=z+IV[i];x[12]=z;x[13]=z;x[14]=z+16;x[15]=z+(1|2|8|16);
#pragma unroll
 for(int r=0;r<7;r++){G(x[0],x[4],x[8],x[12],SG[r][0],SG[r][1])G(x[1],x[5],x[9],x[13],SG[r][2],SG[r][3])G(x[2],x[6],x[10],x[14],SG[r][4],SG[r][5])G(x[3],x[7],x[11],x[15],SG[r][6],SG[r][7])
 G(x[0],x[5],x[10],x[15],SG[r][8],SG[r][9])G(x[1],x[6],x[11],x[12],SG[r][10],SG[r][11])G(x[2],x[7],x[8],x[13],SG[r][12],SG[r][13])G(x[3],x[4],x[9],x[14],SG[r][14],SG[r][15])}
 return x[0]^x[8];}
static uint64_t blk(const uint8_t*keys,int q,const v*in,const v*tg,long R,uint32_t mk){v h={0};
 for(long c=0;c<R/L;c+=CH/L)for(int k=0;k<q;k++)for(long i=c;i<c+CH/L;i++){v o=(b3((const uint32_t*)(keys+32L*k),in+4*i)^tg[i])&mk;h-=(v)(o==0);}
 uint64_t t=0;for(int i=0;i<L;i++)t+=h[i];return t;}
int main(int c,char**a){int q=c>3?atoi(a[1]):0;long R=q>0?atol(a[2])/CH*CH:0;int t=R>0?atoi(a[3]):-1;if(t<0)return fprintf(stderr,"usage: trial_kernel KEYS ROWS BITS, with at least %d rows\n",CH),2;uint32_t m=t>=32?~0u:(1u<<t)-1;
 uint8_t*raw=aligned_alloc(64,32L*q+64),*ks=aligned_alloc(64,240L*q+64);__m128i*in=aligned_alloc(64,16*R),*tg=aligned_alloc(64,16*R);
 {uint8_t k[32],p[16],o[16];for(int i=0;i<32;i++)k[i]=i;for(int i=0;i<16;i++)p[i]=i*17;__m128i K[15];expand(k,K);__m128i x=_mm_xor_si128(_mm_loadu_si128((void*)p),K[0]);for(int r=1;r<14;r++)x=_mm_aesenc_si128(x,K[r]);x=_mm_aesenclast_si128(x,K[14]);_mm_storeu_si128((void*)o,x);printf("aes256 known answer (8ea2b7ca..): %02x%02x%02x%02x\n",o[0],o[1],o[2],o[3]);
  v mm[4];v z={0};for(int i=0;i<4;i++)mm[i]=z+((uint32_t*)p)[i];printf("b3 word0 key 00..1f msg 00 11 ..: %08x\n",b3((uint32_t*)k,mm)[0]);}
 for(long i=0;i<4L*q;i++)((uint64_t*)raw)[i]=rnd();for(long i=0;i<2*R;i++){((uint64_t*)in)[i]=rnd();((uint64_t*)tg)[i]=rnd();}
 double t0;for(int k=0;k<q;k++)expand(raw+32L*k,(__m128i*)(ks+240L*k));
 double n=(double)q*R;uint64_t h;
#define RUN(nm,e) t0=now();h=e;{double d=now()-t0;printf("%s q %d rows %ld: %.2f ns a trial, %.2f s, hits %lu (expected %.0f)\n",nm,q,R,d/n*1e9,d,h,n/((double)m+1));}
 RUN("aes256 1 block",aes_x1(ks,q,in,tg,R,m))
#ifdef __VAES__
 RUN("aes256 2 blocks",aes_x2(ks,q,in,tg,R,m))
#ifdef __AVX512F__
 RUN("aes256 4 blocks",aes_x4(ks,q,in,tg,R,m))
#endif
#endif
 printf("lanes %d ",L);RUN("blake3 keyed",blk(raw,q,(v*)in,(v*)tg,R,m))
 return 0;}
