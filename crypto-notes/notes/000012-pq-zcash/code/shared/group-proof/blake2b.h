// blake2b.h: G, long G', G'' as whole one-block BLAKE2b-512 calls, no key, salt or personal. C or C++ (GCC vectors).
// call = tag 8 | slot 40 | data 80. tag = a (1 G, 2 long G', 3 G'', 4 round queries of G), first + 2 last, r (first call only), 0, LE32 number (index i of an inner call; answer block j of the last)
// input of n bytes: k = (n-1) div 80 (0 if n = 0), r = n - 80k; call 0 holds GBP + role (spaces to 40 B, role <= 28) and the FIRST r bytes, zero-filled; call i > 0 holds 40 B of call i-1's output and 80 bytes
// answer = blocks j = 0, 1, .. of 64 B (j < 2^32). Digest = bytes 0-31; round query: ground 0-3, link 32-63, coins from block 1; tape region r starts at j = r << 20
// n < 80 * 2^32
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifndef GB_TYPES
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
#endif
static const u64 B2IV[8]={0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179};
#define B2G(a,b,c,d,x,y) v[a]+=v[b]+w[x]; v[d]^=v[a]; v[d]=v[d]>>32|v[d]<<32; v[c]+=v[d]; v[b]^=v[c]; v[b]=v[b]>>24|v[b]<<40; v[a]+=v[b]+w[y]; v[d]^=v[a]; v[d]=v[d]>>16|v[d]<<48; v[c]+=v[d]; v[b]^=v[c]; v[b]=v[b]>>63|v[b]<<1;
#define B2R(a,b,c,d,e,f,g,h,i,j,k,l,n,o,p,q) B2G(0,4,8,12,a,b)B2G(1,5,9,13,c,d)B2G(2,6,10,14,e,f)B2G(3,7,11,15,g,h)B2G(0,5,10,15,i,j)B2G(1,6,11,12,k,l)B2G(2,7,8,13,n,o)B2G(3,4,9,14,p,q)
#define B2H(i) (B2IV[i]^((i)?0:0x01010040))
// o[0..N) = BLAKE2b-512 of the 128 bytes w, no key, salt or personal
#define B2(T,N) {T v[16],z_={0}; _Pragma("GCC unroll 8") for(int i=0;i<8;i++)v[i]=z_+B2H(i),v[8+i]=z_+(B2IV[i]^(i==4?128:i==6?~0ULL:0)); B2R(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15) B2R(14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3) B2R(11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4) B2R(7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8) B2R(9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13) B2R(2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9) B2R(12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11) B2R(13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10) B2R(6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5) B2R(10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0) B2R(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15) B2R(14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3) _Pragma("GCC unroll 8") for(int i=0;i<N;i++)o[i]=v[i]^v[8+i]^B2H(i);}
static __attribute__((noinline)) void b2c(const u64*w,u64*o)B2(u64,8)
// oracle a (1 G, 2 long G', 3 G'', 4 round queries of G), role, data p: m = the last call less its number. Call = tag 8 | role or link 40 | data 80; tag = a, first + 2 last, length (first call), 0, LE32 number
static void b2in(int a,const char*role,const u8*p,u64 n,u64*m){u64 k=n?(n-1)/80:0,r=n-80*k,t=a|256|r<<16,y[8]; char b[48]; snprintf(b,48,GBP "%-28s",role); memset(m,0,128); memcpy(m+1,b,40); memcpy(m+6,p,r); p+=r; for(u64 i=0;i<k;i++,p+=80,t=a){*m=t|i<<32; b2c(m,y); memcpy(m+1,y,40); memcpy(m+6,p,80);} *m=t|512;}
static void b2out(const u64*m,u32 j,void*o){u64 w[16],y[8]; memcpy(w,m,128); *w|=(u64)j<<32; b2c(w,y); memcpy(o,y,64);}
#ifdef __AVX512F__
#define GBW 8
#else
#define GBW 4
#endif
typedef u64 GBV __attribute__((vector_size(8*GBW)));
