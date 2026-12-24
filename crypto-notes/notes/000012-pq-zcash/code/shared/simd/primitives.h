// Vector primitives. SB is the AES key length in bytes (16 or 32).
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <x86intrin.h>
typedef __m512i Z; typedef uint8_t u8; typedef uint64_t u64; typedef unsigned __int128 u128;
#define X(a,b) _mm512_xor_si512(a,b)
#define X3(a,b,c) _mm512_ternarylogic_epi64(a,b,c,0x96)
#define AF(x,m) _mm512_gf2p8affine_epi64_epi8(x,m,0)
#define B64(q) _mm512_set1_epi64(q)
#define AL __attribute__((aligned(64)))
#define INL static inline __attribute__((always_inline))
#ifndef SB
#define SB 16
#endif
#define SW (SB/16)
#define NR (SB==16?10:14)
static u8 gm(u8 a,u8 b){u8 r=0;for(int i=0;i<8;i++){if(b>>i&1)r^=a;a=(a<<1)^((a>>7)*0x1b);}return r;}
static u8 gi(u8 a){for(int b=1;b<256;b++)if(gm(a,b)==1)return b;return 0;}
static u64 MT[256];
static u64 mat(const u8*col){u64 m=0;for(int o=0;o<8;o++){u8 r=0;for(int i=0;i<8;i++)r|=((col[i]>>o)&1)<<i;m|=(u64)r<<(8*(7-o));}return m;}
static u128 km(u128 a,u128 b){u128 r=0;for(int i=0;i<128;i++){if(b>>i&1)r^=a;a=(a<<1)^((a>>127)?0x87:0);}return r;}
// AES key schedule, 4 keys per zmm
INL Z ks(Z k,Z t){k=X(k,_mm512_bslli_epi128(k,4));return X3(k,_mm512_bslli_epi128(k,8),t);}
INL void sched(const Z*s,Z*rk){const Z rot=_mm512_set1_epi32(0x0c0f0e0d);int rc=1;rk[0]=s[0];
#if SB==16
 _Pragma("GCC unroll 10") for(int i=1;i<=10;i++){rk[i]=ks(rk[i-1],_mm512_aesenclast_epi128(_mm512_shuffle_epi8(rk[i-1],rot),_mm512_set1_epi32(rc)));rc=(rc<<1)^((rc>>7)*0x11b);}
#else
 rk[1]=s[1];
 _Pragma("GCC unroll 13") for(int i=2;i<=14;i++){ if(i&1) rk[i]=ks(rk[i-2],_mm512_aesenclast_epi128(_mm512_shuffle_epi32(rk[i-1],0xff),_mm512_setzero_si512()));
  else {rk[i]=ks(rk[i-2],_mm512_aesenclast_epi128(_mm512_shuffle_epi8(rk[i-1],rot),_mm512_set1_epi32(rc)));rc<<=1;}}
#endif
}
INL Z enc(Z x,const Z*rk){x=X(x,rk[0]);_Pragma("GCC unroll 14") for(int i=1;i<NR;i++)x=_mm512_aesenc_epi128(x,rk[i]);return _mm512_aesenclast_epi128(x,rk[NR]);}
// BLAKE3 compression, 16 lanes. The counter's low word is 16 ctr + lane, its high word is dom, and the only flag is KEYED_HASH
static const uint32_t IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
#define AD _mm512_add_epi32
#define G(a,b,c,d,x,y) a=AD(AD(a,x),b);d=_mm512_ror_epi32(X(d,a),16);c=AD(c,d);b=_mm512_ror_epi32(X(b,c),12);a=AD(AD(a,y),b);d=_mm512_ror_epi32(X(d,a),8);c=AD(c,d);b=_mm512_ror_epi32(X(b,c),7);
#define RD(a,b,c,d,e,f,g,h,i,j,k,l,n,o,p,q) G(v0,v4,v8,vc,m[a],m[b])G(v1,v5,v9,vd,m[c],m[d])G(v2,v6,va,ve,m[e],m[f])G(v3,v7,vb,vf,m[g],m[h])G(v0,v5,va,vf,m[i],m[j])G(v1,v6,vb,vc,m[k],m[l])G(v2,v7,v8,vd,m[n],m[o])G(v3,v4,v9,ve,m[p],m[q])
static __attribute__((noinline)) void b3(const Z*cv,const Z*m,uint32_t ctr,uint32_t dom,Z*out){
 Z v0=cv[0],v1=cv[1],v2=cv[2],v3=cv[3],v4=cv[4],v5=cv[5],v6=cv[6],v7=cv[7],v8=_mm512_set1_epi32(IV[0]),v9=_mm512_set1_epi32(IV[1]),va=_mm512_set1_epi32(IV[2]),vb=_mm512_set1_epi32(IV[3]),
 vc=AD(_mm512_set1_epi32(ctr*16),_mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)),vd=_mm512_set1_epi32(dom),ve=_mm512_set1_epi32(64),vf=_mm512_set1_epi32(16);
 RD(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15) RD(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8) RD(3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1) RD(10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6)
 RD(12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4) RD(9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7) RD(11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13)
 out[0]=X(v0,v8);out[1]=X(v1,v9);out[2]=X(v2,va);out[3]=X(v3,vb);out[4]=X(v4,vc);out[5]=X(v5,vd);out[6]=X(v6,ve);out[7]=X(v7,vf);}
// transcript compression (32 B state, 64 B block), defined by the including program
void sx_sha(uint32_t*,const void*);
// keyed 16-lane interleaved hash of nz zmm (padded with zeros to 16), key/out 32 B
static void hash(uint32_t*st,const Z*d,int nz,int dom){Z cv[8],m[16];
 for(int i=0;i<8;i++)cv[i]=_mm512_set1_epi32(st[i]);
 int c=0;for(;c*16+16<=nz;c++)b3(cv,d+c*16,c,dom<<16|nz,cv);
 if(nz%16){for(int i=0;i<16;i++)m[i]=c*16+i<nz?d[c*16+i]:_mm512_setzero_si512();b3(cv,m,c,dom<<16|nz,cv);}
 for(int i=0;i<8;i++)sx_sha(st,cv+i);}
static void h1(uint32_t*st,const void*d,int len,int dom){uint32_t AL t[16]={0};memcpy(t,d,len);t[15]=dom|0x2000;sx_sha(st,t);}
static void xof(const uint32_t*st,Z*o,int nz,int dom){Z key[8],m[16];for(int i=0;i<8;i++)key[i]=_mm512_set1_epi32(st[i]);for(int i=0;i<16;i++)m[i]=_mm512_setzero_si512();for(int c=0;c*8<nz;c++)b3(key,m,c,(dom|0x1000)<<16,o+c*8);}
// 16x16 byte transpose inside each 128-bit lane: out[r] lane a byte j = in[j] lane a byte r
INL void tr16(Z*a){Z b[16];
 _Pragma("GCC unroll 4") for(int s=0;s<2;s++){
 _Pragma("GCC unroll 8") for(int i=0;i<8;i++){b[2*i]=_mm512_unpacklo_epi8(a[i],a[i+8]);b[2*i+1]=_mm512_unpackhi_epi8(a[i],a[i+8]);}
 _Pragma("GCC unroll 8") for(int i=0;i<8;i++){a[2*i]=_mm512_unpacklo_epi8(b[i],b[i+8]);a[2*i+1]=_mm512_unpackhi_epi8(b[i],b[i+8]);}}}
// GF(2^128) x4
#define CL(a,b,i) _mm512_clmulepi64_epi128(a,b,i)
INL Z red(Z lo,Z mi,Z hi){const Z p=B64(0x87);mi=X3(mi,CL(hi,p,1),_mm512_bslli_epi128(hi,8));return X3(lo,CL(mi,p,1),_mm512_bslli_epi128(mi,8));}
INL Z sw(Z a){return X(a,_mm512_shuffle_epi32(a,0x4e));}
// a*r with r fixed: r0=r, r1=r*x^64 ; 4 clmul + 1 reduce
INL Z mfix(Z a,Z r0,Z r1,Z add){Z lo=X3(CL(a,r0,0),CL(a,r1,1),add),mi=X(CL(a,r0,0x10),CL(a,r1,0x11));return X3(lo,CL(mi,B64(0x87),1),_mm512_bslli_epi128(mi,8));}
static u128 hx(Z a){u128 AL t[4];_mm512_store_si512(t,a);return t[0]^t[1]^t[2]^t[3];}
static Z bk(u128 a){return _mm512_broadcast_i32x4(_mm_loadu_si128((__m128i*)&a));}
static u128 kf(u128 a,u128 b){Z x=bk(a),y=bk(b);u128 AL t[4];_mm512_store_si512(t,red(CL(x,y,0),X(CL(x,y,1),CL(x,y,0x10)),CL(x,y,0x11)));return t[0];}
static u8 F[16]; static u128 FW[128],BW[128]; static u64 FM[16][16],BM[16][16];
static u128 app(const u128*M,u128 a){u128 r=0;for(int i=0;i<128;i++)if(a>>i&1)r^=M[i];return r;}
static void fields(void){for(int c=0;c<256;c++){u8 col[8];for(int i=0;i<8;i++)col[i]=gm(c,1<<i);MT[c]=mat(col);}
 u128 be=0,E[256];for(u128 r=3;!be;r++){u128 g=1,t=r;for(int i=0;i<16;i++){g=km(g,t);for(int j=0;j<8;j++)t=km(t,t);}u128 p=g;for(int e=1;e<255&&!be;e++,p=km(p,g)){u128 p2=km(p,p),p4=km(p2,p2);if((km(p4,p4)^p4^km(p2,p)^p^1)==0)be=p;}}
 u128 bp[8];bp[0]=1;for(int i=1;i<8;i++)bp[i]=km(bp[i-1],be);for(int c=0;c<256;c++){E[c]=0;for(int i=0;i<8;i++)if(c>>i&1)E[c]^=bp[i];}
 u128 f[17]={1},t=2;for(int i=0;i<16;i++){for(int j=i+1;j>=0;j--)f[j]=(j?f[j-1]:0)^km(f[j],t);for(int j=0;j<8;j++)t=km(t,t);}
 for(int i=0;i<16;i++){int c=0;while(c<256&&E[c]!=f[i])c++;if(c==256)abort();F[i]=c;}
 u128 A[128];for(int i=0;i<128;i++){A[i]=FW[i]=km(bp[i%8],(u128)1<<(i/8));BW[i]=(u128)1<<i;}
 for(int c=0;c<128;c++){int p=c;while(!(A[p]>>c&1))p++;u128 s=A[p];A[p]=A[c];A[c]=s;s=BW[p];BW[p]=BW[c];BW[c]=s;for(int r=0;r<128;r++)if(r!=c&&(A[r]>>c&1))A[r]^=A[c],BW[r]^=BW[c];}
 for(int o=0;o<16;o++)for(int i=0;i<16;i++){u8 c1[8],c2[8];for(int b=0;b<8;b++)c1[b]=FW[8*i+b]>>(8*o),c2[b]=BW[8*i+b]>>(8*o);FM[o][i]=mat(c1);BM[o][i]=mat(c2);}}
// byte planes in (stride), bit matrix, K-element layout out
INL void conv(const Z*in,int st,u64 M[16][16],Z*o){Z x[16];for(int i=0;i<16;i++)x[i]=in[i*st];
 for(int r=0;r<16;r++){Z a=X(AF(x[0],B64(M[r][0])),AF(x[1],B64(M[r][1])));_Pragma("GCC unroll 7") for(int i=2;i<16;i+=2)a=X3(a,AF(x[i],B64(M[r][i])),AF(x[i+1],B64(M[r][i+1])));o[r]=a;} tr16(o);}
