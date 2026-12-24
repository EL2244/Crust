// prover-side G (BLAKE3) and h (TurboSHAKE128 with domain byte)
#define SB 32
#include "../../../shared/simd/primitives.h"
#define KR 12
typedef uint32_t u32;
static const u8 SG[7][16]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},{2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},{3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1},{10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6},{12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4},{9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7},{11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13}};
static u32 AL GI[28][16];static __attribute__((constructor)) void gin(){for(int r=0;r<28;r++)for(int i=0;i<16;i++)GI[r][i]=SG[r/4][r%4/2*8+2*(i%4)+r%2]+16*(i/4&1);}
#define B128(p) _mm512_broadcast_i32x4(_mm_loadu_si128((__m128i*)(p)))
// four compressions in row form; m[0..3] blocks (one=1: the same block); d=(ctr lo,hi,len,flags); o[0..3] rows of the 64 B outputs
INL void c4(Z a,Z b,Z d,const Z*m,const int one,Z*o){Z c=B128(IV),a0=a,b0=b;
#define MG(r) (one?_mm512_permutexvar_epi32(*(Z*)GI[r],m[0]):_mm512_mask_blend_epi32(0xff00,_mm512_permutex2var_epi32(m[0],*(Z*)GI[r],m[1]),_mm512_permutex2var_epi32(m[2],*(Z*)GI[r],m[3])))
 _Pragma("unroll")for(int r=0;r<28;r+=4){G(a,b,c,d,MG(r),MG(r+1))b=_mm512_shuffle_epi32(b,0x39);c=_mm512_shuffle_epi32(c,0x4e);d=_mm512_shuffle_epi32(d,0x93);
  G(a,b,c,d,MG(r+2),MG(r+3))b=_mm512_shuffle_epi32(b,0x93);c=_mm512_shuffle_epi32(c,0x4e);d=_mm512_shuffle_epi32(d,0x39);}
 o[0]=X(a,c);o[1]=X(b,d);o[2]=X(c,a0);o[3]=X(d,b0);}
INL void tr4(Z*a){Z p=_mm512_shuffle_i64x2(a[0],a[1],0x44),q=_mm512_shuffle_i64x2(a[0],a[1],0xee),r=_mm512_shuffle_i64x2(a[2],a[3],0x44),s=_mm512_shuffle_i64x2(a[2],a[3],0xee);a[0]=_mm512_shuffle_i64x2(p,r,0x88);a[1]=_mm512_shuffle_i64x2(p,r,0xdd);a[2]=_mm512_shuffle_i64x2(q,s,0x88);a[3]=_mm512_shuffle_i64x2(q,s,0xdd);}
static __attribute__((noinline)) void c41(const void*cv,const Z*m,u32 t,int inc,u32 len,u32 fl,Z*o){c4(B128(cv),B128((u8*)cv+16),_mm512_setr_epi32(t,0,len,fl,t+inc,0,len,fl,t+2*inc,0,len,fl,t+3*inc,0,len,fl),m,1,o);tr4(o);}
INL Z ldn(const u8*p,int n){return _mm512_maskz_loadu_epi8(n>63?~0ULL:n<1?0:(1ULL<<n)-1,p);}
static void b3x(void*out,int ol,const void*key,int kf_,const u8*in,int len){static u32 AL cv[64][8];Z o[4],m[4];u32 AL k[8],fl;int nc=len?(len+1023)/1024:1,bl;
 if(nc==1){memcpy(k,key,32);fl=1;for(;len>64;len-=64,in+=64,fl=0){m[0]=ldn(in,64);c41(k,m,0,0,64,fl|kf_,o);memcpy(k,o,32);}m[0]=ldn(in,len);bl=len;fl|=2;}
 else{for(int c=0;c<nc;c+=4){Z a=B128(key),b=B128((u8*)key+16);for(int j=0;j<16;j++){u32 AL d[16]={0};int mk=0;for(int l=0;l<4;l++){int r=len-1024*(c+l)-64*j;m[l]=ldn(in+1024*(c+l)+64*j,r);d[4*l]=c+l;d[4*l+2]=r>64?64:r;d[4*l+3]=kf_|!j|2*(j==15||r<=64);if(r>0)mk|=15<<4*l;}if(!mk)break;
    c4(a,b,*(Z*)d,m,0,o);a=_mm512_mask_mov_epi32(a,mk,o[0]);b=_mm512_mask_mov_epi32(b,mk,o[1]);}for(int l=0;l<4;l++)memcpy(cv[c+l],(u8*)&a+16*l,16),memcpy(cv[c+l]+4,(u8*)&b+16*l,16);}
  for(;nc>2;nc=(nc+1)/2){for(int c=0;c<nc/2;c+=4){c4(B128(key),B128((u8*)key+16),_mm512_set4_epi32(4|kf_,64,0,0),(Z*)cv[2*c],0,o);u32 t[8];memcpy(t,cv[nc-1],32);for(int l=0;l<4&&c+l<nc/2;l++)memcpy(cv[c+l],(u8*)o+16*l,16),memcpy(cv[c+l]+4,(u8*)(o+1)+16*l,16);}if(nc&1)memcpy(cv[nc/2],cv[nc-1],32);}
  memcpy(k,key,32);m[0]=*(Z*)cv;bl=64;fl=4;}
 for(int t=0;64*t<ol;t+=4){c41(k,m,t,1,bl,fl|8|kf_,o);memcpy((u8*)out+64*t,o,ol-64*t>256?256:ol-64*t);}}
static const u64 RC[24] __attribute__((used))={0x1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008};
#define KP(N,T,X3,RL,CHI,BC) INL void N##r(const T*a,T*e,u64 rc){T c[5],d[5];_Pragma("unroll")for(int i=0;i<5;i++)c[i]=X3(X3(a[i],a[i+5],a[i+10]),a[i+15],a[i+20]),d[i]=RL(c[i],1);\
 static const u8 I[25]={0,6,12,18,24,3,9,10,16,22,1,7,13,19,20,4,5,11,17,23,2,8,14,15,21},R[25]={0,44,43,21,14,28,20,3,45,61,1,6,25,8,18,27,36,10,15,56,62,55,39,41,2};\
 _Pragma("unroll")for(int o=0;o<25;o+=5){T p[5];_Pragma("unroll")for(int x=0;x<5;x++){int i=I[o+x];p[x]=RL(X3(a[i],c[(i+4)%5],d[(i+1)%5]),R[o+x]);}_Pragma("unroll")for(int x=0;x<5;x++)e[o+x]=CHI(p[x],p[(x+1)%5],p[(x+2)%5]);}e[0]^=BC(rc);}\
 INL void N(T*a){T e[25];for(int r=24-KR;r<24;r+=2){N##r(a,e,RC[r]);N##r(e,a,RC[r+1]);}}
typedef u64 v8 __attribute__((vector_size(64)));
#define RLZ(x,r) ((r)?(Z)((v8)(x)<<(r)|(v8)(x)>>(64-(r)&63)):(x))
#define CHZ(a,b,c) _mm512_ternarylogic_epi64(a,b,c,0xd2)
KP(kp8,Z,X3,RLZ,CHZ,B64)
#ifdef __AVX512VL__
typedef u64 v2 __attribute__((vector_size(16)));typedef __m128i S1;
#define X3S(a,b,c) _mm_ternarylogic_epi64(a,b,c,0x96)
#define RLS(x,r) ((r)?(S1)((v2)(x)<<(r)|(v2)(x)>>(64-(r)&63)):(x))
#define CHS(a,b,c) _mm_ternarylogic_epi64(a,b,c,0xd2)
#define BC1 _mm_cvtsi64_si128
#else
typedef u64 S1;
#define X3S(a,b,c) ((a)^(b)^(c))
#define RLS(x,r) ((x)<<(r)|(x)>>(64-(r)&63))
#define CHS(a,b,c) ((a)^(~(b)&(c)))
#define BC1
#endif
KP(kp1,S1,X3S,RLS,CHS,BC1)
#define PADW(d) ((u64)(d))
// message = 160 B blocks, each but the last followed by an 8 B filler (block 0: tag; others 0); w = nw words per lane
#define U_(n) _Pragma("unroll")for(int i=0;i<n;i++)
INL void kpl(Z*a,Z*o){Z e[25];kp8r(a,e,RC[24-KR]);for(int r=25-KR;r<23;r+=2){kp8r(e,a,RC[r]);kp8r(a,e,RC[r+1]);}kp8r(e,a,RC[23]);U_(4)o[i]=a[i];}
// w holds nb>=2 full blocks of 20 words, already padded unless the pad falls in word 20 (l20)
static __attribute__((noinline)) void spgp(const Z*w,int nb,Z tag,u64 l20,Z*o){Z s[25];U_(25)s[i]=i<20?w[i]:i>20?_mm512_setzero_si512():tag;do{kp8(s);w+=20;U_(20)s[i]=X(s[i],w[i]);}while(--nb>1);s[20]=X(s[20],B64(l20|1ULL<<63));kpl(s,o);}
#define ND(a) static __attribute__((noinline)) void nd##a(const Z*w,Z*o){Z s[25];U_(25)s[i]=i<4*a?w[i]:B64((i==4*a?PADW(65):0)|(u64)(i==20)<<63);kpl(s,o);}
static __attribute__((noinline)) void spg1(const u64*w,int nw,int dom,void*o){S1 s[25];u64 t[21]={0};int l=(nw-1)/20*20;memcpy(t,w+l,8*(nw-l));t[nw-l]=PADW(dom);t[20]^=1ULL<<63;_Pragma("unroll")for(int i=0;i<25;i++)s[i]=BC1(0);
 for(int p=0;p<=l;p+=20){const u64*x=p<l?w+p:t;_Pragma("unroll")for(int i=0;i<20;i++)s[i]^=BC1(x[i]);s[20]^=BC1(p<l?0:t[20]);kp1(s);}for(int i=0;i<4;i++)memcpy((u64*)o+i,s+i,8);}
INL void trq(const Z*x,Z*m){Z t[8];_Pragma("unroll")for(int g=0;g<4;g++){t[g]=_mm512_unpacklo_epi64(x[2*g],x[2*g+1]);t[4+g]=_mm512_unpackhi_epi64(x[2*g],x[2*g+1]);}tr4(t);tr4(t+4);_Pragma("unroll")for(int a=0;a<4;a++)m[2*a]=t[a],m[2*a+1]=t[4+a];}
// long messages: <=4 blocks one sponge (domain 16+dom); else P chunks of c blocks (last zero padded; domain 48+dom), digests under one sponge (16+dom)
static void hlong(const void*msg,int ne,int dom,void*o){int nb=(ne+9)/10;if(nb<=4)return spg1(msg,2*ne,16+dom,o);int c=nb<=20?(nb+4)/5:(nb+7)/8,P=(nb+c-1)/c;static Z w[420];Z d[4];u64 AL t[32];
 for(int j=0;j<20*c;j+=8){Z x[8];U_(8)x[i]=ldn((u8*)msg+160*c*i+8*j,16*ne-160*c*i-8*j);trq(x,w+j);}if(c<2){Z s[25];U_(25)s[i]=i<20?w[i]:B64(i==20?PADW(48+dom)|1ULL<<63:0);kpl(s,d);}else spgp(w,c,_mm512_setzero_si512(),PADW(48+dom),d);for(int i=0;i<32;i++)t[i]=((u64*)(d+i%4))[i/4];spg1(t,4*P,16+dom,o);}
