// BLAKE3 and the node transcript
#include "params.h"
#include "blake3.h"
static void xof(const u32*cv,const u32*m,u32 len,u32 fl,u8*o,size_t ol){u64 c=0; if(ol>=256){V k[8],w[16],r[16],t[16]; for(int i=0;i<8;i++)k[i]=_mm512_set1_epi32(cv[i]); for(int i=0;i<16;i++)w[i]=_mm512_set1_epi32(m[i]);
  while(ol){b3c16(k,w,_mm512_add_epi32(IOTA16,_mm512_set1_epi32(c)),len,fl|B3R,r,r+8); b3t16((u8*)r,64,t); size_t q=ol<1024?ol:1024; memcpy(o,t,q); o+=q;ol-=q;c+=16;} return;}
 while(ol){u32 r[16]; b3c(cv,m,c++,len,fl|B3R,r); size_t q=ol<64?ol:64; memcpy(o,r,q); o+=q;ol-=q;}}
// last block of a chunk left uncompressed
static u32 chunk(const u32*K,u32 kf,const u8*p,size_t n,u64 ctr,u32*cv,u32*m,u32*len){u32 r[16],fl=B3S|kf; memcpy(cv,K,32); while(n>64){memcpy(m,p,64); b3c(cv,m,ctr,64,fl,r); memcpy(cv,r,32); fl=kf;p+=64;n-=64;} memset(m,0,64); memcpy(m,p,n); *len=n; return fl|B3E;}
static void b3x(const u32*K,u32 kf,void*out,size_t ol,const void*in,size_t n){const u8*p=in; u32 cv[8],m[16],r[16],len,fl; if(n<=1024){fl=chunk(K,kf,p,n,0,cv,m,&len); xof(cv,m,len,fl,out,ol); return;}
 size_t k=(n+1023)/1024,c=0; u32 sb[8*64+16],*t=k<=64?sb:malloc(32*k+64);
 for(;(c+16)*1024<=n;c+=16){V v[16],w[16]; for(int i=0;i<8;i++)v[i]=_mm512_set1_epi32(K[i]); for(int j=0;j<16;j++){b3t16(p+c*1024+64*j,1024,w); b3c16(v,w,_mm512_add_epi32(IOTA16,_mm512_set1_epi32(c)),64,kf|(j?0:B3S)|(j==15?B3E:0),v,0);} for(int l=0;l<16;l++)for(int i=0;i<8;i++)t[8*(c+l)+i]=((u32*)(v+i))[l];}
 for(;c<k;c++){size_t q=n-c*1024; fl=chunk(K,kf,p+c*1024,q<1024?q:1024,c,cv,m,&len); b3c(cv,m,c,len,fl,r); memcpy(t+8*c,r,32);}
 while(k>2){size_t i=0; for(;i+16<=k/2;i+=16){V v[8],w[16]; for(int j=0;j<8;j++)v[j]=_mm512_set1_epi32(K[j]); b3t16((u8*)(t+16*i),64,w); b3c16(v,w,_mm512_setzero_si512(),64,B3P|kf,v,0); for(int l=0;l<16;l++)for(int j=0;j<8;j++)t[8*(i+l)+j]=((u32*)(v+j))[l];}
  for(;i<k/2;i++){b3c(K,t+16*i,0,64,B3P|kf,r); memcpy(t+8*i,r,32);} if(k&1)memmove(t+8*(k/2),t+8*(k-1),32); k=(k+1)/2;}
 xof(K,t,64,B3P|kf,out,ol); if(t!=sb)free(t);}
void b3(void*out,size_t ol,const void*in,size_t n){b3x(B3IV,0,out,ol,in,n);}
static const u32*const KT=(const u32*)"pq-batch-node-transcript-key-256"; void b3t(void*out,size_t ol,const void*in,size_t n){b3x(KT,B3K,out,ol,in,n);} // keyed_hash
// buf: [cap 8 B hidden][st 32][pending][0xA1]. absorb: st=BLAKE3(st|pending|0xA1). squeeze: XOF(st|nonce8|g|0xA2): bytes 0..3 ground test, 32..63 new st, 64.. coins.
static void need(Tr*t,size_t n){size_t*c=(size_t*)(t->buf-64); if(t->nb+n+40>*c){size_t q=2*(t->nb+n+40); c=realloc(c,q+64); *c=q; t->buf=(u8*)c+64;}}
void tr_init(Tr*t,u8*pf,size_t len,int ver){memset(t,0,sizeof*t); t->pf=pf;t->len=len;t->ver=ver; size_t*c=malloc((1<<16)+64); *c=1<<16; t->buf=(u8*)c+64; b3t(t->st,32,"batch node state",16);}
void tr_pub(Tr*t,const void*p,size_t n){need(t,n); memcpy(t->buf+32+t->nb,p,n); t->nb+=n;}
void tr_raw(Tr*t,void*p,size_t n){if(t->n+n>t->len||t->n+n<n){t->bad=1; if(t->ver)memset(p,0,n); else abort(); return;} if(t->ver)memcpy(p,t->pf+t->n,n); else memcpy(t->pf+t->n,p,n); t->n+=n;}
void tr_sendb(Tr*t,void*p,size_t n){tr_raw(t,p,n); tr_pub(t,p,n);}
double g_t,g_n,g_e;
#ifndef GMIN
#define GMIN 0 // grinds of at most GMIN bits are skipped
#endif
static __attribute__((noinline)) u32 grind(const u32*w,u32 mk){V m[16],c[16]; _Pragma("GCC unroll 16") for(int i=0;i<16;i++)m[i]=i<8||i==10?_mm512_set1_epi32(w[i]):_mm512_setzero_si512();
 {V v[16]; _Pragma("GCC unroll 8") for(int i=0;i<8;i++)v[i]=_mm512_set1_epi32(KT[i]),v[8+i]=_mm512_set1_epi32(i<4?B3IV[i]:i<6?0:i==6?42:B3K|B3S|B3E|B3R); B3G(0,4,8,12,m[0],m[1])B3G(1,5,9,13,m[2],m[3])B3G(2,6,10,14,m[4],m[5])B3G(3,7,11,15,m[6],m[7])B3G(1,6,11,12,m[10],m[11])B3G(2,7,8,13,m[12],m[13])B3G(3,4,9,14,m[14],m[15]) _Pragma("GCC unroll 16") for(int i=0;i<16;i++)c[i]=v[i];}
 for(u32 nn=0;;nn+=16){V v[16]; _Pragma("GCC unroll 16") for(int i=0;i<16;i++)v[i]=c[i]; m[8]=_mm512_add_epi32(IOTA16,_mm512_set1_epi32(nn)); B3G(0,5,10,15,m[8],m[9])
  B3RD(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8) B3RD(3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1) B3RD(10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6) B3RD(12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4) B3RD(9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7) B3RD(11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13)
  __mmask16 q=_mm512_testn_epi32_mask(vx(v[0],v[8]),_mm512_set1_epi32(mk)); if(q)return nn+__builtin_ctz(q);}}
#ifdef SBP // g: log2 of the error times 2^128, or with bit 6 set the bits to grind. Rounds have error 2^-LAM; nonces take 1, 2 or 4 bytes
static int bits(Tr*t,int g){g=g&64?g&63:g+LAM-128; if(g<LAM-127)g=LAM-127; if(g<t->mn)g=t->mn; t->mn=0; return g>0?g:0;}
#define NW(g) ((g)<=2?1:(g)<=10?2:4)
#else
static int bits(Tr*t,int g){return g<=GMIN?0:g&63;}
#define NW(g) 4
#endif
void tr_xof(Tr*t,int g,F*o,size_t n){g=bits(t,g); if(t->nb){memcpy(t->buf,t->st,32); t->buf[32+t->nb]=0xA1; b3t(t->st,32,t->buf,33+t->nb); t->calls+=(33+t->nb+63)/64+(33+t->nb)/1024; t->nb=0;}
 u32 m[16]={0},nn=0,mk=g?(u32)(~0ULL>>(64-g)):0; memcpy(m,t->st,32); m[10]=g|0xA200;
 if(g){if(!t->ver){double t0=now(); nn=grind(m,mk); g_t+=now()-t0; g_n+=nn+16; g_e+=1L<<g;}
  if((u64)nn>>8*NW(g))abort(); tr_raw(t,&nn,NW(g)); m[8]=nn;}
 u8 sb[320],*b=n<=16?sb:malloc(64+16*n); xof(KT,m,42,B3K|B3S|B3E,b,64+16*n); t->calls+=1+(n+3)/4; if(*(u32*)b&mk)t->bad=1; memcpy(t->st,b+32,32); memcpy(o,b+64,16*n); if(b!=sb)free(b);}
