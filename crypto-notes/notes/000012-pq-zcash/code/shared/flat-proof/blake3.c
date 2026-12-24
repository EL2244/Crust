// blake3.c: BLAKE3
#include "field.h"
typedef uint32_t u32;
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
