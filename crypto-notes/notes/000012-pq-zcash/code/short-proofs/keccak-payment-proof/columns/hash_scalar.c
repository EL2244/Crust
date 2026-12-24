// verifier-side G and h: scalar, byte-level, from RFC 9861 / FIPS 202 / BLAKE3 spec. dom<32.
#include <stdint.h>
#include <string.h>
#define KR 12
typedef uint8_t u8;typedef uint32_t u32;typedef uint64_t u64;int v_h,v_g,v_kept,v_gc;
#include "../../../shared/keccakf.h"
static void kf(u64*s){keccak_rounds(s,24-KR,KR);v_h++;}
void v_ts(const u8*m,int n,int D,u8*o){u64 s[25]={0};u8*b=(u8*)s;int p=0;for(int i=0;i<n;i++){b[p++]^=m[i];if(p==168)kf(s),p=0;}b[p]^=D;b[167]^=128;kf(s);memcpy(o,s,32);}
void v_enc(const u8*m,int n,u64 tag,int D,u8*o){static u8 b[4096];int p=0;for(int i=0;i<n;i+=160){int l=n-i>160?160:n-i;memcpy(b+p,m+i,l);p+=l;if(i+l<n)memcpy(b+p,&tag,8),p+=8,tag=0;}v_ts(b,p,D,o);}
void v_long(const u8*m,int ne,int dom,u8*o){int nb=(ne+9)/10;if(nb<=4){v_enc(m,16*ne,0,16+dom,o);return;}int c=nb<=20?(nb+4)/5:(nb+7)/8,P=(nb+c-1)/c;static u8 z[32768];u8 d[256];memset(z,0,160*c*P);memcpy(z,m,16*ne);for(int i=0;i<P;i++)v_enc(z+160*c*i,160*c,0,48+dom,d+32*i);v_enc(d,32*P,0,16+dom,o);}
static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
static void cp(const u32*cv,const u8*bk,int len,u32 t,u32 fl,u32*o){u32 v[16],m[16]={0},n[16];static const u8 P[16]={2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};memcpy(m,bk,len);memcpy(v,cv,32);memcpy(v+8,IV,16);v[12]=t;v[13]=0;v[14]=len;v[15]=fl;
 for(int r=0;r<7;r++){for(int i=0;i<8;i++){int k=i/4,a=i%4,b=4+(i+k)%4,c=8+(i+2*k)%4,d=12+(i+3*k)%4;for(int j=0;j<2;j++){int s=j?8:16,u=j?7:12;v[a]+=v[b]+m[2*i+j];v[d]^=v[a];v[d]=v[d]>>s|v[d]<<(32-s);v[c]+=v[d];v[b]^=v[c];v[b]=v[b]>>u|v[b]<<(32-u);}}for(int i=0;i<16;i++)n[i]=m[P[i]];memcpy(m,n,64);}
 for(int i=0;i<8;i++)n[i]=v[i]^v[i+8],n[i+8]=v[i+8]^cv[i];memcpy(o,n,64);v_gc++;}
static void nd(const u32*k,int f,const u8*in,int len,int c,u8*out,int ol){u32 cv[16],o[16];u8 b[64];int fl;memcpy(cv,k,32);if(len>1024){int l=1024;while(2*l<len)l*=2;nd(k,f,in,l,c,b,0);nd(k,f,in+l,len-l,c+l/1024,b+32,0);in=b;len=64;fl=4;c=0;}
 else{fl=1;for(;len>64;len-=64,in+=64,fl=0)cp(cv,in,64,c,f|fl,cv);fl|=2;}if(!ol){cp(cv,in,len,c,f|fl,o);memcpy(out,o,32);}for(int t=0;64*t<ol;t++)cp(cv,in,len,t,f|fl|8,o),memcpy(out+64*t,o,ol-64*t>64?64:ol-64*t);}
void v_b3(void*o,int ol,const void*key,const void*in,int len){nd(key?key:IV,key?16:0,in,len,0,o,ol);}
void fsv_q(u8*st,const void*in,int len,void*coins,int n){static u8 o[8192];v_b3(o,32+16*n,0,in,len);memcpy(st,o,32);memcpy(coins,o+32,16*n);v_g++;}
void fsv_kept(u8*st,const void*m,int len,void*coins,int n){u8 b[128];memcpy(b,st,32);memcpy(b+32,m,len);v_kept+=len;
#ifdef ZKT
memset(b+32,0,len);
#endif
fsv_q(st,b,32+len,coins,n);}
void fsv_long(u8*st,const void*m,int ne,int dom,void*coins,int n){u8 d[32];v_long(m,ne,dom,d);fsv_kept(st,d,32,coins,n);}
