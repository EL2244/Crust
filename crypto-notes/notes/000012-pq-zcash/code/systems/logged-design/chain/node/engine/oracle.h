// oracle.h: every call of G by the node (blake_calls.h: whole one-block BLAKE2b-512 calls). A role a use; all inputs are head 32 | label | fields
//  "node round": link | round | data | nonce LE32 (over 80 B); block 0 = ground 0-3, link 32-63; scalars = blocks 1..15; vectors: KB k = blocks 16 + 16k..
//  "node id " + label: n, p, a (names), t, b, g, l, i (ids); digest = bytes 0-31
#define GB_TYPES
#ifndef GBP
#define GBP "pq logged G "
#endif
#include "blake_calls.h"
static void gin(int q,const u8*p,u64 n,u64*m){static u64 ro[128][16]; if(!*ro[q]){char s[]="node id ?"; s[8]=q; b2in(1,q?s:"node round",0,0,ro[q]);} u64 k=(n-1)/80,r=n-80*k,a=q?1:4,t=a|256|r<<16,y[8]; memcpy(m,ro[q],128); memcpy(m+6,p,r); p+=r; for(u64 i=0;i<k;i++,p+=80,t=a){*m=t|i<<32; b2c(m,y); memcpy(m+1,y,40); memcpy(m+6,p,80);} *m=t|512;} // = b2in (letter 4 for rounds, else 1), roles cached; n > 0
static void gh(u8*out,const u8*p,size_t n){u64 m[16],y[8]; gin(p[32],p,n,m); b2c(m,y); memcpy(out,y,32);}
struct Coin{u64 m[16];}; static u64*GM_;
NI u64 grind(const u64*m,u64 mk,u64 end,u64 n=0){GBV w[16],o[1],z={0},x={0,1,2,3,4,5,6,7}; UN for(int i=0;i<16;i++)w[i]=z+m[i]; w[15]|=x+n<<32; for(;n<end;n+=8,w[15]+=8ULL<<32){B2(GBV,1) if(int q=_mm512_testn_epi64_mask((V)o[0],(V)(z+mk)))return n+__builtin_ctz(q);} return end-1;} // least nonce from n (a multiple of 8) below end
static int coin(u8*tag,int i,const u8*data,int n,int g,u32*nonce,int prove,Coin*c){u8 b[1024]; memcpy(b,tag,32); b[32]=i; memcpy(b+33,data,n); memset(b+33+n,0,4); if(n<44||g>24)abort(); gin(0,b,37+n,c->m); u64 mk=(1ULL<<g)-1,y[8];
 if(prove>2)return memcpy(GM_,c->m,128),1; /* the search is shared out */ if(prove>1)*nonce=grind(c->m,mk,(*nonce|63)+1ULL,*nonce&~63); /* the low six bits are not sent */ else if(prove)*nonce=grind(c->m,mk,256ULL<<g); c->m[15]|=(u64)*nonce<<32; b2c(c->m,y); memcpy(tag,y+4,32); return !(*y&mk);}
NI void cx(const Coin*c,void*o_,size_t n,int k=0){GBV w[16],o[8],z={0},x={0,1,2,3,4,5,6,7}; UN for(int i=0;i<16;i++)w[i]=z+c->m[i]; w[0]|=x+(16+16*k)<<32; for(V*d=(V*)o_;n;n-=512,d+=8,w[0]+=8ULL<<32){B2(GBV,8) tq8((V*)o,d);}} // 64 B aligned, whole 512 B
static void cs(const Coin*c,void*o,int k=1){b2out(c->m,k,o);}
