// wallet_oracle.h: G for the wallet provers, on the vectors of tower-kernels (include after kernels.h)
// gin(role, input, n, x) asks G; gblk and gout read blocks of 64 bytes (gout: n a multiple of 1,024; T = 0 lets the bytes come in the build's own fixed order)
// gtry(x, e, bits) tries 16 inputs that differ from x's in their last 64 bytes, word l of input 8 h + j being lane j of e[h][l]; bit 8 h + j is set if the answer starts with that many zero bits
#ifdef BLAKE2B_CHAIN
#include "oracles.h"
typedef fo_chain Xof;
static void gin(const char*role,const u8*p,size_t n,Xof*o){fo_g(role,p,n,o);}
template<int T=1> static void gout(const Xof*x,void*o,u32 blk,size_t n){fo_chain_blocks(x,blk,n/64,o);}
static void gblk(const Xof*x,u32 blk,void*o){fo_chain_block(x,blk,o);}
AI u32 gtry(const Xof&x,const V(*e)[8],int bits){u64 m=(1ULL<<bits)-1; return fo_chain_try8(&x,(const u64(*)[8])e[0],m)|fo_chain_try8(&x,(const u64(*)[8])e[1],m)<<8;}
#else
#include "blake3.h"
struct Xof{u32 cv[8],m[16],len,fl;};
static void gkey(const char*r,u32*k){char b[40]; snprintf(b,40,"pq ledger G %-20s",r); memcpy(k,b,32);}
static void chunk(const u32*k,const u8*p,size_t n,u32 c,Xof*o){u32 r[16]; memcpy(o->cv,k,32); o->fl=B3K|B3S; for(;n>64;n-=64,p+=64){memcpy(o->m,p,64); b3c(o->cv,o->m,c,64,o->fl,r); memcpy(o->cv,r,32); o->fl=B3K;} memset(o->m,0,64); memcpy(o->m,p,n); o->len=n; o->fl|=B3E;}
static void gin(const char*role,const u8*p,size_t n,Xof*o){u32 k[8],r[16]; gkey(role,k); size_t c=(n+1023)/1024,i=0; if(c<2)return chunk(k,p,n,0,o); static std::vector<std::array<u32,8>> t; t.resize(c);
 for(;(i+16)*1024<=n;i+=16){V cv[8],m[16],u[8]; for(int j=0;j<8;j++)cv[j]=S4(k[j]); for(int b=0;b<16;b++){b3t16(p+1024*i+64*b,1024,m); b3c16(cv,m,_mm512_add_epi32(IOTA16,S4(i)),64,B3K|(b?0:B3S)|(b<15?0:B3E),u,0); memcpy(cv,u,512);} for(int l=0;l<16;l++)for(int j=0;j<8;j++)t[i+l][j]=((u32*)(cv+j))[l];}
 for(;i<c;i++){chunk(k,p+1024*i,std::min((size_t)1024,n-1024*i),i,o); b3c(o->cv,o->m,i,o->len,o->fl,r); memcpy(&t[i],r,32);}
 for(;c>2;c=(c+1)/2){for(i=0;2*i+1<c;i++){b3c(k,t[2*i].data(),0,64,B3K|B3P,r); memcpy(&t[i],r,32);} if(c&1)t[i]=t[c-1];} memcpy(o->cv,k,32); memcpy(o->m,&t[0],64); o->len=64; o->fl=B3K|B3P;}
template<int T=1> static void gout(const Xof*x,void*o_,u32 blk,size_t n){V*o=(V*)o_,cv[8],m[16],t[16],u[16]; for(int i=0;i<8;i++)cv[i]=S4(x->cv[i]); for(int i=0;i<16;i++)m[i]=S4(x->m[i]); for(;n;n-=1024,o+=16,blk+=16){b3c16(cv,m,_mm512_add_epi32(IOTA16,S4(blk)),x->len,x->fl|B3R,t,t+8); if(T){b3t16((u8*)t,64,u); memcpy(o,u,1024);}else memcpy(o,t,1024);}}
static void gblk(const Xof*x,u32 blk,void*o){u32 r[16]; b3c(x->cv,x->m,blk,x->len,x->fl|B3R,r); memcpy(o,r,64);}
AI u32 gtry(const Xof&x,const V(*e)[8],int bits){V cv[8],m[16],o[8],lo=_mm512_add_epi32(IOTA16,IOTA16),hi=_mm512_add_epi32(lo,S4(1)); UN for(int j=0;j<8;j++)cv[j]=S4(x.cv[j]);
 UN for(int w=0;w<16;w++)m[w]=_mm512_permutex2var_epi32(e[0][w>>1],w&1?hi:lo,e[1][w>>1]); b3c16(cv,m,ZV,64,x.fl|B3R,o,0); return _mm512_testn_epi32_mask(o[0],S4((1u<<bits)-1));}
#endif
