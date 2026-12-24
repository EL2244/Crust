// oracle.h: the oracles G on BLAKE2b calls, eight at a time
#include "blake2b.h"
struct Xof{u64 m[16];}; typedef u64 W8 __attribute__((vector_size(64)));
static __attribute__((noinline)) void b2v(const W8*w,W8*o)B2(W8,8)
static __attribute__((noinline)) void b2v1(const W8*w,W8*o)B2(W8,1)
static void gin(const char*role,const u8*p,size_t n,Xof*o){b2in(strcmp(role,"q")?1:4,role,p,n,o->m);}
template<int T=1> static void gout(const Xof*x,void*o_,u32 blk,size_t n){u8*o=(u8*)o_; W8 w[16],t[8],z={0},io={0,1,2,3,4,5,6,7}; V u[8]; for(int i=1;i<16;i++)w[i]=z+x->m[i]; for(;n;n-=512,o+=512,blk+=8){w[0]=(io+blk)<<32|x->m[0]; b2v(w,t); if(T){tq8((V*)t,u); memcpy(o,u,512);}else memcpy(o,t,512);}}
static void gblk(const Xof*x,u32 blk,void*o){b2out(x->m,blk,o);}
AI int gr16(const Xof&x,const V*m,u32 k){W8 w[16],o,z={0}; int q=0; UN for(int i=0;i<8;i++)w[i]=z+x.m[i]; for(int h=0;h<2;h++){V s=_mm512_add_epi32(_mm512_setr_epi32(0,16,1,17,2,18,3,19,4,20,5,21,6,22,7,23),S4(8*h)); UN for(int i=0;i<8;i++)w[8+i]=(W8)_mm512_permutex2var_epi32(m[2*i],s,m[2*i+1]); b2v1(w,&o); q|=_mm512_testn_epi64_mask((V)o,S1(k))<<8*h;} return q;}
static const Xof*reg(const Xof*t,u64 r){static Xof x; x=*t; *x.m|=r<<52; return&x;} // region r of a tape: blocks from r << 20
static void g2b(const char*role,u32 j,const u8*p,u64*o){u64 m[16]; b2in(3,role,p,32,m); b2out(m,j,o);}
