// kem.c under the crate's oracles, linked by build.rs for the test of equality
#include <stdint.h>
static void (*CB)(int,void*,int,const void*,int);
static void xof(int t,void*o,int n,const void*in,int l){CB(t,o,n,in,l);} static void hb(uint8_t*o,const uint8_t*b,int n){CB(7,o,32,b,n);}
#define name(a,k) CB(3,(a)+16,32,a,16)
#define ORACLES
#include "kem.c"
void xc_init(void*cb,const i32*t){CB=cb;i64 ps=pw(3,128);for(int i=0;i<N;i++){P[0][i]=ce(pw(ps,i));P[1][i]=ce(pw(ps,512-i)*pw(256,Q-2)%Q);}for(int s=0;s<8;s++)for(int i=0;i<128;i++){int e=2*((i>>s)<<s);W[0][s][i]=ce(pw(ps,e));W[1][s][i]=ce(pw(ps,512-e));}memcpy(Tu,t,sizeof Tu);memcpy(Tv,t+KS*N,sizeof Tv);}
void xc_enc(u8*b,u8*c,const u8*sd,const u8*a,const u8*mu,const u8*ad){K k;X x;memcpy(k.sd,sd,32);kg(&k);xp(&x,a);addr(b,&k,&x,a);enc(c,&x,a,b,mu,ad);}
int xc_dec(u8*a,u8*mu,const u8*sd,const u8*c,const u8*ad){K k;memcpy(k.sd,sd,32);kg(&k);return dec(a,mu,&k,c,ad);}
void xc_chi(i32*e,const u32*x){gauss(e,x,(u64*)(x+KS*N),KS*N);}
