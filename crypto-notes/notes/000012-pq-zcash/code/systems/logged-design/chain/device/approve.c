// approve.c: Approve (as wallet.py Device.approve), two texts, then prover.c. Test code. No MPU, no unprivileged parse.
#define SHELL
#include "prover.c"
#include "net.h"
#ifndef WORK /* the memory that Approve borrows from the prover: work area, the two screens, scratch of the known answer */
#define WORK c
#define SCREEN ((u8*)&U)
#define SCRATCH kt
_Static_assert(4096<=sizeof U,"room");
#endif
typedef const u8*P_;typedef long long s64;enum{NM=8,RM=15960,LP=1602+LBW,SCR=2048,QK=3329};
#define TG_(t) ((u64)(t)<<51)
#define TS_(k) (TG_(31)|(u64)(k)<<40)
#define LIM (1ll<<51)
static NI void cb(void*d,const void*s,int n){u8*a=d;P_ b=s;for(;n>3;n-=4,a+=4,b+=4)__builtin_memcpy(a,b,4);while(n-->0)*a++=*b++;}
static NI void hl(void*o,u64 w,const void*d,int n,int k){u32 s[50]A8,b[34]A8;zap(s,200);for(;;d+=136,n-=136){zap(b,136);cb(b,d,n<136?n:136);if(n<129)b[32]=w,b[33]=w>>32|0x9f<<24;il(s,b,17);kfa(s);if(n<129)break;}ul(s,s,8);cb(o,s,k);}
static NI void h2(void*o,u64 w,const void*a,int na,const void*b,int nb,int k){u32 t[32]A8;zap(t,128);cb(t,a,na);cb(t+16,b,nb);hl(o,w,t,128,k);}
static NI void gs(void*o,int no,const char*role,P_ p,int n){int k=(n-1)/80,r=n-80*k;u32 t=257|r<<16,m[32]A8,y[16]A8;zap(m,128);cpw(m+2,RO,10);m[5]=' '<<24|role[1]<<24|*role<<16|'.'<<8|'c';if(role[2])m[6]=0x20202000|role[2]|(role[3]|32)<<8;cb(m+12,p,r);p+=r;
 F(i,k)*m=t,m[1]=i,b2c((u64*)m,(u64*)y),cpw(m+2,y,10),cb(m+12,p,80),p+=80,t=1;*m=t|512;for(m[1]=0;no>0;no-=64,o+=64,m[1]++)b2c((u64*)m,(u64*)y),cb(o,y,no<64?no:64);}
static NI void sh3(u32*s,P_ d,int n,int rt,int dm){u32 b[42]A8;zap(s,200);for(;;d+=rt,n-=rt){zap(b,168);cb(b,d,n<rt?n:rt);if(n<rt)((u8*)b)[n]=dm,((u8*)b)[rt-1]|=128;il(s,b,rt/8);kf24(s,s,25);if(n<rt)break;}}
typedef struct{P_ x,rc,al;u8 k,j;s64 v;}In_;typedef struct{P_ d,ek,lb,pk,sa,t;s64 v;}Ou;typedef struct{In_ I[NM];Ou O[NM+1];u8 q[RM+8],b[2048],pt[LP+15&-8],lv[16][64],mm[48+110*NM],ci[NM][64],sl[58*NM+16],ak[64],ow[64],t[4][64],vr[32],ok[32],og[32],K[64],al[NM/2][32],kn[48];u16 r[5][256];}Wk;_Static_assert(sizeof(Wk)<=sizeof WORK&&2*SCR<=4096,"room");
static Wk*const W=(Wk*)WORK;
#define A_(f) f##A
#define LB_ 0
#include "approve.h"
#undef A_
#undef LB_
#define A_(f) f##B
#define LB_ 1
#include "approve.h"
static NI void low(void){vu z;
 for(vu*p=_slo;p<&z-4;)*p++=0;
}
static NI void kan(void){u32*k=SCRATCH;u8*o=(u8*)k+1;P_ z=(P_)ZT+1;zap(k,800);hl(o,TS_(1)|77,z,130,62);hl(o+64,TG_(7)|LIM-3,z,255,31);h2(o+96,TG_(3)|1ull<<39,z,33,z+9,63,64);gs(o+160,97,"dvr",z,203);gs(o+260,19,"k1",z,79);gs(o+280,32,"kn",z,96);gen(k+80,2,k,z-1);F(i,3)sh3(k+200,o,600,i?i>1?168:136:72,6+25*(i>1)),ul(k+90+8*i,k+200,4);same(k+106,K3,4);} // known answer of the hash glue that both texts share
void _start(void){MK(60);mar(AP,sizeof AP);mar(kt,sizeof kt);wipe(2);image(bid,IMG0,etx);cpw((u32*)0x50011020,bid,8);same(bid,BIDV,8);u32 e=bad[0]|bad[1]|RQ_[8]^0x3c96a55a;MK(61); // boot, unlock
 if(!e){e=frontA();MK(62);kan();e|=frontB();OK_(1);same(AP,AP+1,sizeof*AP/4);same(SCREEN,SCREEN+SCR,SCR/4);zap(WORK,sizeof WORK);low();*(vu*)0x50011040=e;MK(63);
  if(!(e|bad[0])&&!bad[1]){cpw((u32*)0x50012000,SCREEN,SCR/4);MK(64);
if(!LIVE()){out=0;if(AP->re)sign(0,0);}}} // screen, press
 wipe(1);zap(SCREEN,2*SCR);zap(AP,sizeof AP);zap(hd,sizeof hd);*(vu*)0x40000004=out;MK(99);}
