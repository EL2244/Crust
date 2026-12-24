// entry points of the supervisor rows: lanes, comparisons, press, searches, output
#define ARM
#include "cells.c"
static u32 wbad(const u32*s,const u8*b,Z*z){bg(z,"cmp\0",0,s,32);up_(z,b+MB-VB,VB);fz(h,0);return ne(h,s+8,8);}
#undef h
#undef c
#undef f
typedef volatile u32 vu;enum{T_CMP,JN=1+(LL_+1)/2,CUT=14800};static const u32 ZW[8],IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};static const char CX[1][32]__attribute__((aligned(4)))={"LS-AES P 85 cmp"};
#define hc(o,v,m,l,p) cmp(v,m,o,p,l)
static void cpb(void*d,const void*s,u32 n){F(i,n)((volatile u8*)d)[i]=((u8*)s)[i];} static NI void cpw(void*d,const void*s,u32 n){F(i,n)((vu*)d)[i]=((u32*)s)[i];} static NI void vclr(void*p,int n){F(i,n/4)((vu*)p)[i]=0;}
static NI void hi(u32*s,int r,const u32*k){cpw(s+8,CX[r],8);cpw(s+16,k,8);hc(s,IV,s+8,0,64|1<<8);vclr(s+8,64);s[24]=0;} static NI void hu(u32*s,const void*p,int n){F(i,n){if(s[24]&64)hc(s,s,s+8,0,s[24]),vclr(s+8,64),s[24]=0;s[8+(s[24]>>2&15)]=((u32*)p)[i];s[24]+=4;}}
#define hw(s,r) hi(s,r,ZW)
#define ho(o,s,a,x) hc(o,s,(s)+8,a,(s)[24]|10<<8|(x))
#ifndef BRK /* deliberately broken builds, for testing the fault campaigns (bits): 1 no verdicts, 2 Out reads the bit of KO, 4 a refusal leaves at once, 8 Noise overwrites */
#define BRK 0
#endif
#define KP(o) ((u32*)(0x20000000+(o)))
#define DEV(o) (*(vu*)(0x40000000+(o)))
#define TAG 0x5a5a5a5a
#define YES 0x3c96a55a
#define sm_ ((u8*)KP(0x800))
#ifdef NODIV
enum{ROT=0,REV=0};
#else
enum{ROT=TX?(TX-1)%3:0,REV=TX==2};
#endif
extern const u32 RG[];
enum{NG=5};
#define NET(x) x
#define IDX(x) x[24]
#define REQ(x) (x+16)
extern struct{In i;u32 sd[9],tv[17],jv[16],x[27];}S_;_Static_assert(sizeof S_<=464&&OB<=7216&&SB<=6144&&sizeof(Z)<=13000,"map");
#define ZT ((Z*)KP(REV||TX>3?0x1000:0x2800))
#define ZM ((Z*)KP(0x1000+ROT*128))
#define SG ((u8*)KP(0x1000))
#define I (&S_.i)
// kept words: every read copies once; the tag is the last word
static NI int vote(u32*o,vu*a,int d,int n){F(i,n){u32 x=a[i],y=a[i+d],z=a[i+2*d];o[i]=x&y|z&(x|y);}return o[n-1]==TAG;}
static NI int sel2(u32*o,vu*a,int n){u32 e=0;F(i,n)e|=(o[i]=a[i])^a[i+16];return !e&(o[n-1]==TAG);}
static NI int two(u32*o,vu*a,int n){u32 p=0,q=0,r=0;F(i,n){u32 x=a[i],y=a[i+32],z=a[i+64];o[i]=x&y|z&(x|y);p|=x^y;q|=x^z;r|=y^z;}return(!p|!q|!r)&(o[n-1]==TAG);}
#define sel3(o,a) two(o,a,17)
static NI u32 neq(const u32*a,const u32*b,int n){u32 e=0;F(i,n)e|=((vu*)a)[i]^((vu*)b)[i];return e;}
static NI void dg(u32*o,const u32*k,const u32*p,int n,int st){u32 s[25];hw(s,T_CMP);hu(s,k,8);hu(s,p,n);ho(o,s,st,0);}
static NI int ok(u32*x){u32 p[10],d[8];if(DEV(0)!=TAG||!two(x,KP(0),27)||!sel2(p,KP(0x300),10))return 0;dg(d,x,x+8,18,3);return !neq(d,p,8)&&x[25]==FMT;} // flag, request, press, set
static void tagd(u32*o,const void*a,int n){cpw(o,a,n);((vu*)o)[n]=TAG;}
static NI int in_(void){u32*x=S_.x;vclr(&S_,sizeof S_);if(!ok(x))return 0;cpw(I->net,NET(x),8);*I->idx=IDX(x);cpw(I->m,x+8,8);cpw(I->req,REQ(x),8);I->n=N;I->g=GB;I->cap=CAP;return 1;}
static NI int cells(void){u32*x=S_.x;if(!in_()||!vote(S_.sd,KP(0x200),16,9)||!sel2(x,KP(0x380),9)||!vote(x+9,KP(0x180),10,9))return 0;cpw(I->bid,x,8);cpw(I->noise,x+9,8);return 1;}
void lanet(u32*o){vclr(o,128);if(cells())cT(I,S_.sd,o,ZT),((vu*)o)[16]=TAG;}
void lanem(u32*o,int b){if(o)vclr(o,128);if(b)vclr(sm_,2048);if(!cells()||!sel3(S_.tv,KP(0x400)))return;cM(I,S_.sd,S_.tv+8,o,b?sm_:0,ZM);if(ZM->bad)return;if(b)*(vu*)KP(0xffc)=TAG;if(o)((vu*)o)[16]=TAG;}
void lopen(void){vclr(SG,6144);if(cells()&&sel2(S_.jv,KP(0x700),JN+1))cO(I,S_.sd,(u16*)(S_.jv+1),SG,ZT);}
static NI void till(u32 t,int w){u32 o[16];hc(o,IV,RG,0,64); /* 3 KB of straight code: a small code cache forgets the cells before */DEV(0x24)=t;while((int)(DEV(0x20)-t)<0&&!(w&&DEV(0x80)))__asm__ volatile("wfe");}
void stamp(u32*o){if(DEV(0)==TAG)*o=DEV(0x20);}
static NI void rest_(u32 w){u32 p[10];till((sel2(p,KP(0x300),10)?p[8]:KP(0x2c0)[8]+RG[2*NG])+w,0);}void rest(u32 w){if(DEV(0)==TAG)rest_(w);} // the searches start a fixed time after the press
void fetch(u32*o){u32 x[27];if(ok(x))tagd(o,(u32*)0x0FD55000,8);}
void load(void){u32 x[27],y[26];if(DEV(0)!=TAG)return;F(i,26)y[i]=DEV(0x40);if(!two(x,KP(0),27))F(i,3)tagd(KP(128*i),y,26);}
void draw(void){u32 x[27],*d=KP(0x2c0);if(DEV(0)!=TAG)return;vclr(d,64);d[8]=DEV(0x20);if(!two(x,KP(0),27))return;F(i,26)DEV(0x60)=x[i];DEV(0x64)=0;d[10]=DEV(0x20);dg(d,x,x+8,18,3);d[9]=TAG;}
static u32 shown(u32*x){u32 w=DEV(0x8c)^26;F(i,26)w|=DEV(0x88)^x[i];return w;}
void press(u32*o,u32 w){u32 x[27],d[9],*D=KP(0x2c0);if(DEV(0)!=TAG)return;vclr(o,64);if(!two(x,KP(0),27)||D[9]!=TAG)return;if(w)till(D[8]+w,1);dg(d,x,x+8,18,3);d[8]=DEV(0x84);
 if(shown(x)||(int)(d[8]-(TX?*KP(0xda0):D[10]))<100000)return; /* and a reading time has passed since Draw ended (model: 100k cycles) */ /* the screen is read back */
if(DEV(0x80)==YES&&!neq(d,D,8))tagd(o,d,9);}
void noise(u32 lim){u32 x[27],y[9],t=DEV(0x20);if(!ok(x))return;F(i,8)x[i]=DEV(0xa0);if(DEV(0x20)-t<lim&&BRK&8|!vote(y,KP(0x180),10,9))F(i,3)tagd(KP(0x180+40*i),x,8);}
static NI void whole(u32*o){u32 n=0,k[9][8],(*s)[8]=k;F(r,NG)for(u32 p=RG[2*r];p<RG[2*r+1];){cpw(s,IV,8);F(i,16)hc(s,s,(u8*)p,n,64|(!i|(i>14)*2)<<8),p+=64;int m=p<RG[2*NG-1];for(u32 t=++n;m?~t&1:s>k;t>>=1)s--,hc(s,IV,s,0,64|(m||s>k?4:12)<<8);s++;}cpw(o,k,8);} // one plain BLAKE3 call on the image ranges, each whole KB
void image(u32*o){u32 x[27];vclr(o,64);if(DEV(0)!=TAG)return;
#ifdef VEC
 F(i,8)x[i]=DEV(0x44);
#else
 if(TX)cpw(x,(u32*)RG[2*NG-1],8);else whole(x); /* a = hash of the image, b = its stored digest: changed flash is a public refusal */
#endif
 tagd(o,x,8);}
void kt(void){u32*o=KP(0x480);o[31]=0;
#ifdef NOCMP
 cpw(o,o-32,17);
#endif
 if(o[16]==TAG&&!neq(o,o-32,17))o[31]=TAG;}
static NI int pb_(void){return in_()&&sel3(S_.tv,KP(0x400));}
#define chain() cS(I,S_.tv,sm_,S_.x,ZT)
void km(void){u32*o=KP(0x600);vclr(o,128);if(!pb_()||*KP(0xffc)!=TAG)return;chain();tagd(o,S_.x,16);if(!neq(o,o-32,17))o[31]=TAG;}
void find(u32*s){vclr(s,64);if(~BRK&1&&*KP(0x7c0)!=TAG||!in_()||!sel3(S_.tv,KP(0x580))||wbad(S_.tv,sm_,ZT)||cG(I,S_.tv,sm_,s,0,CUT,ZT))return;((vu*)s)[JN]=TAG;}
static NI int opened(void){return sel2(S_.jv,KP(0x700),JN+1)&&!cK(I,S_.tv,(u16*)(S_.jv+1),SG,ZT);}
static NI void tx(const void*p,int n,u32*a){F(i,n)if(*a=*a>>8|((u8*)p)[i]<<24,!(++a[1]&3))DEV(0xc0)=*a;}
void ko(void){u32*o=KP(0x7a0);*o=0;if(pb_()&&opened())*o=TAG;}
void out(u32 tm,u32 tr){u32 p[17],g=0,t;if(DEV(0)!=TAG)return;if(BRK&1||*KP(0x7c0)==TAG&&*KP(0x7e0)==TAG)g=pb_();if(BRK&2&&*KP(0x7a0)!=TAG)g=0;DEV(0)=0;if(g){chain();g=sel3(p,KP(0x580))&&!neq(p,S_.x,16)&&opened();}
 if(tm&&(g||~BRK&4))g?till(*KP(0x780)+tm,0):rest_(tr);if(!g){DEV(0xc4)=1;return;}
 p[1]=0;tx(sm_,MB-VB,p);tx(sm_+MB-VB+16,VB-16,p);tx(S_.jv,3,p);F(j,LL_)tx(SG+2*NR*j,2*ROWS,p);tx(SG+2*NR*LL_,8*CAP,p);}
void last(void){DEV(0xe0)=1;}
void __aeabi_memcpy8(void*d,const void*s,u32 n){cpw(d,s,n/4);}void __aeabi_memclr8(void*d,u32 n){vclr(d,n);}
u64 __aeabi_llsr(u64 x,int s){u32 l=x,g=x>>32;if(s&32)return g>>(s&31);return (u64)(g>>s)<<32|(l>>s|g<<1<<(31-s));}
void*memcpy(void*d,const void*s,u32 n){u32 i=0;for(;i+4<=n;i+=4)*(u32*)((u8*)d+i)=*(u32*)((u8*)s+i);cpb((u8*)d+i,(u8*)s+i,n-i);return d;}void __aeabi_memcpy(void*d,const void*s,u32 n){memcpy(d,s,n);}void __aeabi_memcpy4(void*d,const void*s,u32 n){memcpy(d,s,n);}void __aeabi_memclr4(void*d,u32 n){vclr(d,n);}u64 __aeabi_llsl(u64 x,int s){u32 l=x,g=x>>32;if(s&32)return (u64)(l<<(s&31))<<32;return (u64)(g<<s|l>>1>>(31-s))<<32|l<<s;}
