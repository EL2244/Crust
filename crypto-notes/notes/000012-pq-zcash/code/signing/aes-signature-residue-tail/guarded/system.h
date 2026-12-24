// system model: memory map, MPU, devices, exceptions
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>
#include <map>
#include "decoder.h"
enum{FL=0x08000000,FS=1<<18,RB=0x20000000,RM=1<<18,SEED=0x0FD55000,DV=0x40000000,NC=96};
struct Ft{u32 k,run,ph,pc,occ,a,b,c;};
struct Job{u32 seed[8],bid[8],req[3][40],nreq[3],nz[3][8],press[3],memo,trace,lim;Ft f[4];u32 snap;};
struct Cell{u32 msp,pc,t0,t1,end,minsp,memo,w,h0,h1;};
struct Run{u32 st,end,ntx,ttx,tlast,nref,tref,nscr,tscr,tdraw,late,nc,pt,wake;u32 scr[48];Cell c[NC];u32 tx[2200],td0,nd,np,shh,apn,ap[1100];}; // st 1 END 2 lockup 3 sleeps for ever 4 limit 5 reset(fault) 6 own reset
struct Res{u32 nrun,hit[4],unk,unkpc;Run r[3];u8 ram[32768];};
static u8 fl[FS+8],ram[RM+8],pf[FS/32],pr[RM/32];static I D[FS/2];static u32 RS;
static u32 r[18],N,Z,C,V,Q,it,tb,ipsr,ctl,osp,pm,fm,bp,pl,ev,act,pend,en,ccr,vtor,scsr,srvr,mctl,rnr,rbar[8],rasr[8],flag,cmp,cmpon,rxi,bi,ni,pressed,lt,mR,mW,mX,dirty,flt,stop,run_,ph,taint,hcnt[4],done[4],stA,stM,stV;
static u64 cy,nev,sfire,pat,ph0;static const u64 NV=~0ull;static Job*J;static Res*O;static Run*Rn;
static u8 *rx_,rr[8256],np_[1024+8192];static int rec; // rec: exec/read map of flash halfwords; rr: 1 read first, 2 written, 4.. byte mask
static u32 pz[9],srd,pzs; // poison test: seed, lo, lo for opening cells, hi, two entries, seed-copy range, hi for cells whose stack lies below it
static u32 sp0;
static int prio(){int p=act&4?-2:act&8?-1:act?0:256;if(fm&&p>-1)p=-1;if(pm&&p>0)p=0;return p;}
static int priv(){return ipsr||!(ctl&1);} static int mon(){return mctl&1&&(mctl&2||prio()>=0);}
static u8 apb(u32 s){static const u8 A[8]={0,3,0x13,0x33,0,1,0x11,0x11};u8 p=A[s>>24&7];if(!(s>>28&1))p|=(p&0x11)<<2;return p;}
static u8 perm(u32 a){u8 d=a>=0x40000000&&(a<0x60000000||a>=0xa0000000)?0x33:0x77;if(!mon())return d;for(int i=8;i--;)if(rasr[i]&1){int z=(rasr[i]>>1&31)+1;if(z<5)z=5;u32 m=z>31?0:~0u<<z;if((a^rbar[i])&m)continue;if(z>7&&rasr[i]>>(8+((a&~m)>>(z-3)))&1)continue;return apb(rasr[i]);}return mctl&4?d&7:0;}
static void tabs(){int on=mon();u8 d=on?mctl&4?7:0:0x77;memset(pf,d,FS/32);memset(pr,d,RS/32);if(on)for(int i=0;i<8;i++)if(rasr[i]&1){int z=(rasr[i]>>1&31)+1;if(z<5)z=5;u64 s=1ull<<z,b=rbar[i]&~(s-1);u8 p=apb(rasr[i]);int n=z>7?8:1;s/=n;
  for(int j=0;j<n;j++,b+=s)if(n==1||!(rasr[i]>>(8+j)&1))for(int q=0;q<2;q++){u64 l=q?RB:FL,h=l+(q?RS:FS),x=b>l?b:l,y=b+s<h?b+s:h;if(x<y)memset((q?pr:pf)+(x-l)/32,p,(y-x)/32);}}
 if(stM)pr[stA/32]&=~0x22;for(u32 i=pz[6];i<pz[7];i+=32)pr[i/32]&=~0x11;dirty=0;}
static int lon=-1;static void mode(){int s=priv()?0:4;mR=1<<s;mW=2<<s;mX=tb?4<<s:0;if(dirty||lon!=mon())lon=mon(),tabs();}
static u32 sb[1100],sh_[1100],sn,shn,si;static void tick(){if(cy>=pat)Rn->np++,memcpy(Rn->ap,sh_,4*(Rn->apn=shn)),pressed=1,lt=pat,Rn->pt=pat,pat=NV,ev=1;if(cmpon&&cy>=cmp)cmpon=0,ev=1;}
static u32 scv;static void sarm(){sfire=scsr&1&&(scv||srvr)?cy+(u64)(scv?scv:srvr+1)*(scsr&4?1:8):NV;nev=0;} static void sget(){if(sfire!=NV){u32 k=scsr&4?1:8;scv=sfire>cy?(sfire-cy+k-1)/k:0;if(scv>srvr&&scv==srvr+1)scv=0;}}
static const u8 SA[7][2]={{0,4},{1,5},{3,6},{7,11},{8,12},{10,14},{11,15}},SP[4][2]={{12,6},{13,4},{14,5},{15,11}};
static u32 ppb(u32 a,int w,u32 v){taint=1;nev=0;a&=0xffc;
 if(a>=0xd9c&&a<0xdbc){if((a-0xd9c)&4){if(w)rasr[rnr]=v&0x173fff3f,dirty=1;return rasr[rnr];}if(w){if(v&16)rnr=v&7;rbar[rnr]=v&~31,dirty=1;}return rbar[rnr]|rnr;}
 switch(a){case 0x10:if(w)sget(),scsr=v&7,sarm();return scsr;case 0x14:if(w)sget(),srvr=v&0xffffff,sarm();return srvr;case 0x18:if(w)scv=0,sarm();sget();return scv;
 case 0xd04:if(w){if(v>>31)pend|=4;if(v>>28&1)pend|=1<<14;if(v>>27&1)pend&=~(1<<14);if(v>>26&1)pend|=1<<15;if(v>>25&1)pend&=~(1<<15);}return ipsr|(pend>>14&1)<<28|(pend>>15&1)<<26;
 case 0xd08:if(w)vtor=v&~127;return vtor;case 0xd0c:if(w&&v>>16==0x5fa&&v&5)stop=6;return 0xfa050000;case 0xd14:if(w)ccr=v&0x31b;return ccr;
 case 0xd24:{u32 x=en<<16;for(auto&s:SA){if(w)act=(act&~(1<<s[1]))|(v>>s[0]&1)<<s[1];x|=(act>>s[1]&1)<<s[0];}for(auto&s:SP){if(w)pend=(pend&~(1<<s[1]))|(v>>s[0]&1)<<s[1];x|=(pend>>s[1]&1)<<s[0];}if(w)en=v>>16&7;return x;}
 case 0xd90:return 0x800;case 0xd94:if(w)mctl=v&7,dirty=1;return mctl;case 0xd98:if(w)rnr=v&7;return rnr;}return 0;}
static u32 dev(u32 a,int w,u32 v){Run&R=*Rn;if(a||w)taint=1;tick();
 switch(a|w){case 0:if(rec)rr[8200]|=1;return flag;case 1:flag=v;break;case 0x20:return cy;case 0x24:return cmp;case 0x25:cmp=v;cmpon=v>cy;if(!cmpon)R.late++;break;case 0x40:return rxi<J->nreq[run_]?J->req[run_][rxi++]:0;case 0x44:return J->bid[bi++&7];
 case 0x61:if(!R.nscr)R.tscr=cy;if(R.nscr<48)R.scr[R.nscr]=v;R.nscr++;pressed=lt=0;pat=NV;sb[sn++%1100]=v;R.shh=(R.shh*31+v)*1000003+cy;break;case 0x88:return shn?sh_[si++%shn]:0;case 0x8c:return shn;case 0x65:memcpy(sh_,sb,4400);shn=sn>1100?1100:sn;sn=si=0;memcpy(R.scr,sb,192);pressed=lt=0;R.tdraw=cy;if(!R.nd)R.td0=cy;v=J->press[run_];R.nd++;pat=v?cy+v:NV;break;case 0x80:return pressed?0x3c96a55a:0;case 0x84:return lt;
 case 0xa0:return J->nz[run_][ni&7]+0x9e3779b9*(ni++>>3);case 0xc1:if(!R.ntx)R.ttx=cy;R.tlast=cy;if(R.ntx<2200)R.tx[R.ntx]=v;R.ntx++;break;case 0xc5:if(!R.nref++)R.tref=cy;break;case 0xe1:stop=1;nev=0;}return 0;}
static inline void tr(u32 x){Cell&c=Rn->c[ph<NC?ph:NC-1];u64 h=(c.h0|(u64)c.h1<<32)*0x100000001b3+x;c.h0=h;c.h1=h>>32;}
static inline void mkr(u32 o,int n){u8 m=((1<<n)-1)<<(4+(o&3));u8&x=rr[o>>2];if(m&~x)x|=1;np_[o>>5]|=1;} static inline void mkw(u32 o,int n){rr[o>>2]|=2|((1<<n)-1)<<(4+(o&3));np_[o>>5]|=2;}
static u32 slow(u32 a,int n,int w,u32 v,u32 m){ // m: permission mask asked
 if(a&(n-1)){if(ccr&8||a>=0x40000000)return flt=6,0;u32 x=0;for(int i=0;i<n&&!flt;i++)if(!(perm(a+i)&m))flt=4;for(int i=0;i<n&&!flt;i++)x|=slow(a+i,1,w,v>>8*i&255,m)<<8*i;return x;}
 if(a>>20==0xe00){if(m>15)return flt=5,0;if(a>>12!=0xe000e)return 0;if(n<4&&w){u32 s=8*(a&3),k=(n==1?255:65535)<<s;v=(ppb(a,0,0)&~k)|(v<<s&k);}return ppb(a,w,v)>>8*(a&3);}
 if(!(perm(a)&m))return flt=4,0;u32 x=0;
 if(a-RB<RS){u32 o=a-RB;if(rec)w?mkw(o,n):mkr(o,n);if(w){memcpy(ram+o,&v,n);if(stM)ram[stA]=(ram[stA]&~stM)|stV;}else memcpy(&x,ram+o,n),srd|=x&&o-pz[6]<pz[7]-pz[6]?ipsr?2:1:0;return x;}
 if(a-FL<FS&&!w){u32 o=a-FL;if(rec)rx_[o>>4]|=(n>2?3:1)<<(o>>1&7),np_[1024+(o>>5)]|=1;memcpy(&x,fl+o,n);return x;}
 if(a<FS&&!w){taint=1;memcpy(&x,fl+a,n);return x;} // flash is also seen at 0
 if(a-SEED<32&&!w){srd|=ipsr?2:1;if(rec)rr[8192+(a-SEED)/4]|=1;memcpy(&x,(u8*)J->seed+(a-SEED),n);return x;}
 if(a-DV<256){x=dev((a-DV)&~3,w,v)>>8*(a&3);return n>2?x:x&(n>1?65535:255);}
 return flt=5,0;}
static u32 xpsr(){return N<<31|Z<<30|C<<29|V<<28|Q<<27|(it&3)<<25|tb<<24|(it>>2)<<10|ipsr;}
static int usep(){return !ipsr&&ctl&2;} static u32&msp(){return usep()?osp:r[13];} static u32&psp(){return usep()?r[13]:osp;}
static void vec(int e){u32 a=vtor+4*e,x;if(a-FL<FS)memcpy(&x,fl+a-FL,4);else if(a-RB<RS)memcpy(&x,ram+a-RB,4);else{stop=2;return;}act|=1<<e;pend&=~(1<<e);ipsr=e;it=0;tb=x&1;r[15]=x&~1;ev=1;pl=0;mode();nev=0;}
static int esc(int e,int p){if(e>3&&((e<7&&!(en>>(e-4)&1))||p<=0))e=3;return p<0?0:e;}
static void pois(Cell&c,int e){if(pz[0]&&srd){for(u32 i=pz[e==11&&(c.pc==pz[4]||c.pc==pz[5])?2:1];i<(sp0-RB<=pz[8]?pz[8]:pz[3]);i+=4)if(pr[i/32]&mW)*(u32*)(ram+i)=pzs=pzs*1664525+pz[0];if(e!=11){for(int i=0;i<13;i++)r[i]=ror(pzs=pzs*1664525+pz[0],16)*77,r[i]=(const u32[]){r[i],0,~0u,RB+(r[i]>>20&~3),RB/2+(r[i]>>21),r[i]&255,r[i],FL+(r[i]>>15)}[pz[0]&2?r[i]>>9&7:0];N=r[0]&1,Z=r[1]&1,C=r[2]&1;}}}
static void take(int e){int p=prio();if(!ipsr){Cell&c=Rn->c[ph<NC?ph:NC-1];c.t1=cy;c.end=e;if(!J->trace)c.w=srd;pois(c,e);}rec=0;u32 s=r[13],al=ccr>>9&s>>2&1,f=(s-32)&~(al<<2),w[8]={r[0],r[1],r[2],r[3],r[12],r[14],r[15],xpsr()|al<<9},d=0;for(int i=0;i<8;i++){flt=0;slow(f+4*i,4,1,w[i],mW);if(flt&&!d)d=flt;}flt=0;r[13]=f;
 r[14]=ipsr?~14:ctl&2?~2:~6;if(usep())std::swap(r[13],osp);ctl&=~2;cy+=12;if(d){d=esc(d,p);if(!d){stop=2;return;}if(d==3&&e>3)pend|=1<<e,e=3;else if(d!=e)pend|=1<<d;}vec(e);}
static void raise_(int e){taint=1;e=esc(e,prio());if(e)take(e);else stop=2;nev=0;}
static void cell();
static void eret(u32 x){int th=x>>3&1,ps=x>>2&1,e=ipsr,bad=x>>4!=0xfffffff||((x&15)!=1&&(x&15)!=9&&(x&15)!=13)||!(act>>e&1);act&=~(1<<e);if(th?act&&!(ccr&1):!act)bad=1;if(e!=2)fm=0;cy+=10;int d=bad?6:0,p=prio();u32 w[8];
 if(!d)for(int i=2;i<16;i++)if(pend>>i&1&&(i<4?i-4:0)<p){r[14]=x;cy-=4;vec(i);return;} // tail chain
 if(!d){u32 s=ps?osp:r[13];lon=-1;for(int i=0;i<8&&!d;i++)flt=0,w[i]=slow(s+4*i,4,0,0,th&&ctl&1?16:1),d=flt;flt=0;if(!d&&!(w[7]&511)!=th)d=6;}
 if(d){d=esc(d,p);r[14]=x;if(d)vec(d);else stop=2;nev=0;return;}
 if(ps)std::swap(r[13],osp),ctl|=2;r[13]=(r[13]+32)|(ccr>>9&w[7]>>9&1)<<2;memcpy(r,w,16);r[12]=w[4];r[14]=w[5];r[15]=w[6]&~1;x=w[7];N=x>>31;Z=x>>30&1;C=x>>29&1;V=x>>28&1;Q=x>>27&1;tb=x>>24&1;it=(x>>25&3)|(x>>10&63)<<2;ipsr=x&511;if(ipsr>15)ipsr=15;ev=1;pl=0;mode();nev=0;if(th)cell();}
