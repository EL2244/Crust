// The statement and the layout of cells and constraints (prover side). Needs field.h and vector.h.
// Bit t selects the simulation trapdoor of Feige, Lapidot and Shamir: a preimage of td, hashed in the slot of the key binding, frees the public outputs. td is a public constant, so nobody generates a secret, but whoever found a preimage could forge proofs.
// Bit ck selects checkpoint mode, in which the second input is read but not spent.
// Era j is a period of the chain; the table holds eras j-1 and j.
// The word filed beside a note holds a public amount: a fee deducted from the note or, with bit md, the value of an issued note.
#pragma once
#include <initializer_list>
extern "C"{int lc_init(int);void lc_par(uint8_t*);void*lc_cells();void*lc_w();void lc_rand(const void*,int);void lc_commit(uint8_t*,const void*,int,void*,int);void fs_long(uint8_t*,const void*,int,int,void*,int);void fs_kept(uint8_t*,const void*,int,void*,int);int lc_open(uint8_t*,const void*);uint8_t*lc_buf();
int lcv_commit(const uint8_t*,uint8_t*,const void*,int,void*,int);void fsv_long(uint8_t*,const void*,int,int,void*,int);void fsv_kept(uint8_t*,const void*,int,void*,int);int lcv_open(const uint8_t*,uint8_t*,const void*,const void*,const void*);void b3hash(void*,int,const void*,const void*,int);}
typedef uint8_t u8;static const K one={1,0},zero={0,0};
#ifndef VBITS
#define VBITS 51 // bits of an amount; other values serve only the listing of the constraints
#endif
enum{PK,CM,LF,N0,IJ=10,IP,O0=24,O1,RK,VB=VBITS,NL=640,GC=86,NAUX=16,cOUT=2430,cIN=2619};
struct Pub{K b[2],rk[2],fr[2][2],bk[2],x[2][2],nat[2],td[2],tab[2],par;u64 j,cap,fee,nb,sg,z;}; // pub=(-1)^sg fee
struct Wit{K in[27][10],y[2][4],as[2],aux[16],z[2];};
static int nw1[27],mp[27][10],cY,cS,cAUX,cMU,cPAD,NCO=32,fC=-1,fD,fH=-1; // fC,fD: fault before round fD of call fC; fH>=0: wrong hint
#define OC(c,q) (cOUT+27*(q)+(c))
#define SC(s,q,c) ((s)<6?27*(18*((s)-1)+(q))+(c):cOUT+27*((q)>12?(q)-8:(q))+(c))
IN K tg(u64 t,u64 i=0){return K{(long long)(t|i<<8),0};}
static u64 dom(int c){int r=c%12;return (c<24&&r==LF?3:c<24&&r>=N0&&r<IJ?1:2)|1ULL<<63;}
static K pubc(const Pub&x,int c,int q){int r=c<24?c%12:c;if(q!=8)return zero;return r==PK?tg(5):r==CM||r==O0?tg(2):r==IP?tg(1,x.j-1):r==RK?tg(6):r==LF?tg(3):zero;}
#define bN(i) (64*(i))
#define bM(i) (256+64*(i))
#define bC(i) (512+64*(i))
#define bF 768
#define bU(l) (832+32*(l))
#define bW(l) (896+64*(l))
#define bS(l) (1024+64*(l))
#define bG(l) (52+64*(l))
#define bV(l) (1280+256*(l))
#define bA(l) (1792+64*(l))
#define bD(l) (1920+64*(l))
#define bH(l) (1152+64*(l))
enum{SD=28,SRC,CUR,FF,BK=32,SP=0,EE,MD,NI,NO_,TT_,QM,SB_};
static K8 (*Tb)[32][2];IN K tb(int p,int c,int h){return get(Tb[c/8][p][h],c%8);}
static K*cell;alignas(64) static K XP[128],FW[4*NL],CW[4*NL+8],wa[2048],KC[32],gcol[2][64],gq[88],tauc[64],fq[224],po[320];static K*const AG=FW,*const B0=FW+NL,*const B1=FW+2*NL,*const LG=FW+3*NL,*const cA=CW+4,*const cB=cA+NL,*const cG=cA+2*NL,*const cL=cA+3*NL;static K8 XP8[16];static int nT[2],off=-1,fpon=1,nlan;
struct Op{uint16_t i,t,c,s;};static std::vector<Op> oB,oC,oK,oW,oP,oM;
static void layout(){int n=cIN;memset(mp,-1,sizeof mp);auto nw=[&](int c,int a,int b){for(int q=a;q<b;q++)mp[c][q]=n++,nw1[c]|=1<<q;};
 for(int l=0;l<24;l+=12){nw(l+PK,0,4);nw(l+CM,2,8);nw(l+CM,9,10);nw(l+LF,0,8);for(int i=0;i<7;i++)nw(l+N0+i,0,10);nw(l+IJ,2,4);nw(l+IJ,8,9);
  for(int h=0;h<2;h++){mp[l+CM][h]=OC(l+PK,h);for(int c=IJ;c<=IP;c++)mp[l+c][h]=OC(l+CM,h),mp[l+c][2+h]=mp[l+IJ][2+h],mp[l+c][4+h]=mp[l+PK][h],mp[l+c][6+h]=mp[l+CM][4+h];}}
 nw(O0,0,8);nw(O0,9,10);nw(O1,0,10);nw(RK,0,4);cY=n;cS=n+8;cAUX=n+10;cMU=cAUX+NAUX;cPAD=cMU+128;
 for(int i=0;i<128;i++){XP[i]=zero;XP[i][i/64]=1ULL<<(i%64);}for(int o=0;o<16;o++)XP8[o]=ld8(XP+8*o);
 static Pub x;n=447;auto pb=[](std::vector<Op>&v,int i,int t,int c=0,int s=0){v.push_back({(uint16_t)i,(uint16_t)t,(uint16_t)c,(uint16_t)s});};
 auto nx=[&]{nlan++;if(n==511)n=VB;else if(n==383)n=512+VB;else if(n!=447&&n%64==63)n+=VB+1+(n/64==1);else n++;if(n>=NL)abort();};auto bi=[&](int i,int t){if(t<0)pb(oK,i,24);else pb(oB,i,t);};
 auto a=[&](std::initializer_list<int> s){nx();for(int t:s)bi(n,t);};auto b=[&](int t){bi(NL+n,t);};auto c1=[&](int c){pb(oC,NL+n,c);};auto c2=[&](int c,int s=1){c1(c);pb(oC,2*NL+n,c+s);};
 auto o2=[&](int c,int q){c2(OC(c,q),27);};auto k1=[&](int k){pb(oK,NL+n,k);};auto k2=[&](const K*k){k1(k-x.b);pb(oK,2*NL+n,k-x.b+1);};auto wd=[&](K*f,int t,int c,int s){pb(oW,f-FW+n,t,c,s);};
 auto L=[&](int t){bi(3*NL+n,t);};auto Lc=[&](int c){pb(oC,3*NL+n,c);};auto Lk=[&](int t,int k){if(t<0)pb(oK,3*NL+n,k);else pb(oM,3*NL+n,t,k);};auto par=[&](int t,int c){pb(oP,3*NL+n,t,c);};
 int t=bG(0)+TT_,ck=bG(1)+TT_;
 for(int l=0;l<2;l++){int c=12*l,s=bS(l),g=bG(l),y=cY+4*l,*lf=mp[c+LF],*cm=mp[c+CM],mt=mp[c+IJ][2];
  for(int i=0;i<7;i++){int d=s+4*i;for(int q=0;q<5;q++){if(q<4)a({d+q});else a({d,d+1,d+2,d+3,-1});c2(mp[c+N0+i][2*q]);o2(c+LF+i,0);}}
  for(int h=0;h<2;h++){a({s+SD,-1});c2(lf[4*h]);c2(y+2*h);a({s+SD});c2(lf[4*h+2]);c2(y+2*h);}
  a({s+SRC,-1});c2(y);o2(c+CM,0);a({s+SRC,-1});c2(y+2);c2(mt);a({s+FF});c2(y);o2(c+IJ,2);a({s+FF,s+SRC});c2(y);o2(c+IP,2);
  a({s+SRC});b(s+CUR);L(s+FF);a({s+CUR,-1});b(g+SP);if(l)b(ck);L(g+EE);
  a({g+EE});c1(OC(c+IP,1));k1(x.bk+l-x.b);wd(B0,s+BK,32,0);
  if(l)a({g+SP,ck,-1});else a({g+SP,-1});c2(mt);k2(l?x.fr[0]:x.b);a({g+SP});c2(mp[c+PK][2]);c2(mp[RK][2]);
  if(l)a({g+SP,ck});else a({g+SP});c1(mt);pb(oM,NL+n,g+MD,25);wd(B0,bA(l),VB,0);wd(B0,bH(l),64,64);a({s+SRC});c1(y+2);wd(B0,bW(l),64,64);
  a({g+MD});c1(cm[6]);a({g+MD});c2(cm[2]);k2(x.nat);a({g+SP});b(g+MD);L(g+QM);
  a({g+SP,g+QM});c1(cm[6]);wd(B0,bN(l),VB,0);wd(B0,bM(l),VB,0);wd(B0,bA(l),VB,0);wd(B0,bD(l),VB+1,0);a({g+QM});wd(B0,bN(l),VB,0);wd(B0,bM(l),VB,0);wd(B0,bA(l),VB,0);a({});L(bD(l));
  a({});nT[l]=n;a({});par(bU(l),32);L(g+SP);if(l)L(ck);a({});par(bV(l),4*NCO);L(s+CUR);L(-1);a({});par(bV(l)+4*NCO,4*NCO);L(s+CUR);
  a({});Lc(mp[c+IJ][8]);Lk(-1,26);Lk(g+SP,27);if(l)Lk(ck,27);
  for(int h=0;h<2;h++){a({g+SB_});c1(mp[RK][2+h]);Lc(mp[O0+l][7+2*h]);}}
 for(int i=0;i<4;i++){int*cm=mp[i<2?12*i+CM:O0+i-2],nb=bG(i&1)+(i<2?NI:NO_);auto am=[&]{if(i<2)a({nb,bG(i)+SP});else if(i==2)a({nb,-1});else a({nb,ck,-1});};
  a({nb});c2(cm[2]);k2(x.nat);am();c2(cm[2]);c2(cS);if(i<2){a({nb,-1});wd(B0,bN(i),VB,0);am();bi(n,-1);wd(B0,bM(i),VB,0);}else{a({nb});c1(cm[6]);wd(LG,bN(i),VB,0);am();c1(cm[6]);wd(LG,bM(i),VB,0);}if(i!=2){am();b(nb);}else{a({});L(nb);L(-1);}}
 a({t,-1});o2(RK,0);k2(x.rk);a({t});o2(RK,0);k2(x.td);a({t,-1});o2(IJ,0);k2(x.fr[0]);a({t,-1});o2(O0,0);k2(x.x[0]);
 a({t,-1});k1(30);wd(B0,bF,VB,0);a({t,-1});b(bC(3)+VB-1);a({t,-1});pb(oM,NL+n,bG(0)+SP,31);k1(31);
 a({ck});o2(O1,0);k2(x.fr[1]);a({ck});o2(12+IJ,2);k2(x.x[1]);a({ck});c2(mp[O1][2]);k2(x.fr[0]);a({ck,t,-1});o2(12+IJ,0);k2(x.fr[1]);a({ck,t,-1});o2(O1,0);k2(x.x[1]);a({ck});b(bG(1)+SP);a({ck});b(t);
 a({});Lc(mp[O1][8]);Lk(-1,28);Lk(ck,29);a({});for(int i=0;i<4;i++)L(bN(i));L(bF);a({});for(int i=0;i<4;i++)L(bM(i));}
static K gl_load(const Wit&w,const Pub&x){memcpy(cell+cY,w.y,416);K bad=zero;
 for(int c=0;c<27;c++){if(c%12==N0){memcpy(cell+mp[c][0],w.in[c],1120);c+=7;}for(int q=0;q<10;q++){int k=mp[c][q];if(nw1[c]>>q&1)cell[k]=w.in[c][q];else bad|=w.in[c][q]^(k<0?pubc(x,c,q):cell[k]);}}return bad;}
#include "glue.h"
