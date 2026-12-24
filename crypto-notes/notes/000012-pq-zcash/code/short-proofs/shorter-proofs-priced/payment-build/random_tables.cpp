// random_tables.cpp: random tables and rows (engine test; only the statement test, the first round test and Tie fail)
#include "circuit.h"
#include <stdlib.h>
#include <string.h>
u64 (*RW)[26][64]; Circ CI; static u64 s=88172645463325252ULL; static u64 rn(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
void circ_init(){RW=(u64(*)[26][64])aligned_alloc(2<<20,(NGR+64)*13312L); for(int h=0;h<BETA;h++)for(int a=0;a<64;a++)CI.cls[h][a]=h<HB?cC:h>HB?cR:a<2?cC:a<19?cF:a<43?cL:a<62?cX:cW;
 for(u8 c=0;c<6;c++)for(u8 i=0;i<32;i++){int call=c==cX||c==cW?i&1:i<(c==cR?31:c==cC?30:28); if(!call){for(u8 q=0;q<4;q++)if(rn()&1)CI.T.push_back({c,i,q,yAN,i,q,0,0}); else if(GM_)for(u8 g:{26,27})CI.T.push_back({c,i,q,g,u8(rn()&1?i:rn()%32),u8(rn()%16),0,0}); continue;}
  auto J=[&](u8 i,u8 q,int x,u8 to,int j){for(int g=0;g<4;g++)CI.T.push_back({c,i,q,u8(4*x+g),to,u8(g==3?9:j<3?3*j+g:10+g),u8(g==3?j:0),0});}; for(int q=0;q<3;q++)J(i,q,0,i,q),J(i,q+1,1,i,q);
  int two=c!=cR&&c!=cX&&c!=cW; if(two&&i&1)J(i-1,3,0,i,3),J(i,0,1,i,3); else{for(int g=0;g<4;g++)CI.T.push_back({c,i,0,u8(yIa+g),i,u8(g<3?10+g:9),u8(g<3?0:3),0}); if(!two)CI.T.push_back({c,i,0,yMX,i,10,0,0}); if(c==cR&&i==2)CI.T.push_back({c,i,0,yM2,i,10,0,0}),CI.T.push_back({c,i,0,yQ,i,9,5,0});}
  if(!two||i&1)for(int g=0;g<(c==cC?1:c==cL||c==cW?7:3);g++)CI.T.push_back({c,i,3,u8(yOa+g),u8(c==cR?i+1:c==cF?5:i),13,0,0});}
 auto pat=[&](int w){Pat p; for(int k=rn()%3+1;k;k--){int m=rn()%3,len=rn()%(w-1)+2,d=rn()%(w-len+1),sr=rn()%(1600-len); if(w>128&&rn()&1)m=0,len=128,d&=~63,sr&=~63,d=d>384?384:d,sr=sr>1408?0:sr; p.push_back({u16(sr),u16(d),u16(len),u16(m)});} return p;};
 for(int i=0;i<200;i++)CI.lp.push_back(pat(512)); for(int i=0;i<300;i++)CI.xp.push_back(pat(128));
 for(int k=0;k<370;k++){u8 c=rn()%5; CI.L.push_back({c,u8(c==cX?rn()%16*2:c==cR?31:30+rn()%2),u8(rn()%(c==cR?2:c==cX?4:3)),u8(rn()%32),u8(rn()%16),u16(rn()%200),0});} for(int k=0;k<100;k++){LocC l={u8(rn()%5),u8(rn()%32),u8(rn()%16),0}; for(auto&w:l.w)w=rn(); CI.C.push_back(l);}
 if(FA)for(int w=FA>1?0:2;w<TN_+2;w++)for(int h=HB+1;h<BETA;h++)for(int i=RG_;i<RP_*PR_;i+=PR_)for(int a=0;a<64;a++)CI.P.push_back({(u8)h,(u8)a,(u8)i,2,u8(w<2?i:i-1),u8(w<2?7+w:13),u16(w<2?63:62+w),u32(PN_*((64*(h-HB-1)+a)%KS)+w),0}); for(int f=0;f<64*(BETA-HB-1)*!FA;f++)CI.P.push_back({u8(HB+1+f/64),u8(f&63),31,0,30,13,1300,u16(f%KS),0}); u32 e=0; for(int h=0;h<BETA;h++)if(h!=HB)for(int w=0;w<9;w++)for(int a=0;a<64;a++,e++){CI.E.push_back({e,u8(h),u8(a),31,0,u16(w),0}); CI.E.push_back({e,HB,u8(h>HB?50:rn()%64),u8(h>HB?w:rn()%32),u8(h>HB?0:rn()%2),u16(10+rn()%(h>HB?1:8)),0});}
 for(int k=0;k<3000;k++,e++){for(int j=0;j<2;j++)CI.E.push_back({e,HB,u8(rn()%64),u8(rn()%16*2),u8(rn()%4),u16(20+rn()%16+16*(k%17)*(rn()%9==0)),u8(rn()%50==0)}); if(k<NPW)CI.R.push_back({e,rPORT,u16(k)}); else if(k<1200)CI.R.push_back({e,rPUB,u16(k%50)}); else CI.R.push_back({e,rCONST,0,{rn(),rn()}});} for(int k=0;k<(X32?32:112);k++)CI.O.push_back({e-1-k/8,u8(k/64),u8(k&31),u8(k>>4&2),u8(k&7)}); CI.ne=e; CI.efam.assign(e,0); CI.npub=50;}
void pubs(const Stm*st,u64(*w)[2]){memcpy(w,st,800);}
void fill(const Stm*,const Wit*,Ports*p){for(long i=0;i<NGR*1664L;i++)((u64*)RW)[i]=rn()&~(i%1664>=1616?1ULL<<TH_:0); for(int i=0;i<2*NPW;i++)((u64*)p)[i]=rn();}
int chk(const Stm*,const Ports*,std::vector<int>*){return 1;}
int chkq(const Stm*,const Ports*){return 1;}
