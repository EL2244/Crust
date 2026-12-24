// rank test of the hiding condition, true relation, quarters, pads; l 3, eta 2, N 32; challenges fixed. FAM 0: e pads fixed, whole view; 1: all pads free, view less V. Controls: 1 r in the 64-bit field, 2 conjugate r, 3 a mask row zero, t > 3 one pad of part t zero
#define RANK_TEST
#include "short_proof.h"
int main(int c,char**a){if(c!=4)return fputs("usage: rank view control challenges\n",stderr),2;init();FAM=atoi(a[1]);CTL=atoi(a[2]);CS=atoi(a[3]);Rel R=relAes(3,7,2112);PX P(8,2,3,2,99,255);u8 hm[144]={3,1,4};GO("hm",hm,32).at(0,hm,144);P.init(R,hm,hm);CX C(P);
 In I={};Bytes st,bd;int m2=P.wR+TL-48,m3=16*(P.A-1),mv=m2+m3*!FAM,nb=mv+2*RO*P.l,w=nb/8+1,rk=0,idle=0;vector<vector<u64>>pv(64*w);vector<u64>v0;
 for(u32 t=0;idle<40;t++){memcpy(I.aux,&t,4);C.prove(I,st,bd);vector<u64>v(w,0);u8*o=(u8*)&v[0],*p=&bd[144];memcpy(o,p,mv);F(i,P.l)memcpy(o+mv+2*RO*i,p+m2+m3+322*i+32,2*RO);
  if(!t){v0=v;continue;}F(i,w)v[i]^=v0[i];idle++;F(i,w)while(v[i]){int b=64*i+__builtin_ctzll(v[i]);if(pv[b].empty()){pv[b]=v;rk++;idle=0;goto n;}for(int j=i;j<w;j++)v[j]^=pv[b][j];}n:;}
 printf("view %d control %d challenges %d: bits %d rank %d want %d\n",FAM,CTL,CS,8*nb,rk,8*nb-3072*!FAM);}
