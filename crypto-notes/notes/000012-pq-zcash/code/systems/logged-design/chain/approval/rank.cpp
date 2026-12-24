// rank test: coins fixed, one pad family fixed, so the view is affine in the tape. rank ka s family control coins
#include "approval_fixed_coins.h"
int main(int c,char**a){if(c!=6)return fputs("usage: rank ka s family control coins\n",stderr),2; init();int g[9];F(i,c-1)g[i]=atoi(a[i+1]);Rel R=relAes(3,7,2112);PQ P{8,2,3,g[0],2,g[1],60};u8 hm[144]={3,1,4,1,5,9,2,6};GO("hm",hm,32).at(0,hm,144);P.init(R,hm,hm);FAM=g[2];CTL=g[3];CS=g[4];
 In I={};Bytes st,bd;int m2=2*P.eta*(P.d+1)+16*33*P.s,m3=16*(P.A-1),nb=m2+m3+2*P.rows*P.l,w=nb/8+1,rk=0,idle=0;vector<vector<u64>>pv(8*nb);vector<u64>v0;
 for(u32 t=0;idle<40;t++){memcpy(I.aux,&t,4);Prove(P,I,st,bd);vector<u64>v(w,0);u8*o=(u8*)&v[0],*p=&bd[32+P.port];memcpy(o,p,m2);memcpy(o+m2,p+m2,m3);p+=m2+m3;F(i,P.l)memcpy(o+m2+m3+2*P.rows*i,p+32,2*P.rows),p+=32+2*P.rows+64*P.lv;
  if(!t){v0=v;continue;}F(i,w)v[i]^=v0[i];idle++;F(i,w)while(v[i]){int b=64*i+__builtin_ctzll(v[i]);if(pv[b].empty()){pv[b]=v;rk++;idle=0;goto n;}for(int j=i;j<w;j++)v[j]^=pv[b][j];}n:;}
 printf("k %d s %d fixed %s control %d coins %d: bits %d rank %d want %d\n",P.k,P.s,FAM?"f":"e",CTL,CS,8*nb,rk,8*nb-128*P.s*(FAM?16:2));}
