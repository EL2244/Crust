// dump.cpp: the tables of circuit.cpp as text, and the public words of a statement (for checker.py). MU=file dump stm out [f]
#include <stdlib.h>
#include "circuit.h"
#include <stdio.h>
int main(int n,char**v){if(n<3)return fputs("usage: dump stm out [f]\n",stderr),2; u64 mu[16]={}; FILE*g=fopen(getenv("MU")?getenv("MU"):"mu.bin","rb"); if(RT==2&&(!g||fread(mu,8,16,g)!=16))return 2; circ_init(mu); static Stm s; FILE*f=fopen(v[1],"rb"); if(!f||fread(&s,sizeof s,1,f)!=1)return 1; FILE*o=fopen(v[2],"w"); if(!o)return 1; static u64 w[4096][2]; pubs(&s,w);
 for(int h=0;h<BETA;h++){fprintf(o,"c"); for(int a=0;a<64;a++)fprintf(o," %d",CI.cls[h][a]); fprintf(o,"\n");}
 for(int k=0;k<2;k++)for(auto&p:k?CI.xp:CI.lp){fprintf(o,k?"x":"l"); for(auto&q:p)fprintf(o," %d %d %d %d",q.src,q.dst,q.len,q.mode); fprintf(o,"\n");}
 for(auto&t:CI.T)fprintf(o,"T %d %d %d %d %d %d %d\n",t.cl,t.i,t.s,t.y,t.to,t.pl,t.sh);
 for(auto&t:CI.L)fprintf(o,"L %d %d %d %d %d %d\n",t.cl,t.i,t.s,t.to,t.pl,t.pat);
 for(auto&t:CI.C){fprintf(o,"C %d %d %d",t.cl,t.to,t.pl); for(int i=0;i<8;i++)fprintf(o," %lu",t.w[i]); fprintf(o,"\n");}
 for(auto&t:CI.P)fprintf(o,"P %d %d %d %d %d %d %d %d\n",t.h,t.a,t.i,t.s,t.to,t.pl,t.bit,t.f);
 for(auto&t:CI.E)fprintf(o,"E %u %d %d %d %d %d %d\n",t.e,t.h,t.a,t.i,t.s,t.pat,t.byp);
 for(auto&t:CI.R)fprintf(o,"R %u %d %d %lu %lu\n",t.e,t.kind,t.idx,t.w[0],t.w[1]);
 for(auto&t:CI.O)fprintf(o,"O %u %d %d %d %d\n",t.e,t.h,t.i,t.s,t.q);
 fprintf(o,"M"); for(u64 m:CI.mu)fprintf(o," %lu",m); fprintf(o,"\n");
 if(n>3)for(auto f:CI.fam)puts(f);
 for(int i=0;i<CI.npub;i++)fprintf(o,"w %lu %lu\n",w[i][0],w[i][1]);}
