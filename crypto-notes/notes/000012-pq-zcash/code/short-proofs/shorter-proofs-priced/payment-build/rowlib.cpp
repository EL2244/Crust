// rowlib.cpp: fill and chk as a library
#include "circuit.cpp"
#include <set>
extern "C"{ void rw_init(){circ_init();}
int rw_run(const char*s,const char*w,char*po,int own,char*out){static Stm S; static Wit W; static Ports P; memcpy(&S,s,sizeof S); memcpy(&W,w,sizeof W); fill(&S,&W,&P); if(own)memcpy(po,&P,sizeof P); else memcpy(&P,po,sizeof P);
 std::vector<int>b; int n=chk(&S,&P,&b); *out=0; for(int f:std::set<int>(b.begin(),b.end()))if(strlen(out)<900)strcat(strcat(out,CI.fam[f]),";"); return n;}}
