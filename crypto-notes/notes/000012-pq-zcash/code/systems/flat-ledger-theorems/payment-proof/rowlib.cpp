// rowlib.cpp: fill + chk as a library, so that the rows decide a witness
#include "circuit.cpp"
#include <set>
extern "C"{ void rw_init(){circ_init();}
int rw_run(const char*s,const char*w,const char*po,char*out){static Stm S; static Wit W; static Ports P; memcpy(&S,s,sizeof S); memcpy(&W,w,sizeof W); fill(&S,&W,&P); memcpy(&P,po,sizeof P);
 std::vector<int>b; int n=chk(&S,&P,&b); *out=0; for(int f:std::set<int>(b.begin(),b.end()))if(strlen(out)<900)strcat(strcat(out,CI.fam[f]),";"); return n;}}
