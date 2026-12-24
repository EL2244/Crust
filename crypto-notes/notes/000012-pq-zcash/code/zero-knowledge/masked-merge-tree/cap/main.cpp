// main.cpp: cap LIB DATA LEAF shape n cards            the number of committed groups, for the build
//           cap LIB DATA LEAF test WORLD n cards       tests
//           cap LIB DATA LEAF run WORLD n cards reps   sizes, then median times in ms on stderr
#include "tests.h"
static void times(const char*who,std::vector<std::map<std::string,double>>&v){fprintf(stderr,"%s:",who); for(auto&[k,x]:v[0]){std::vector<double> a; for(auto&m:v)a.push_back(m[k]); std::sort(a.begin(),a.end()); fprintf(stderr," %s %.1f,",k.c_str(),a[a.size()/2]);} fputs("\n",stderr);}
static std::map<std::string,double> laps_now(){std::map<std::string,double> m; for(int i=0;i<laps;i++)m[lap_name[i]]=lap_time[i],m["all"]+=lap_time[i]; return m;}
int main(int c,char**v){types_init(v[1],v[2],v[3]); folds_init(); bool only=!strcmp(v[4],"shape"); char**a=v+(only?5:6); Shape s(atoi(a[0]),atoi(a[1])); if(only)return printf("%d\n",s.groups+2),0;
 content_init(v[1]); p_init(1,2048,NODE->mu*NODE->nb); static Witness t; world_file(v[5],t.w,0); Array a0(s.calls,s.groups); Format f(s,a0); if(!strcmp(v[4],"test"))return tests(s,f,t.w),0;
 Records r; std::vector<u8> body(f.body()+64); Stub stub; u8 seed[32]={}; std::vector<std::map<std::string,double>> p,q; int bad=0; pick_all(t);
 for(int i=0;i<atoi(a[2]);i++){seed[0]=i; double x=now(); derive_all(t.w,r); x=now()-x; bad|=prove(s,f,t,r,seed,stub,body.data()); p.push_back(laps_now()); laps=0; bad|=verify(s,f,t.w,r,stub,body.data()); q.push_back(laps_now()); q.back()["(records)"]=x;}
 printf("contents %zu, batches %zu, nodes %zu in the shape (%d, %d): rows %d, groups %d, grid 64 x 32 x %d, side grids %d and %d, pads %d, ce %d B, body %zu B, Check %d calls; refused %d\n",t.w.contents.size(),t.w.batches.size(),t.w.cards.size(),s.contents,s.cards-1,64*(s.groups+2),s.groups+2,a0.m3,s.d0,s.d,s.pads,s.ce,f.body(),f.calls,bad);
 times("prover",p); times("verifier",q);}
