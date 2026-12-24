// test_fill.cpp files.. : table sizes; rows and ports on true instances
#include "circuit.cpp"
static void ld(const char*b,const char*x,void*p,size_t n){std::string s=std::string(b)+x; FILE*f=fopen(s.c_str(),"rb"); if(!f||fread(p,1,n+1,f)!=n)DIE("file %s",s.c_str()) fclose(f);}
static Stm s[2]; static Wit w[2]; static Ports p,q[2];
int main(int c,char**v){circ_init(mufile()); std::map<u64,int> g; for(auto&x:CI.E)g[GR(x.h,x.i,x.s)*1024+x.pat]++; printf("K %d terms %zu loc %zu (%zu pat) const %zu cross %u ends %zu (%zu pat, %zu groups) rhs %zu fam %zu boxes %d and %d\n",KS,CI.T.size(),CI.L.size(),CI.lp.size(),CI.C.size(),CI.ne,CI.E.size(),CI.xp.size(),g.size(),CI.R.size(),CI.fam.size(),nbox,nand);
 for(int i=1;i<c;i++){ld(v[i],".stm",s,sizeof*s);ld(v[i],".wit",w,sizeof*w);ld(v[i],".prt",q,sizeof*q); std::vector<int> bad; fill(s,w,&p); int k=chkq(s,&p),n=chk(s,&p,&bad); printf("%s: false %d, quick check %d, ports differ %d:",v[i],n,k,!!memcmp(&p,q,sizeof p)); for(int f:bad)printf(" [%s]",CI.fam[f]); puts("");}}
