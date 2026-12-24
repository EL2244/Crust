// validate CHAIN (env QUIET, FILES, TIMES): the ledger rules of ledger.h on every block of a chain file. With FILES, the folder of circuit files, the proofs are checked by the code in proofs/; without it they are read as passed. TIMES prints the least of five times for each block with proofs, and its parts. One line a block, then agreement with the recorded verdicts; status 1 if one differs
#define PROOFS
#include "ledger.h"
int main(int ac,char**av){finit();bool qt=getenv("QUIET");B s=rdf(av[1]);const char*p=s.c_str();net(jp(p));Rd r(s);r.p=s.find('\n')+1;int ag=0,dis=0,sk=0,tk=0;
 for(int i=0;!r.end();i++){B blk=r.get(r.n(4)),vd=r.get(r.n(1));
  auto u=BYH.find(blk.size()>=36?blk.substr(4,32):B());if(u==BYH.end()&&blk.size()>=36&&vd!="parent"){sk++;if(!qt)printf("%d skip\n",i);continue;}B hh;const char*e=0;
  try{if(u==BYH.end())NO("parent");hh=check(blk,u->second);}catch(Ref&x){e=x.r;}
  if(getenv("TIMES")&&!e&&SPENT_S[2]>0){double b[4]={1e9};for(int k=0;k<5;k++){memset(SPENT_S,0,24);double t=seconds();check(blk,u->second);t=seconds()-t;if(t<*b)*b=t,memcpy(b+1,SPENT_S,24);}printf("bytes %zu ms %.1f records %.1f merges %.1f seals %.1f\n",blk.size(),1e3*b[0],1e3*b[1],1e3*b[2],1e3*b[3]);}memset(SPENT_S,0,24);
  bool same=!e==vd.empty();(same?ag:dis)++;tk+=!e;if(!e&&vd.size()&&BYH[hh]==(int)ST.size()-1)BYH.erase(hh);
  if(!qt||!same)printf("%d %s %s recorded=%s%s\n",i,e?"refuse":"take",e?e:"",vd.size()?vd.c_str():"take",same?"":" DIFFER");}
 printf("same %d differ %d skipped %d taken %d\n",ag,dis,sk,tk);return dis>0;}
