// bench.cpp reps stm wit : times one build of a wallet prover; compiled in the prover's folder by bench.sh
// wallet: rehash of the epoch trees' tops (set A), keys, proof and the wallet's own Check, without grinding; grinding: mean time of a try, times the expected number of tries
// relay: the digest of the roots or tops, unpacking (set A) and Check; packed: the same on set A's packed encoding, which drops the values that Check determines
#include "prover.cpp"
#include <sys/resource.h>
static void rd(const char*f,void*p,size_t n){FILE*a=fopen(f,"rb"); if(!a||fread(p,1,n,a)!=n){printf("read %s\n",f);exit(1);} fclose(a);}
static double med(std::vector<double> v){std::sort(v.begin(),v.end()); return v[v.size()/2];}
template<class F> static double timed(F f){double t=now(); f(); return now()-t;}
int main(int ac,char**av){int reps=atoi(av[1]); Stm*s=(Stm*)big(sizeof(Stm)); Wit*w=(Wit*)big(sizeof(Wit)); u8*B=(u8*)big(BSZ+64),*B2=(u8*)big(BSZ+64),*z=(u8*)big(BSZ+64),stub[448],ck[32]={1}; u64 d[4]; rd(av[2],s,sizeof*s); rd(av[3],w,sizeof*w); size_t up=BSZ; int bad=0;
#if defined FA
 pay_init((u8*)s->pid); BND=*s; bnd=1; auto tops=[&]{nrof((u8*)s->R,s->e,d);}; auto before=[&]{tops(); keys(s,w,ck);};
#elif defined RT
 pay_init((u8*)s->pid); auto tops=[&]{g32("nr",(u8*)s->R,64*s->e,d);}; auto before=[&]{keys(s,w,ck);};
#else
 pay_init(); auto tops=[&]{g32("nr",(u8*)s->R,64*s->e,d);}; auto before=[&]{};
#endif
 std::vector<double> wa,wh,ch,re,rp,to; double first=0,tries=0; for(int g:GB)tries+=1<<g;
 for(int r=0;r<=reps;r++){ck[1]=r; double g=tgr,t=timed([&]{before(); bad|=prove(s,w,ck,stub,B,0); bad|=check(s,stub,B);}); if(!r){first=t; continue;} wh.push_back(t); wa.push_back(t-(tgr-g));
  for(int i=0;i<5;i++){ch.push_back(timed([&]{bad|=check(s,stub,B);})); to.push_back(timed(tops));
#ifdef FA
   up=pay_wire(B,z,2*!s->p); memset(B2,0,BSZ); re.push_back(timed([&]{tops(); pay_wire(B2,z,3-2*s->p); bad|=check(s,stub,B2);})); bad|=!pay_packed(s,stub,B,z,0); memset(B2,0,BSZ); rp.push_back(timed([&]{tops(); pay_packed(s,stub,B2,z,1); bad|=check(s,stub,B2);}));
#else
   re.push_back(timed([&]{tops(); bad|=check(s,stub,B);}));
#endif
  }}
 rusage u; getrusage(RUSAGE_SELF,&u); double ns=tgr/ntry*1e6,gr=ns*tries/1e6; std::sort(wh.begin(),wh.end());
 printf("upload %zu wallet %.0f (%.0f + grinding %.0f; runs %.0f-%.0f, first %.0f) try %.1f check %.2f relay %.2f",up,med(wa)+gr,med(wa),gr,wh[0],wh.back(),first,ns,med(ch),med(re)); if(rp.size())printf(" packed %.2f",med(rp)); printf(" rehash %.2f memory %ld%s\n",med(to),u.ru_maxrss>>10,bad?" REFUSED":"");}
