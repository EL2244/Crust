// count_wallet.cpp: operations of a wallet prover, of Check and of a validator's share. count_wallet NAME stm wit
// It includes the prover.cpp on the include path: set W's, or with -DSIX_ROUNDS that of the base and middle sets.
#include <time.h>
static int stopped_clock(clockid_t,timespec*t){*t={}; return 0;}   // the provers' timers branch on the time
#define clock_gettime stopped_clock
#include "prover.cpp"
#undef clock_gettime
static double milliseconds(){timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec*1e3+1e-6*t.tv_nsec;}
#include "counters.h"
static void rdf(const char*f,void*p,size_t n){FILE*a=fopen(f,"rb"); if(!a||fread(p,1,n,a)!=n){printf("read %s\n",f);exit(1);} fclose(a);}
NI void eight_steps(V*A){kp8(A);}                                   // eight calls of the permutation
alignas(64) static K be[256],db[64],ds[64];
#ifdef SIX_ROUNDS
static void start(Stm*){pay_init();}
static int make(Stm*s,Wit*w,u8*ck,u8*stub,u8*B){return prove(s,w,ck,stub,B,0);}
static void fold_weights(){volatile K f=fold(be,db,ds);}
enum{LAST=5};
#else
static void start(Stm*s){pay_init((u8*)s->pid);}
static int make(Stm*s,Wit*w,u8*ck,u8*stub,u8*B){keys(s,w,ck); return prove(s,w,ck,stub,B,0);}
static void fold_weights(){K f[2]; fold(be,db,ds,f);}
enum{LAST=6};
#endif
int main(int ac,char**av){
 Stm*s=(Stm*)big(sizeof(Stm)); Wit*w=(Wit*)big(sizeof(Wit)); u8*B=(u8*)big(BSZ+64),stub[448],ck[32]={1}; rdf(av[2],s,sizeof*s); rdf(av[3],w,sizeof*w);
 static payW W; static V A[40]; Count first,step,prover,tries,checker,share,a;
 a=counters(); start(s); int bad=make(s,w,ck,stub,B); first=since(a);                   // the first run also builds the type's tables
 double t=milliseconds(); a=counters(); for(int i=0;i<100000;i++)eight_steps(A); step=since(a); t=milliseconds()-t;
 ck[1]=1; double n0=ntry; a=counters(); bad|=make(s,w,ck,stub,B); prover=since(a); double n1=ntry-n0;
 Sp sp; memset(&sp,0,sizeof sp); a=counters(); long n=grind(&sp,&RE,LAST); tries=since(a); n=(n/16+1)*16;   // tries come sixteen at a time
 a=counters(); bad|=check(s,stub,B); checker=since(a);
 for(int i=0;i<1024;i++)((u32*)be)[i]=rand(); for(int i=0;i<256;i++)((u32*)db)[i]=rand(),((u32*)ds)[i]=rand();
 BND=*s; bnd=1; pay_weights(s,stub,&W); fold_weights(); a=counters(); bad|=pay_weights(s,stub,&W); fold_weights(); share=since(a);
 for(int i=0;i<3;i++){prover.v[i]-=(uint64_t)(n1*tries.v[i]/n); first.v[i]-=prover.v[i]+(uint64_t)(n0*tries.v[i]/n);}
 printf("%s, K %d, inputs %d, body %zu, accepted %d\n",av[1],KS,NIN,BSZ,!bad);
 show(" permutation call",step,800000); show(" grinding try",tries,n); show(" tables of a type",first,1);
 show(" prover less grinding",prover,1); show(" Check and Tie",checker,1); show(" Derive, weights and fold",share,1);
 fprintf(stderr,"%s: %.1f million calls of the permutation a second\n",av[1],800./t);}
