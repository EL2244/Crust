// witness, prover and verifier drivers
#include "field.h"
#include "transcript.h"
#include "layer_kernels.h"
#include "protocol.h"
#define PF cx->pf
#define NP cx->np
static long VC; static V FMK[25]; static size_t FG;
static void start(Tr*t,int ver){memset(t,0,sizeof*t); t->pf=PF; t->ver=ver; t->s[21]=NE*1000+NR*10+FULL; t->s[22]=IN[5]^OUT[3];}
static void __attribute__((noinline)) witness(){size_t ng=(size_t)64<<NE; int no=FULL?25:4; u64*in=IN,*out=OUT; V*bb=BB; for(size_t g=0;g<ng;g++)wit8(in+g*168,out+g*8*no,no,bb+g*25,NR,0,0);
 if(FL>=0)wit8(in+FG*168,out+FG*8*no,no,bb+FG*25,NR,FL,FMK); _mm_sfence();}
static int cmpd(const void*a,const void*b){double x=*(double*)a,y=*(double*)b; return x<y?-1:x>y;}
static void lay(){static double q[4096]; const char*nm[9]={"all","out","fold","tail","onD","s5","s6","s7","s8"}; printf("  inner layers ns/512 min/q1/med:"); for(int i=0;i<9;i++){for(int k=0;k<NLT;k++){q[k]=LT_[k][i]; if(!i)for(int j=1;j<9;j++)q[k]+=LT_[k][j];} qsort(q,NLT,8,cmpd); double f=1e6/(1600<<NE); printf(" %s %.1f/%.1f/%.1f",nm[i],q[0]*f,q[NLT/4]*f,q[NLT/2]*f);} puts("");}
static void prove(){double lt[12],t0=nanos()/1e6; witness(); TM(0) Tr t; St s; start(&t,0); top(&t,&s); for(int l=NR-1;l>=0;l--)prove_layer(&t,&s,l); NP=t.n;}
static double vt_; static int verify(){Tr t; St s; start(&t,1); top(&t,&s); int no=FULL?25:4; s.v=oracle(&s,OUT,no,8*no,8,1); double t0=now(); for(int l=NR-1;l>=0;l--)if(!verify_layer(&t,&s,l))return -l-1; vt_=now()-t0; VC=t.calls; return fe(s.v,oracle(&s,IN,21,168,1,21))?1:0;}
static u64 rs=88172645463325252ULL; static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x2545F4914F6CDD1DULL;}
static Cx*mk(){size_t J=(size_t)512<<NE; int no=FULL?25:4; Cx*c=big(sizeof(Cx)); c->in=big(J*168+8192);c->out=big(J*8*no);c->bb=big(J*200+409600);c->tbl=big(((size_t)25600<<NE)+65536);c->kw=big(sizeof(KW)*5<<NE);c->pf=big(1<<20); for(size_t i=0;i<J*21;i++)c->in[i]=rn(); return c;}
static int chk(){size_t J=(size_t)512<<NE; int no=FULL?25:4; for(int k=0;k<64;k++){size_t n=rn()%J; u64 A[25]={0}; memcpy(A,IN+n*21,168); kp(A,NR); for(int i=0;i<no;i++)if(A[i]!=OUT[n/8*8*no+8*i+(n&7)])return -99;} return verify();}
