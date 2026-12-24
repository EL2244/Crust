// test_plain_layers LJ JL mode step: JL live calls of 2^LJ; mode 0 sizes, mode 1 flips and lies
#include "params.h"
void pl_init(int,int),pl_prove(Tr*,const V*,F*,F*,F*),pl_fold(const V*,const F*,F*),pl_out(const V*,V*); int pl_verify(Tr*,F*,F*,F*); extern double pl_tm[8]; extern int pl_cheat,pl_cm;
static u64 rs=88172645463325252ULL; static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x2545F4914F6CDD1DULL;} static F rf(){return _mm_set_epi64x(rn(),rn());}
static int LJ,JL; static V*I,*O; static u8 pf[1<<20]; static F r0[24],U0[1600],v0,r[24],U[1600],v,S[1600]; static size_t np;
static void st(Tr*t,int ver){tr_init(t,pf,ver?np:sizeof pf,ver); memcpy(r,r0,sizeof r);memcpy(U,U0,sizeof U);v=v0; tr_pub(t,r,sizeof r);tr_pub(t,U,sizeof U);tr_pub(t,&v,16);}
static void pr(){Tr t; st(&t,0); pl_prove(&t,I,r,U,&v); np=t.n; free(t.buf-64);}
static int ve(){Tr t; st(&t,1); int ok=pl_verify(&t,r,U,&v)&&t.n==np; free(t.buf-64); if(!ok)return -1; pl_fold(I,r,S); return fe(fdot(U,S,1600),v);}
int main(int c,char**a){LJ=atoi(a[1]);JL=atoi(a[2]); int md=atoi(a[3]),reps=atoi(a[4]); f_init(); pl_init(LJ,JL); I=big(200L<<LJ);O=big(200L<<LJ); for(long i=0;i<25L*JL;i++)((u64*)I)[i]=rn(); pl_out(I,O);
 for(int i=0;i<24;i++)r0[i]=rf(); for(int i=0;i<1600;i++)U0[i]=rf(); double f0=now(); pl_fold(O,r0,S); f0=now()-f0; v0=fdot(U0,S,1600);
 {F n=F0; int x=777; for(long k=0;k<1L<<LJ;k++)if(((u64*)(O+(k>>3)*25+x/64))[k&7]>>(x&63)&1){F e=F1; for(int j=0;j<LJ;j++)e=fm(e,k>>(LJ-1-j)&1?r0[j]:fx(r0[j],F1)); n=fx(n,e);} printf("fold ok %d %.2f ms\n",fe(n,S[x]),f0);}
 if(md==0)for(int k=0;k<reps;k++){memset(pl_tm,0,64); double t0=now(); pr(); double t1=now(); Tr t; st(&t,1); pl_verify(&t,r,U,&v); double t2=now(); printf("LJ %d JL %d ok %d bytes %zu P %.2f ms (%.2f us/call; trace %.1f set %.1f grid %.1f fold %.1f tail %.1f end %.1f) V %.2f ms\n",LJ,JL,ve(),np,t1-t0,(t1-t0)*1e3/JL,pl_tm[0],pl_tm[1],pl_tm[2],pl_tm[3],pl_tm[4],pl_tm[5],t2-t1);}
 if(md==1){pr(); int acc=0,n=0; for(size_t i=0;i<np;i+=16){size_t p=i+rn()%16; u8 b=1<<rn()%8; pf[p]^=b; acc+=ve()==1; n++; pf[p]^=b;} printf("flips accepted %d/%d, honest %d\n",acc,n,ve());
  acc=n=0; for(int i=0;i<np/16;i+=reps){pl_cheat=i; pr(); acc+=ve()==1; n++;} pl_cheat=-1; printf("one lie then consistent prover accepted %d/%d\n",acc,n);
  acc=n=0; int mid=0; pl_cm=1; for(int k=0;k<20;k++){F s=v0; v0=fx(v0,rf()); pr(); int z=ve(); acc+=z==1; mid+=z==0; n++; v0=s;} printf("false v, patched at every layer: accepted %d/%d (die only at the input claim %d)\n",acc,n,mid);
  acc=n=0; for(int k=0;k<20;k++){long w=rn()%(25L<<LJ); u64 b=1ULL<<rn()%64; ((u64*)O)[w]^=b; F s=v0; pl_fold(O,r0,S); v0=fdot(U0,S,1600); pr(); acc+=ve()==1; n++; v0=s; ((u64*)O)[w]^=b;} printf("one wrong Out bit accepted %d/%d\n",acc,n);
  acc=n=0; pl_cm=0; for(int k=0;k<20;k++){pr(); long w=rn()%(25L<<LJ); u64 b=1ULL<<rn()%64; ((u64*)I)[w]^=b; acc+=ve()==1; n++; ((u64*)I)[w]^=b;} printf("In bit changed after proving accepted %d/%d\n",acc,n);}
}
