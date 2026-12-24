// test_pinned_commit LJ LK reps lanes...: committed lanes per block of 2^LK calls; TC=t weakens the proof to t opened columns and no grinding
#include "pinned_commit.c"
static u64 rs=88172645463325252ULL; static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x2545F4914F6CDD1DULL;} static F rf(){return _mm_set_epi64x(rn(),rn());}
static V*OI; static u8 pf[1<<20]; static size_t np; static F r1[16],r2[16],U1[1600],U2[1600],v;
static F truth(){static F e1[16384],e2[16384]; eqt(r1,LJ,e1);eqt(r2,LJ,e2); F s=F0; for(long c=0;c<1<<LJ;c++){F a=F0,b=F0; for(int l=0;l<25;l++)if(msk[c>>LK]>>l&1)for(u64 x=((u64*)(OI+(c>>3)*25+l))[c&7];x;x&=x-1){int z=64*l+__builtin_ctzll(x); a=fx(a,U1[z]);b=fx(b,U2[z]);} s=fx(s,fx(fm(a,e1[c]),fm(b,e2[c])));} return s;}
static void fresh(int d){if(d)for(long i=0;i<25L<<LJ;i++)((u64*)OI)[i]=rn(); for(int i=0;i<16;i++)r1[i]=rf(),r2[i]=rf(); for(int i=0;i<1600;i++)U1[i]=rf(),U2[i]=rf(); v=truth();}
static void P(F w){Tr t; tr_init(&t,pf,sizeof pf,0); pp_commit(&t,OI); pp_open(&t,OI,r1,U1,r2,U2,w); np=t.n; free(t.buf-64);}
static int Vf(F w){Tr t; tr_init(&t,pf,np,1); int ok=pp_vcommit(&t)&&pp_verify(&t,r1,U1,r2,U2,w)&&t.n==np; free(t.buf-64); return ok;}
#include "test_pinned_cheats.h"
int main(int ac,char**av){int lj=atoi(av[1]),lk=atoi(av[2]),reps=atoi(av[3]); u32 m[64]={0}; for(int b=0;b<1<<(lj-lk);b++){int n=4+b<ac?atoi(av[4+b]):0; m[b]=(1u<<n)-1;} if(getenv("TC"))pp_tcut=atoi(getenv("TC")); pp_init(lj,lk,m); pp_info(); OI=big(200L<<lj); return neg(reps);}
