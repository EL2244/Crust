// simulate beta N out [seed]: N x (Rec | body), random coins and weights, bodies as the simulator samples them. Test data only
// The count "bad" covers pw_mod on every record and Check on the first two only. test.sh then runs Check on all of them.
#include "common.h"
struct Rn{u64 s; u64 operator()(){u64 z=s+=0x9E3779B97F4A7C15;z=(z^z>>30)*0xBF58476D1CE4E5B9;z=(z^z>>27)*0x94D049BB133111EB;return z^z>>31;} void fill(void*p,long n){R(i,n)((u8*)p)[i]=(*this)()>>23;}};
int main(int c,char**a){pw_init(); int be=atoi(a[1]),N=atoi(a[2]),M=m3(be),bad=0; long st=stride(be); u8*o=(u8*)aligned_alloc(64,st*N+63&-64);
#pragma omp parallel for schedule(dynamic) reduction(+:bad)
 for(int n=0;n<N;n++){Rn g={(u64)(c>4?atol(a[4]):1)<<32|n}; g.s=g(); Rec*r=(Rec*)(o+st*n); u8*B=(u8*)(r+1); memset(r,0,st); r->beta=be;r->p=n%3==1; g.fill(r->r,(u8*)r->sg-(u8*)r->r); memset(r->AL,0,256); for(F*a:{r->M,r->al,r->S})memset(a+MD,0,16*(NJ-MD)); r->M[MD][0]=1; u64 m=-1; while(__builtin_popcountll(m)>TQ)m&=~(1ULL<<g()%64); R(q,TQ)r->x[q]=1024*__builtin_ctzll(m)+g()%1024,m&=m-1; bad+=pw_mod(r); g.fill(B,blen(be)); R(i,blen(be))if(dropped(be,i))B[i]=0;
  if(!r->p)memset(B+B_PORT+128,0,128); tieall(r,B); fit(r,B); u8 d[64]; Sp s; s.add(r,sizeof*r); s.end(PAD(0,0),d); memcpy(r->item,d,32); if(n<2)bad+=!!check(r,B);}
 FILE*f=fopen(a[3],"wb"); fwrite(o,st,N,f); fclose(f); printf("stride %ld bad %d\n",st,bad); return bad;}
