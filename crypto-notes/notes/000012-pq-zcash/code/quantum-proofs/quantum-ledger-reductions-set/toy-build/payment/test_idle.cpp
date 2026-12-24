// test_idle.cpp: idle free bits are read by no cross equation
#include "circuit.cpp"
int main(){circ_init(mufile()); int n=0; for(size_t k=0;k<FREE.size();k++)if(!strcmp(FRN[k],"idle")){Cell c=FREE[k].first; Piece q=FREE[k].second[0]; for(auto&e:CI.E)if(e.h==c.h&&e.a==c.a&&e.i==c.i&&e.s==c.s)for(auto&p:CI.xp[e.pat])n+=p.src<q.src+q.len&&q.src<p.src+(p.mode==pBC?1:p.len);} for(auto&e:CI.E)n+=e.h>12&&e.s; printf("idle ranges read by cross equations %d\n",n);
 n=0; for(auto*v:{&CI.lp,&CI.xp})for(auto&P:*v)for(auto&p:P)n+=p.src+(p.mode==pBC?1:p.len)>1600; for(auto&p:CI.P)n+=p.bit>=1600; printf("patterns that read the auxiliary lane %d; polynomials of the word %zu\n",n,CI.O.size()); std::vector<Cell> v;
#if RT==1
 v={St(21,0)};
#else
 for(int s=0;s<2;s++)for(int k:{0,1,2,3,7,8})v.push_back(wi(s,k));
#endif
 printf("In bits of seed calls not fixed by constants, pid or the port nu alone:"); for(Cell c:v){u64 m[26]={}; for(u32 e=0;e<CI.ne;e++){End&x=CI.E[e0[e]]; int ok=e1[e]==e0[e]+1&&o0[e]==o1[e]&&x.h==c.h&&x.a==c.a&&x.i==c.i&&x.s==c.s&&!x.byp; for(u32 k=r0[e];k<r1[e];k++)ok&=!CI.R[k].kind||CI.R[k].idx/2==(CI.R[k].kind==rPUB?uPID:RT==1?tNU:9999)/2; if(ok)for(auto&p:CI.xp[x.pat])for(int j=0;j<p.len&&p.mode==pCOPY;j++)m[p.src+j>>6]|=1ULL<<(p.src+j&63);} n=0; for(int l=0;l<25;l++)n+=__builtin_popcountl(~m[l])+1000*(l<4&&m[l]); printf(" %d",n);} puts("");}
