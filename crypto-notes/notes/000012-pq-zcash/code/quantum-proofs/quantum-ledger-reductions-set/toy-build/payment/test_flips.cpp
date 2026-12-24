// test_flips.cpp file n seed: rows against the integer checker on one-bit flips of every field of witness, statement, ports; then one-bit flips of rows
// A case that the constraints accept and the checker refuses is always counted as wrong. The converse is counted as "stricter" for two kinds of flip:
// witness fields marked idle below, and nu or wr when witness and ports are left holding different copies. Any other disagreement is wrong.
#include "circuit.cpp"
#include "relation.h"
static void ld(const char*b,const char*x,void*p,size_t n){std::string s=std::string(b)+x; FILE*f=fopen(s.c_str(),"rb"); if(!f||fread(p,1,n+1,f)!=n)DIE("file %s",s.c_str()) fclose(f);}
static Stm s[2]; static Wit w[2]; static Ports p,q[2]; struct F{const char*n; u8*p; long bits; int idle;};
int main(int c,char**v){circ_init(mufile()); ld(v[1],".stm",s,sizeof*s);ld(v[1],".wit",w,sizeof*w);ld(v[1],".prt",q,sizeof*q); int N=atoi(v[2]); srand48(atoi(v[3])); if(rl::rel(s,w,q))DIE("rel") std::vector<F> L;
#define A(x,b,i) L.push_back({#x,(u8*)&(x),b?b:8*(long)sizeof(x),i});
 A(w->vk,0,0)A(w->uw,0,0)A(w->sig,0,0)A(w->sig,128,0)A(w->sig[2],896,0)A(w->sig[2130],384,0)A(w->k,0,0)A(w->nu,0,0)A(w->th,0,0)A(w->w,51,0)A(w->cap,56,0)A(w->cap,6,0)A(w->lmax,56,0)A(w->lmax,6,0)
#if RT==1
 A(w->ow,0,0)A(w->ke,0,0)A(q->tg,0,0)A(q->ce,0,0)A(q->ce[20+LD],192,0)A(q->ce[43+LD],64,0)A(q->ce[52+LD],64,0)A(q->ce[73+LD],64,0)A(q->ce[82+LD],128,0)
#else
 A(w->ow,0,0)A(w->rv,0,0)A(q->B[9],192,0)A(q->out,0,0)A(q->out[0].tv,0,0)A(q->out[1].tv,0,0)A(q->out[0].vx,0,0)A(q->out[1].vx,0,0)
#endif
A(w->vo[0],51,0)A(w->vo[1],51,0)
 for(int i=0;i<2;i++){Inp&n=w->in[i]; A(n.re,1,1)A(n.j,8,0)A(n.b,12,!n.re)A(n.v,51,0)A(n.dir,39,0)A(n.bl,0,0)A(n.nk,0,0)A(n.rcm,0,0)A(n.s,0,0)A(n.a0,0,0)A(n.wr,0,0)A(n.sib,0,0) for(int f:{0,(int)n.b-1,(int)n.b,(int)s->e-1,(int)s->e,KS-1})if(f>=0&&f<KS){Read&r=n.r[f]; int d=!n.re||f<n.b||f>=s->e; A(r.gap,2,d)A(r.dir,28,d)A(r.key,0,d)A(r.sib,0,d)}}
 A(s->p,1,0)A(s->l,32,0)A(s->l,6,0)A(s->fee,51,0)A(s->vpos,51,0)A(s->vneg,51,0)A(s->pid,248,0)A(s->m,0,0)A(s->a,0,0)A(s->idw,0,0)A(s->cm[0],BO,0)A(s->cm[1],BO,0)A(s->rt,0,0) if(s->e)A(s->R,512L*s->e,0) A(q->y0,0,0)A(q->y1,0,0)A(q->B,0,0)A(q->nu,0,0)A(q->wr,0,0)A(q->ct,0,0)
 long n=0,both=0,strict=0,wrong=0; for(auto&f:L)for(int r=0;r<N;r++){long b=lrand48()%f.bits; f.p[b/8]^=1<<b%8; fill(s,w,&p); for(Ports*x:{&p,q}){int a=!chk(s,x,0),e=!rl::rel(s,w,x); n++; if(x==&p&&a!=!chkq(s,x))wrong++,puts("chkq"); both+=a&&e; if(a!=e){if(e&&(f.idle||x==q&&(!strcmp(f.n,"w->nu")||!strcmp(f.n,"n.wr")||!strcmp(f.n,"q->nu")||!strcmp(f.n,"q->wr"))))strict++; else wrong++,printf("WRONG %s bit %ld rows %d rel %d\n",f.n,b,a,e);}} f.p[b/8]^=1<<b%8;}
 printf("%s: field flips %ld, both take %ld, rows stricter (idle data, stale copies of free ports) %ld, wrong %ld\n",v[1],n,both,strict,wrong);
 fill(s,w,&p); std::map<int,std::vector<u32>> ix; for(auto&x:CI.E)ix[GR(x.h,x.i,x.s)*64+x.a].push_back(x.e); for(auto&x:CI.O)for(int a=0;a<16;a++)ix[GR(x.h,x.i,x.s)*64+a].push_back(x.e); static u64 fr[128][26][64]; for(auto&x:FREE)if(x.first.h==12)for(int j=0;j<x.second[0].len;j++){int t=x.second[0].src+j; fr[x.first.s*32+x.first.i][t>>6][x.first.a]|=1ULL<<(t&63);}
 std::map<std::string,long> ok; long m=0; int cnt[256]; for(int r=0;r<N*4000;r++){int h=r%4?12:r&4?lrand48()%12:13+lrand48()%(BETA-13),a=lrand48()%64,i=lrand48()%32,k=lrand48()%4,cl=CI.cls[h][a]; if(CALL[cl][i]&&r%16)continue; int l=lrand48()%26,z=l==25&&r&32?62+(r>>6&1):l==25&&r&64?16:lrand48()%64; if(r%64==1&&CI.O.size()){auto&o=CI.O[lrand48()%CI.O.size()]; h=o.h,i=o.i,k=o.s,l=25,z=16,a&=31,cl=cC;} u64&x=RW[GR(h,i,k)][l][a]; x^=1ULL<<z; int bad=0; for(u32 e:ix[GR(h,i,k)*64+a])bad|=!!ev(e,0,0); if(!bad)bad=chk8(h,a&~7,cnt); x^=1ULL<<z; m++;
  if(!bad){int rd=0; auto t=[&](const Pat&P){for(auto&y:P)rd|=64*l+z>=y.src&&64*l+z<y.src+(y.mode==pBC?1:y.len);}; for(int j:LLc[cl])if(CI.L[j].i==i&&CI.L[j].s==k)t(CI.lp[CI.L[j].pat]); for(auto&e:CI.E)if(e.h==h&&e.a==a&&e.i==i&&e.s==k)t(CI.xp[e.pat]); for(auto&o:CI.O)rd|=o.h==h&&o.i==i&&o.s==k&&l==25&&z==16&&a<16; int an=0; for(int j:TL[cl][i][k])an|=CI.T[j].y==yAN&&l<16; int se=l==25&&z>61&&!k&&CALL[cl][i]&&cl>=cX;
   if(rd||CALL[cl][i]&&l<25||an&&h<13&&!(h==12&&fr[k*32+i][l][a]>>z&1))printf("PASSES class %d h %d a %d i %d s %d lane %d bit %d\n",cl,h,a,i,k,l,z),ok["READ"]++; else ok[an?"idle AND input":se?"selector, unread or equal words":"unread"]++;}}
 printf("row flips %ld, taken:",m); for(auto&x:ok)printf(" %s %ld;",x.first.c_str(),x.second); puts("");}
