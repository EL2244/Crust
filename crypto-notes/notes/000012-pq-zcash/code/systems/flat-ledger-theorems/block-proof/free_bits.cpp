// free_bits program file : counts the bits of the calls' inputs that the rows on formats and copies leave free, at the public words of the first record.
// Lemma S2.1 needs exactly the bits of the body, each read once. A row counts for call s if it is affine in the inputs of calls up to s and in earlier outputs.
#include "common.h"
#include "program.h"
#include <string>
static Prog G; static F P[1<<14]; static F kf(K k){return F{(u64)k,(u64)(k>>64)};}
struct Term{u32 w; F c;};
static int known(u32 i,F&v){Wire&w=G.w[i]; if(w.t==2)return v=P[w.k],1; if(w.t!=1||w.nl||w.np)return 0; v=kf(G.kc[w.k]); R(j,w.nx){F y; if(!known(G.X[w.x0+j],y))return 0; v^=y;} return 1;}
static int expand(u32 i,F c,std::vector<Term>&o){Wire&w=G.w[i]; if(w.t==0)return o.push_back({i,c}),1; if(w.t==2)return 1; if(w.t>2)return 0; int ok=1; R(j,w.nx)ok&=expand(G.X[w.x0+j],c,o); R(j,w.nl)ok&=expand(G.L[w.l0+j].w,pw_mul(c,kf(G.kc[G.L[w.l0+j].c])),o);
 R(j,w.np){PT p=G.P[w.p0+j]; F y; ok&=known(p.u,y)?expand(p.v,pw_mul(c,y),o):known(p.v,y)&&expand(p.u,pw_mul(c,y),o);} return ok;}
static long call(const u32*l,int n){long s=-1; R(i,n)if(l[i]!=NOL&&~l[i]&1)s=std::max(s,(long)l[i]/50); R(i,n)if(l[i]!=NOL&&l[i]&1&&l[i]/50>=s)return -1; return s;}
int main(int c,char**a){pw_init(); G.file(a[1],0); Rec*r=(Rec*)aligned_alloc(64,1<<21); FILE*f=fopen(a[2],"rb"); if(!f||!fread(r,sizeof*r,1,f)||r->beta!=G.beta)return 2; pw_pub(r,P);
 long n=blen(G.beta),at=G.rec-n&-8,once=0,fr=0,odd=0; std::vector<int> read(n+8),forced(50*G.ncall); for(auto&h:G.h)if(h.t==0&&h.a>=at)R(i,h.c)read[h.a-at+i]++; R(i,n)once+=read[i]==1;
 for(auto&x:G.fx)R(h,2){u32 l[3]={x.ln[2*h],x.ln[2*h+1],x.ln[4+h]}; if(*l==NOL)continue; if(call(l,3)!=*l/50||call(l+1,2)==*l/50||forced[*l]++)odd++;}      // a lane row fixes its first lane from earlier calls
 std::vector<std::vector<std::vector<Term>>> rows(G.ncall); f=fopen((std::string(a[1])+".fam").c_str(),"r"); char s[99];
 R(i,G.az.size()-1){fscanf(f,"%s",s); if(i<TQ||!strncmp(s,"check",5)||!strcmp(s,"glast")||!strcmp(s,"vxtop")||!strcmp(s,"y1zero"))continue;      // these test the body itself
  std::vector<Term> t; if(!expand(G.az[i],F{1,0},t))continue; std::vector<u32> l; for(auto&x:t)l.insert(l.end(),G.w[x.w].ln,G.w[x.w].ln+4); long k=call(l.data(),l.size()); if(k>=0)rows[k].push_back(t);}
 R(k,G.ncall){int m=rows[k].size(); std::vector<std::vector<u64>> B(128*m); R(l,25){u32 d=50*k+2*l; if(forced[d])continue; R(z,64){std::vector<u64> y(2*m); R(i,m)for(auto&t:rows[k][i])R(j,4)if(G.w[t.w].ln[j]==d){F e=pw_mul(t.c,kf(G.mp[128*G.w[t.w].map+64*(j/2)+z])); y[2*i]^=e[0]; y[2*i+1]^=e[1];}
    int kept=0; for(int i=0;i<2*m&&!kept;i++)while(y[i]){auto&b=B[64*i+__builtin_ctzll(y[i])]; if(b.empty()){b=y; kept=1; break;} R(j,2*m)y[j]^=b[j];} fr+=!kept;}}}
 printf("free bits of the calls' inputs %ld, bits of the body %ld; bytes read once %ld of %ld; lane rows out of order %ld\n",fr,8*n,once,n,odd); return fr!=8*n||once!=n||odd;}
