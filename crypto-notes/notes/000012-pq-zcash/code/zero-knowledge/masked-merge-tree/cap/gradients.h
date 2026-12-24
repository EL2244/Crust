// gradients.h: the prover's gradients for the switch rounds. Children of one batch are summed under their weights before anything is contracted.
#pragma once
#include "node_terms.h"
#include <memory>
// Round 6: weights by gate, at the parent's grid point
struct GateSink:CallSink{SE cell[2][64*GROUPS_TOP]; K w[2][64*GROUPS_TOP]; KV acc[2]; K more[2][8][64*GROUPS_TOP];
 void point(const Pull&p){for(int j=0;j<GROUPS_TOP;j++)for(int o=0;o<2;o++){K*x=w[o]+64*j; put(&p.LA,p.lb[4*j+3*o],64,x); for(int a=0;a<64;a++)sex(x[a],cell[o]+64*j+a);} k0(acc);k0(acc+1); memset(more,0,sizeof more);}
 void rate(int cl,int out,const KV*v){KV t; kse(v,cell[out]+cl,&t); ka(acc+out,&t);} void rest(int cl,int out,int k,const K*m,int n){for(int i=0;i<n;i++)more[out][k+i][cl]=kx(more[out][k+i][cl],m[i]);}
 void gates(K*g){for(int o=0;o<2;o++){K*d=g+72*!o,t[64]; kv2aos(acc+o,t); for(int i=0;i<64;i++)d[i]=kx(d[i],t[i]); for(int k=0;k<8;k++)d[64+k]=kx(d[64+k],dot(more[o][k],w[o],64*GROUPS_TOP));}}};
// Rounds 7 and 8: one weight for each call, at the public x4
struct CellSink:CallSink{KV tb; K t[8],in[2][64*GROUPS_TOP],more[2][8][64*GROUPS_TOP];
 void point(const Pull&p){tb=p.TB[0]; memcpy(t,p.tb+64,128); memset(in,0,sizeof in); memset(more,0,sizeof more);}
 void rate(int cl,int out,const KV*v){in[out][cl]=kx(in[out][cl],dotk(v,&tb,1));} void rest(int cl,int out,int k,const K*m,int n){for(int i=0;i<n;i++)more[out][k+i][cl]=kx(more[out][k+i][cl],m[i]);}
 void close(){for(int o=0;o<2;o++)for(int k=0;k<8;k++)axpy(in[o],more[o][k],64*GROUPS_TOP,t[k]);}};

static u8*ARENA; static size_t USED; static void*room(size_t n){if(!ARENA)ARENA=(u8*)big(2L<<30); void*p=ARENA+USED; USED+=n+63&~63; if(USED>2L<<30)abort(); return p;} // kept from proof to proof
template<class T> static T*zeroed(){return new(memset(room(sizeof(T)),0,sizeof(T))) T;}
struct Gradients{std::vector<Child> children; const Records*r; int batches;
 struct Parent{ContentSum*c=0; NodeSum*n=0; std::vector<const ContentTables*> contents; Pulled*pulled=0; std::vector<KV> cell; K theta;}; std::vector<Parent> parent; ContentTables*ct=0; BatchTables*bt=0;
 ~Gradients(){for(auto&p:parent)if(p.n)p.n->~NodeSum(); USED=0;}
 void begin(const std::vector<Child>&c,const Records&rec,int n){children=c; r=&rec; batches=n;}
 std::vector<Vec> slow(int k,const std::vector<FoldPoint>&p){std::vector<Vec> g; for(int b=0;b<batches;b++)g.push_back(slow_gradient(p[b],k,children,b,*r)); return g;}
 void sums(){parent.resize(batches); ct=(ContentTables*)room(sizeof*ct*r->content.size()); bt=(BatchTables*)room(sizeof*bt*batches); std::map<std::pair<int,int>,K> listing; int n=0;
  for(auto&c:children){auto&p=parent[c.parent]; if(c.content){if(!p.c)p.c=zeroed<ContentSum>(); add_content(*p.c,ct[n],c.content,c.theta); p.contents.push_back(ct+n++);}else{if(!p.n)p.n=zeroed<NodeSum>(); add_values(*p.n,c.values,c.theta); K&t=listing[{c.batch,c.parent}]; t=kx(t,c.theta);}}
  int done=-1; for(auto&[k,th]:listing){if(k.first!=done)batch_tables(bt[done=k.first],&r->batch[k.first]); add_listing(*parent[k.second].n,bt[done],th);}}
 template<class E> void terms(E&e,Parent&p){if(p.c)e.kind(CONTENT->get(NODE->G,p.contents[0]->r),content_strings()),content_terms(e,*p.c),after(e,p,0); if(p.n)e.kind(NODE->get(NODE->G,p.n->listed[0].t->r),node_strings()),node_terms(e,*p.n),after(e,p,1);}
 void after(Push&e,Parent&,int){e.flush();}
 void after(Pull&e,Parent&p,int node){if(node)return; QT&T=*CONTENT; auto&z=T.z; static Columns col; col.at(e); static KV uz[112],uy[12],uv[2],ur[4][2]; static K g[1024]; int o=4*T.pf; memset(&e.u[6][o+T.nz],0,16*160); load(&e.u[6][o],64*110,uz); memset(g,0,sizeof g); sum8(&e.u[1][o],T.s.md,g); load(g,768,uy);
  memset(g,0,sizeof g); sum8(&e.u[S_APPROVAL+2][16],z.A,g); load(g,128,uv); for(int k=0;k<4;k++){memset(g,0,2048); for(int i=0;i<=z.d;i++)for(int j=8*k;j<8*k+8&&j<z.eta;j++)g[i]=kx(g[i],sm(tau(2*(j&7)),e.u[S_APPROVAL+1][16+z.eta*i+j])); load(g,128,ur[k]);}
  K F[6][64]={}; for(auto*t:p.contents){K f[64],a[64]; col.pull(*t,f,a); auto add=[&](int k,int q,K v){F[k][q]=kx(F[k][q],sm(t->theta,v));};
   for(int q=0;q<COLS;q++){int x=t->r->pos[q]; add(0,q,kx(kx(sm(f[q],e.la[q]),evaluate(uz,112,x)),sm(kb16(t->be[q],t->m[q]),evaluate(uy,12,x))));}
   for(int q=0;q<ACOLS;q++){int x=t->r->ar.pos[q]+32; add(1,q,kx(sm(a[q],e.la[q]),evaluate(uv,2,x))); for(int k=0;k<4;k++)add(2+k,q,evaluate(ur[k],2,x));}}
  e.each_q(F[0],0); e.each_q(F[1],S_(sLA+12)); for(int k=0;k<4;k++)e.each_q(F[2+k],S_(sLA+8+k));}
 // weights of the rounds of the permutation on the 72 symbols, and the constant of the selectors
 static void rounds(const Push&e,K(*u)[128],K&y){const C2*c=e.c; for(int k=0;k<3;k++)for(int p=0;p<128;p++)u[k][p]=p<68?sm(sm(e.theta,SC(c,sUJ+13*k+p/8)),tau(2*(p&7))):p<72?sm(e.theta,SC(c,sUJ+13*k+p-59)):K0;
  K us=K0; for(int s=0;s<4;s++)us=kx(us,kg(SC(c,sUS+s),1<<s)); y=kx(e.y,sm(sm(e.theta,us),sm(sum(&e.x[1][1],GROUPS_TOP),hs(&c->wa))));}
 Vec one(int k,Parent&p,const FoldPoint&at){static Pull pull; static Push push; int L=LENGTH[k],cb=CONTENT->cb,nb=cb+CONTENT->ab; Vec g(256); if(!p.c&&!p.n)return g.resize(L),g;
  if(k<3){if(!k)p.pulled=zeroed<Pulled>(),pull.point(at,p.pulled),terms(pull,p); g=p.pulled->gradient(k,at); if(k==2)p.pulled->~Pulled(); return g;}
  pull.point(at,0); K u[3][128],y,lq[64],cv=SC(&at.coins,sLA+12); static K col[1152]; kv2aos(&at.coins.lq,lq); auto chained=[&](int b){return b&&b!=cb;};
  if(k==3){for(auto*t:p.contents)push_content(*p.c,*t,lq,pull.la); if(p.n)push_listings(*p.n,lq); static GateSink S; S.point(pull); push.point(at,&S); terms(push,p); K G[256]={}; S.gates(G); rounds(push,u,y); K w=dotk(&at.coins.wa,&at.la,1);
   for(int e=0;e<3;e++)for(int o=0;o<2;o++){K s=K0; for(int j=0;j<GROUPS_TOP;j++)s=kx(s,sm(push.x[1][1+j],pull.lb[4*j+e+o])); axpy(G+72*o,u[e],72,sm(s,w));}
   if(p.c){column_places(*p.c,cv,col); for(int b=0;b<nb;b++){axpy(G+72,col+68*b,68,pull.lb[4*b]); if(chained(b))axpy(G,col+68*b,68,pull.lb[4*b-1]);}}
   axpy(G,push.gate,P1_,pull.wide); G[P1_]=sm(y,sm(pull.la[0],pull.lb[0])); G[PU_]=push.theta; for(int i=0;i<L;i++)g[i]=G[L-1-i];}
  K t72=pull.tp[NODE->ms-1-72];
  if(k==4){static CellSink S; S.point(pull); push.point(at,&S); terms(push,p); S.close(); rounds(push,u,y); p.cell.assign(L,KV()); p.theta=push.theta; K d[3]; for(int e=0;e<3;e++)d[e]=dot(u[e],pull.tb,72);
   for(int j=0;j<GROUPS_TOP;j++){KV*c=&p.cell[4*j],t; aos2kv(S.in[0]+64*j,c); aos2kv(S.in[1]+64*j,&t); kms(&t,t72,c+3); for(int e=0;e<3;e++){K x=sm(d[e],push.x[1][1+j]); t=scaled(at.coins.wa,x); ka(c+e+1,&t); t=scaled(at.coins.wa,sm(x,t72)); ka(c+e,&t);}}
   kset(&p.cell[0],0,kx(kget(&p.cell[0],0),sm(y,pull.tp[P1_]))); kset(&p.cell[NODE->gps],0,dot(push.gate,pull.tp,P1_)); for(int b=0;b<L;b++)g[b]=kx(p.theta,dotk(&p.cell[b],&at.la,1));
   if(p.c){column_places(*p.c,cv,col); for(int b=0;b<nb;b++){K x=dot(col+68*b,pull.tb,68); g[4*b]=kx(g[4*b],x); if(chained(b))g[4*b-1]=kx(g[4*b-1],sm(x,t72));}}}
  if(k==5){static SE e[192]; static Columns c; static K seen; if(!kz(kx(seen,pull.lb[0]))){seen=pull.lb[0]; c.at(pull); for(int b=0;b<LENGTH[4];b++)sex(pull.lb[b],e+b);} KV t; dots(p.cell[0].p,16,e,1,LENGTH[4],t.p); kv2aos(&t,&g[0]); K F[2][64]={};
   for(auto*x:p.contents){K f[64],a[64]; c.pull(*x,f,a); axpy(F[0],f,COLS,x->theta); axpy(F[1],a,ACOLS,x->theta);} for(int a=0;a<64;a++)g[a]=kx(kx(g[a],p.theta),sm(lq[a],kx(F[0][a],sm(cv,F[1][a]))));}
  g.resize(L); return g;}
 std::vector<Vec> fast(int k,const std::vector<FoldPoint>&p){if(!k)sums(); std::vector<Vec> g; for(int b=0;b<batches;b++)g.push_back(one(k,parent[b],p[b])); return g;}};
