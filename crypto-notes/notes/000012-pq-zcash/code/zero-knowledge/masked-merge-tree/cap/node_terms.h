// node_terms.h: the slot of a batch node (NT::weights of the node engine), as terms summed over the children of one batch
#pragma once
#include "content_terms.h"
enum{NCOLS=32};
struct BatchTables{KV ob[NCOLS][16]; const Nd*r;};                       // the multipliers at the opened points
struct NodeSum{K theta,x1[320],la[64],a1[64],x2[640],pw[512],x3[64],xt[1664],uv[1664],nvx[SLOTS][64],omega,root[ROUNDS][PATH+1][64],depth[ROUNDS][PATH+1],one[64*GROUPS_TOP],top[NCOLS][64]; KV hint[16][28],om[128];
 struct Listing{const BatchTables*t; K theta;}; std::vector<Listing> listed; Vec packs;};
static void batch_tables(BatchTables&t,const Nd*r){evalq(*NODE,r,0); t.r=r; for(int q=0;q<NCOLS;q++)memcpy((void*)t.ob[q],OB[q],sizeof t.ob[q]); if(NODE->t!=NCOLS||NODE->nb!=16||NODE->lm!=1||NODE->ps!=2)abort();}
static void add_values(NodeSum&s,const Values&v,K th){NT&T=*NODE; Lay*L=T.get(T.G,0); s.omega=kx(s.omega,sm(th,v.omega)); for(int c=0;c<SLOTS;c++){KV x; u16 h[32]; K g[64]; xq(c,&x,h); kv2aos(&x,g); axpy(s.nvx[c],g,4*SLOTS-3,sm(th,v.nv[c]));}
 for(int i=0;i<ROUNDS;i++)for(int e=0;e<PATH;e++){K&d=s.one[L->m[T.pcl(i,e)]]; d=kx(d,IF(position_bit(v,e),th));}}
static void add_listing(NodeSum&s,const BatchTables&t,K th){NT&T=*NODE; const Nd*r=t.r; s.listed.push_back({&t,th}); s.theta=kx(s.theta,th); static KV X[32]; static K g[2048]; auto acc=[&](K*o,const KV*x,int n){for(int i=0;i<n;i+=64)kv2aos(x+i/64,g+i); axpy(o,g,n,th);};
 xall(r->r1,5,X); acc(s.x1,X,316); acc(s.la,&r->LA,64); acc(s.a1,&r->a1,64); xall(r->r2,10,X); acc(s.x2,X,T.N2); pws(r->t,8,X); acc(s.pw,X,2*T.ms-1); xall(r->r3,1,X); acc(s.x3,X,4*SLOTS-3); xall(r->th[0],26,X); acc(s.xt,X,KK);
 uvx(r,1); acc(s.uv,r->Uv[0],KK); for(int e=0;e<25;e++)X[e]=scaled(EP[e&1],r->u13[e/2]); k0(X+25); kset(X+25,20,sm(r->u13[12],tau(8))); static K packs[1664]; for(int e=0;e<26;e++)kv2aos(X+e,packs+64*e);
 static_assert(sizeof s.root[0][0]==1024,""); for(int i=0;i<ROUNDS;i++)add_symbols(s.root[i][r->pd[i]],r->d[i],32,th),s.depth[i][r->pd[i]]=kx(s.depth[i][r->pd[i]],th);
 Lay*L=T.get(T.G,r); for(int q=0;q<NCOLS;q++){for(int d=0;d<T.dep;d++)if(r->pos[q]>>d&1){K&o=s.one[L->m[d?T.cp+q*T.dep+d-1:q*T.cb+T.cb-1]]; o=kx(o,th);} K&o=s.top[q][r->pos[q]>>T.dep]; o=kx(o,th);} K&j=s.one[L->m[T.w[0].c0+T.w[0].B-1]]; j=kx(j,th);
 add_hints(s.hint,r->th,th); s.packs.resize(1664+64); axpy(&s.packs[0],packs,KK,th);}
static std::vector<String> node_strings(){std::vector<String> s; for(auto&w:NODE->w)s.push_back({w.c0,w.B,nex(w),0}); return s;}
static int tail_of_z(){return 64*NODE->za+NZ;} // the zero tail of z carries the weights of the symbols of g at the same places
template<class E> static void node_terms(E&e,NodeSum&s){NT&T=*NODE; const short*m=e.L->m; K th=s.theta; static K w[8192]; static u8 last[LX]; for(int q=0;q<NCOLS;q++)last[m[T.cp+(q+1)*T.dep-1]]=1; int f=SLOTS,lt=S_(sLT),lw=S_(sLW),N2=T.N2,ms=T.ms;
 auto la=[](int c,int k){return Mono{S_(sLA+5*c+k)};}; auto lq=[](int k){return Mono{S_(sLA+40+k)};}; auto bytes=[&](const V*v,int n){for(int i=0;i<n;i++)w[i]=kg(th,((const u8*)v)[i]); return w;}; e.frame(th,s.one,last);
 for(int q=0;q<NCOLS;q++){e.to_words(m[T.cp+(q+1)*T.dep-1],0,T.o0/2,64,32,s.top[q]); if(T.wc.L<128*T.cb)e.fix(m[(q+1)*T.cb-1],0,(T.wc.L&127)/2,64,th,0);}
 for(int i=0;i<ROUNDS;i++){for(int d=0;d<=PATH;d++)if(!kz(s.depth[i][d]))e.fix(m[T.pcl(i,d)],1,0,32,s.depth[i][d],s.root[i][d]); auto&x=T.w[i]; if(x.L<128*x.B)e.fix(m[x.c0+x.B-1],0,(x.L&127)/2,64,th,0);}
 e.fix(m[T.cw],0,16,64,th,0); e.fix(m[T.chd+3],0,HDL%128/2,64,th,0); e.fix(m[T.nc0-1],0,NZ&63,64,th,0); e.constant({S_(sOM)},s.omega); e.constant(lq(0),s.omega); e.word(2,8*(316*f+64),th,{S_(sOM)});
 for(int c=0;c<f;c++){e.words(2,8*316*c,316,s.x1,la(c,2)); e.word(2,8*(316*c+63),th,la(c,0)); e.words(3,8*N2*c,N2,s.x2,la(c,3)); e.words(3,8*N2*c,256,bytes(T.sg,256),la(c,2)); e.words(4,8*(2*ms-1)*c,2*ms-1,s.pw,la(c,4)); e.word(4,8*((2*ms-1)*c+ms-1),th,la(c,3)); e.words(5,0,4*f-3,s.nvx[c],la(c,4));}
 e.words(2,8*316*f,64,s.la,lq(1)); e.words(2,8*316*f,64,s.a1,lq(0)); e.words(3,8*N2*f,T.NQ,s.x2,lq(2)); e.words(3,8*N2*f,T.NQ,bytes(T.sq,T.NQ),lq(1)); e.gates(0,P1_,s.pw,{lw}); e.constant({lw},s.pw[P1_]);
 e.words(5,0,4*f-3,s.x3,{lw}); e.words(5,8*(4*f-3),2*f-1,s.x3,lq(3)); e.words(5,0,6*f-4,bytes(&T.sz_,6*f-4),lq(2)); e.words(6,0,KK,s.xt,{S_(sL4)}); e.words(6,0,KK,s.uv,{lw}); e.words(6,0,KK,&s.packs[0],lq(3));
 for(int l=0;l<25;l++)e.family(6,512*l,64,0,th,lt,UL_(l)); e.family(6,512*25,4,0,th,lt,UL_(25)); e.family(6,512*25+8*20,4,20,th,lt,UL_(25));
 for(int i=0;i<16;i++){for(int k=0;k<28;k++)kv2aos(s.hint[i]+k,w+64*k); e.symbols(7,64*T.za,1,1792,w,{lt,UL_(25),X_UZ+4+i});}
 if constexpr(E::pull){static K u[64*64]; static KV U[64]; auto&g=e.u[1],&z=e.u[7]; memset(u,0,sizeof u); for(int i=0;i<T.ng;i++)u[i]=kx(g[2*i],sm(g[2*i+1],tau(2))); for(int i=0;i<T.mu*NZ;i++)u[i]=kx(u[i],sm(z[T.zi(i)],tau(8)));
  for(int y=tail_of_z();y<64*T.za+1792;y++)u[y/2]=kx(u[y/2],y&1?sm(z[y],tau(2)):z[y]); load(u,64*64,U); KV c[16]; for(int b=0;b<T.cb;b++)c[b]=scaled(e.TB[0],e.column(b,b)); for(int i=0;i<64;i++)w[i]=i/4<T.cb-1?sm(e.column(i/4,i/4),e.tb[64+(i&3)]):K0; aos2kv(w,c+15);
  K F[64]={}; for(auto&l:s.listed)for(int q=0;q<NCOLS;q++)F[q]=kx(F[q],sm(l.theta,kx(evaluate(U,64,l.t->r->pos[q]),sm(e.la[q],dotk(l.t->ob[q],c,16))))); e.each_q(F,0);}
 else{for(int k=0;k<64;k++)kv2aos(s.om+k,w+64*k); static K v[4096]; e.symbols(1,0,2,T.ng,w,{}); for(int k=0;k<64;k++){KV t; muly<4>(s.om+k,&t); kv2aos(&t,v+64*k);} e.symbols(1,1,2,T.ng,v,{}); int y=tail_of_z(); e.symbols(7,y,2,12,w+y/2,{}); e.symbols(7,y+1,2,12,v+y/2,{});
  for(int k=0;k<64;k++){KV t; muly<16>(s.om+k,&t); kv2aos(&t,v+64*k);} auto&z=e.t[7]; for(int i=0;i<T.mu*NZ;i++)z[T.zi(i)]=kx(z[T.zi(i)],v[i]);
  for(int q=0;q<NCOLS;q++){KV c[16],t; memset((void*)c,0,sizeof c); for(auto&l:s.listed){SE x; sex(sm(l.theta,e.x[2][X_LQ+q]),&x); for(int b=0;b<16;b++)kse(l.t->ob[q]+b,&x,&t),ka(c+b,&t);} kv2aos(c+15,w); for(int b=0;b<T.cb;b++)e.S->vec(m[q*T.cb+b],0,c+b,b<T.cb-1?w+4*b:0);}}}
static void push_listings(NodeSum&s,const K*lq){static KV om[128]; for(auto&l:s.listed){K a[64]={}; for(int q=0;q<NCOLS;q++)a[q]=sm(l.theta,lq[q]); omega(*NODE,l.t->r,a,63,om); for(int k=0;k<63;k++)ka(s.om+k,om+k);}}
