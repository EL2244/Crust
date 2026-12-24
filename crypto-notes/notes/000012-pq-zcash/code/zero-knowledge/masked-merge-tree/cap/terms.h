// terms.h: a slot's equations, written once as terms (monomial in x1, x2, x3) x (weights on places), and two ways to read them.
// Pull contracts each term with the parent's x4, x5, x6 and keeps it by monomial. Push multiplies out the monomials and hands the weights to a sink, call by call.
#pragma once
#include "folds.h"
#include "sumcheck.h"
struct Mono{int a=0,b=0,c=0;}; // entries of x1, x2, x3
enum{X_WA=1,X_UZ=65,X_LQ=129,ROW_COINS=13}; static int COIN_AT[900];
static int S_(int coin){if(!COIN_AT[sUC])for(size_t i=0;i<SCALARS.size();i++)COIN_AT[SCALARS[i]]=129+i; return COIN_AT[coin];}
static int UL_(int l){return 1+NODE->G+l;}
static int row_coin(int k){return k<9?sUC+k:sLX+k-9;} // sUC 4, sUM, sUL 4, sLX 4: the coins that go with wa[a] wg[j]
// A string of 16-bit symbols absorbed by consecutive calls: 68 a call, or the node's form (64 a call, then 4 a call)
struct String{int first,blocks,extra; bool wide; int symbols()const{return wide?68*blocks:64*blocks+4*extra;}};
static void sum8(const K*u,int n,K*o){for(int e=0;e<n;e+=8){KV x,t; K g[64]; aos2kv(u+8*e,&x); km(&x,&T8,&t); UN for(int p=0;p<16;p++){V y=t.p[p]; y=vx(y,_mm512_srli_epi64(y,32)); y=vx(y,_mm512_srli_epi64(y,16)); t.p[p]=vx(y,_mm512_srli_epi64(y,8));} kv2aos(&t,g); for(int i=0;i<8&&e+i<n;i++)o[e+i]=g[8*i];}}

// What Pull keeps for one batch
struct Pulled{struct T3{int a,b,block; KV v;}; struct T1{int block,b,c; KV v;}; struct T0{Mono m; K v;}; std::vector<T3> t3; std::vector<T1> t1; std::vector<T0> t0;
 K row[ROW_COINS][GROUPS_TOP][64]={},th[13],jv[GROUPS_TOP][3],y,theta=K0; KV la;
 Vec gradient(int k,const FoldPoint&p){Vec x[3]={vector_of(p,0),vector_of(p,1),vector_of(p,2)},g(LENGTH[k]+64); KV x3[3]={p.coins.wa,p.coins.uz,p.coins.lq},acc[3]={}; auto add=[&](int i,K v){g[i]=kx(g[i],v);};
  auto three=[&](int a,int b,int block,const KV&v){if(k==2){KV t; kms(&v,sm(x[0][a],x[1][b]),&t); ka(acc+block,&t);}else{K d=dotk(&v,x3+block,1); if(k)add(b,sm(d,x[0][a])); else add(a,sm(d,x[1][b]));}};
  for(auto&t:t3)three(t.a,t.b,t.block,t.v); for(int c=0;c<ROW_COINS;c++)for(int j=0;j<GROUPS_TOP;j++){KV v; aos2kv(row[c][j],&v); if(knz(&v))three(S_(row_coin(c)),1+j,0,v);}
  for(auto&t:t1){if(!k){KV u; kms(&t.v,sm(x[1][t.b],x[2][t.c]),&u); ka(acc+t.block,&u);}else{K d=dotk(&t.v,p.coins.UF+t.block,1); if(k==1)add(t.b,sm(d,x[2][t.c])); else add(t.c,sm(d,x[1][t.b]));}}
  for(auto&t:t0){int i[3]={t.m.a,t.m.b,t.m.c}; add(i[k],sm(t.v,sm(x[(k+1)%3][i[(k+1)%3]],x[(k+2)%3][i[(k+2)%3]])));}
  // rounds of the permutation: wa[a] wg[j] uj[e][i], and the constant of the selectors, wa[a] wg[j] us[s]
  K w=dotk(x3,&la,1),ws=hs(x3),J[3]={},u[3]={},sg=sum(&x[1][1],GROUPS_TOP),us=K0,ty=sm(theta,y); for(int e=0;e<3;e++){for(int j=0;j<GROUPS_TOP;j++)J[e]=kx(J[e],sm(x[1][1+j],jv[j][e])); for(int i=0;i<13;i++)u[e]=kx(u[e],sm(x[0][S_(sUJ+13*e+i)],th[i]));} for(int s=0;s<4;s++)us=kx(us,kg(x[0][S_(sUS+s)],1<<s));
  if(k==0){for(int e=0;e<3;e++){K c=sm(theta,sm(w,J[e])); for(int i=0;i<13;i++)add(S_(sUJ+13*e+i),sm(c,th[i]));} K c=sm(ty,sm(sg,ws)); for(int s=0;s<4;s++)add(S_(sUS+s),kg(c,1<<s));}
  if(k==1){K c=sm(ty,sm(us,ws)),tw=sm(theta,w); for(int j=0;j<GROUPS_TOP;j++)add(1+j,kx(c,sm(tw,kx(sm(u[0],jv[j][0]),kx(sm(u[1],jv[j][1]),sm(u[2],jv[j][2]))))));}
  if(k==2){KV t; kms(&la,sm(theta,kx(sm(u[0],J[0]),kx(sm(u[1],J[1]),sm(u[2],J[2])))),&t); ka(acc,&t); kb(sm(ty,sm(us,sg)),&t); ka(acc,&t);}
  K o[64]; for(int b=0;b<(k==2?3:k?0:2);b++){kv2aos(acc+b,o); for(int i=0;i<64;i++)add(1+64*b+i,o[i]);} add(0,theta); g.resize(LENGTH[k]); return g;}};

struct Pull{static constexpr bool pull=true; Pulled*o; Lay*L; K tb[128],tp[256],lb[192],lbt[192],la[64],mu[64*GROUPS_TOP+1],lo[64*GROUPS_TOP],p8[8],thm,wide; KV TB[2],LA; std::vector<Vec> u;
 void point(const FoldPoint&p,Pulled*out){o=out; Vec w=powers(p.t,NODE->ms); memset(tp,0,sizeof tp); for(int i=0;i<NODE->ms;i++)tp[i]=w[NODE->ms-1-i]; memset(tb,0,sizeof tb); memcpy(tb,tp+72,16*72); load(tb,128,TB); LA=p.la; kv2aos(&LA,la);
  for(int h=0;h<3;h++)kv2aos(p.lb+h,lb+64*h); put(p.lb,w[72],192,lbt); sum8(tb,8,p8); thm=K0; for(int i=0;i<4;i++)thm=kx(thm,sm(tb[64+i],tau(2*i))); wide=sm(la[0],lb[NODE->gps]); for(int j=0;j<GROUPS_TOP;j++)put(&LA,lbt[4*j+3],64,lo+64*j);
  if(!o)return; o->la=LA; o->y=sm(sm(la[0],lb[0]),tp[P1_]); for(int i=0;i<13;i++)o->th[i]=i<8?p8[i]:i==8?thm:tb[59+i]; for(int j=0;j<GROUPS_TOP;j++)for(int e=0;e<3;e++)o->jv[j][e]=kx(lbt[4*j+e],lb[4*j+e+1]);}
 void kind(Lay*l,const std::vector<String>&s){L=l; for(int j=0;j<GROUPS_TOP;j++){put(&LA,lb[4*j],64,mu+64*j); for(int a=0;a<64;a++)if(int p=L->prev[64*j+a];p>=0)mu[64*j+a]=kx(mu[64*j+a],lo[p]);}
  u.resize(s.size()); for(size_t i=0;i<s.size();i++){u[i].assign(s[i].symbols()+192,K0); for(int k=0;k<s[i].blocks;k++){K t[128]; put(TB,mu[L->m[s[i].first+k]],128,t); if(s[i].wide)memcpy(&u[i][68*k],t,16*68); else{memcpy(&u[i][64*k],t,1024); if(k<s[i].extra)memcpy(&u[i][64*s[i].blocks+4*k],t+64,64);}}}}
 K column(int k,bool chained){return kx(lb[4*k],chained?lbt[4*k-1]:K0);} // the weight of block k of a column, less la
 void scalar(Mono m,K v){o->t0.push_back({m,v});}
 void words(int s,int at,int n,const K*w,Mono m){static K t[2048]; sum8(&u[s][at],n,t); scalar(m,dot(t,w,n));}
 void word(int s,int at,K w,Mono m){words(s,at,1,&w,m);}
 void symbols(int s,int at,int step,int n,const K*w,Mono m){static K t[2048]; for(int i=0;i<n;i++)t[i]=u[s][at+step*i]; scalar(m,dot(t,w,n));}
 void family(int s,int at,int n,int z0,K w,int a,int b){K t[128]={}; sum8(&u[s][at],n,t+z0); o->t3.push_back({a,b,1,scaled(planes(t),w)});} // word i takes uz[z0 + i]
 void constant(Mono m,K v){scalar(m,sm(v,o->y));}
 void gates(int first,int n,const K*w,Mono m){scalar(m,sm(wide,dot(w,tp+first,n)));}
 void fix(int cl,int out,int p0,int p1,K theta,const K*value){KV v=scaled(TB[0],sm(theta,out?lo[cl]:mu[cl])); if(value){KV t=scaled(planes(value),o->y); ka(&v,&t);} o->t1.push_back({out,1+(cl>>6),X_WA+(cl&63),masked(v,(p1>63?~0ULL:(1ULL<<p1)-1)>>p0<<p0)});}
 void row(int c,int cl,K v){K&d=o->row[c][cl>>6][cl&63]; d=kx(d,v);}
 void mid(int cl,int p,K theta,K value){K t=K0; for(int i=p;i<4;i++)t=kx(t,sm(tb[64+i],tau(2*i))); row(4,cl,kx(sm(sm(t,theta),mu[cl]),sm(value,o->y)));}
 void half(int from,int cl,int out,K theta,int coin){K w=sm(theta,out?lo[cl]:mu[cl]); for(int k=0;k<4;k++)row(coin==sUL?5+k:9+k,from,sm(w,p8[k]));} // the first half of cl, under the weight of call from
 void to_words(int from,int s,int at,int n,int step,const K*theta){K t[4][64]={},g[64*4]; for(int i=0;i<n;i++)if(!kz(theta[i])){sum8(&u[s][at+step*i],4,g); for(int k=0;k<4;k++)t[k][0]=kx(t[k][0],sm(theta[i],g[k]));} for(int k=0;k<4;k++)row(5+k,from,t[k][0]);}
 void by_column(const K*w,int first,int blocks,int n,int a,const K*f){K d=K0; for(int k=0;k<blocks;k++)d=kx(d,sm(column(first+k,k),dot(w+68*k,tb,68))); KV x=scaled(LA,d),y=planes(f,n),z; km(&x,&y,&z); o->t3.push_back({a,0,2,z});} // the same weights on each column q, times lq[q] f[q]
 void each_q(const K*f,int a){o->t3.push_back({a,0,2,planes(f)});}
 // capacity, fixed lanes and links of all calls; one[cl]: the weight of the children that link cl to the second half
 void frame(K theta,const K*one,const u8*skip){o->theta=kx(o->theta,theta); K c[ROW_COINS]; for(int k=0;k<4;k++)c[k]=sm(theta,tb[68+k]); c[4]=sm(theta,thm); K yc[20]; for(int k=0;k<20;k++)yc[k]=sm(sm(theta,o->y),k64(MIDC[k]));
  for(int j=0;j<GROUPS_TOP;j++){K a[64],b[64],d[64],t[64]; KV M,x,y,z; aos2kv(mu+64*j,&M); for(int k=0;k<5;k++){put(&M,c[k],64,t); for(int i=0;i<64;i++){int f=L->mf[64*j+i]; if(k<4||f)row(k,64*j+i,k<4?t[i]:kx(t[i],yc[f]));}}
   bool any=0; for(int i=0;i<64;i++){int cl=64*j+i,e=L->dst[cl]; bool on=e>=0; any|=on; a[i]=on?lo[cl]:K0; b[i]=on&&!skip[cl]?mu[e]:K0; d[i]=on?one[cl]:K0;} if(!any)continue;
   aos2kv(a,&x); aos2kv(b,&y); aos2kv(d,&z); ka(&x,&y); M=scaled(x,theta); km(&y,&z,&x); for(int k=0;k<4;k++){y=scaled(M,p8[k]); z=scaled(x,kx(p8[k],p8[4+k])); ka(&y,&z); kv2aos(&y,t); for(int i=0;i<64;i++)row(5+k,64*j+i,t[i]);}}}};

struct Push{static constexpr bool pull=false; CallSink*S; Lay*L; Vec x[3]; const C2*c; std::vector<String> str; std::vector<Vec> t; K y,gate[256],theta; KV ul;
 void point(const FoldPoint&p,CallSink*s){S=s; c=&p.coins; for(int k=0;k<3;k++)x[k]=vector_of(p,k); y=theta=K0; memset(gate,0,sizeof gate); K a[64]; for(int i=0;i<64;i++)a[i]=SC(c,sUL+(i>>3&3)); KV v; aos2kv(a,&v); km(&v,&T8,&ul);}
 void kind(Lay*l,const std::vector<String>&s){L=S->L=l; S->c=c; str=s; t.resize(s.size()); for(size_t i=0;i<s.size();i++)t[i].assign(s[i].symbols()+640,K0);}
 K value(Mono m){return sm(x[0][m.a],sm(x[1][m.b],x[2][m.c]));} K rho(int cl){return sm(x[1][1+(cl>>6)],x[2][X_WA+(cl&63)]);}
 void add(int s,int at,const KV&v){KV a; aos2kv(&t[s][at],&a); ka(&a,&v); kv2aos(&a,&t[s][at]);}
 void words(int s,int at,int n,const K*w,Mono m){SE e; sex(value(m),&e); for(int i=0;i<n;i+=64){KV a=planes(w+i,n-i),b,d; kse(&a,&e,&b); for(int j=0;j<64&&i+j<n;j+=8){kpz(&b,~0ULL,I8+_mm512_set1_epi8(j),&a); km(&a,&T8,&d); add(s,at+8*(i+j),d);}}}
 void word(int s,int at,K w,Mono m){w=sm(w,value(m)); for(int i=0;i<8;i++)t[s][at+i]=kx(t[s][at+i],sm(w,tau(2*i)));}
 void symbols(int s,int at,int step,int n,const K*w,Mono m){static K g[8192]; K v=value(m); for(int i=0;i<n;i+=64){KV a=planes(w+i,n-i); put(&a,v,64,g+i);} for(int i=0;i<n;i++)t[s][at+step*i]=kx(t[s][at+step*i],g[i]);}
 void family(int s,int at,int n,int z0,K w,int a,int b){K g[64]; put(&c->uz,w,64,g); words(s,at,n,g+z0,{a,b,0});}
 void constant(Mono m,K v){y=kx(y,sm(v,value(m)));}
 void gates(int first,int n,const K*w,Mono m){K v=value(m); for(int i=0;i<n;i++)gate[first+i]=kx(gate[first+i],sm(v,w[i]));}
 void fix(int cl,int out,int p0,int p1,K theta,const K*val){K r=rho(cl); KV w=masked(c->UF[out],(p1>63?~0ULL:(1ULL<<p1)-1)>>p0<<p0),v=scaled(w,sm(r,theta)); S->vec(cl,out,&v,0); if(val){v=planes(val); y=kx(y,sm(r,dotk(&w,&v,1)));}}
 void mid(int cl,int p,K theta,K val){K a=sm(rho(cl),SC(c,sUM)),b=sm(a,theta),m[4]; for(int i=0;i<4;i++)m[i]=i<p?K0:sm(b,tau(2*i)); S->vec(cl,0,0,m); y=kx(y,sm(a,val));}
 void half(int from,int cl,int out,K theta,int coin){S->hv(cl,out,0,sm(theta,rho(from)),coin);}
 void to_words(int from,int s,int at,int n,int step,const K*theta){K r=rho(from); for(int i=0;i<n;i++)if(!kz(theta[i])){KV v=masked(scaled(ul,sm(r,theta[i])),0xffffffffULL); add(s,at+step*i,v);}}
 void by_column(const K*w,int first,int blocks,int n,int a,const K*f){KV b[4]; K m[64]={}; for(int k=0;k<blocks;k++)b[k]=planes(w+68*k),memcpy(m+4*k,w+68*k+64,64); KV md=planes(m);
  for(int q=0;q<n;q++){SE e; sex(sm(f[q],sm(x[0][a],x[2][X_LQ+q])),&e); KV v; kse(&md,&e,&v); kv2aos(&v,m); for(int k=0;k<blocks;k++)kse(b+k,&e,&v),S->vec(64*(first+k)+q,0,&v,m+4*k);}}
 void frame(K th,const K*one,const u8*skip){theta=kx(theta,th); K cc[8],yc[20]={}; for(int k=0;k<8;k++)cc[k]=sm(th,k<4?sm(SC(c,sUM),tau(2*k)):SC(c,sUC+k-4));
  for(int j=0;j<GROUPS_TOP;j++){KV r=scaled(c->wa,x[1][1+j]); K a[8][64],g[64]; kv2aos(&r,g); for(int k=0;k<8;k++)put(&r,cc[k],64,a[k]);
   for(int i=0;i<64;i++){int cl=64*j+i,p=L->prev[cl],f=L->mf[cl],k0=f?0:4,e=L->dst[cl]; K m[8]; for(int k=0;k<8;k++)m[k]=a[k][i]; S->rest(cl,0,k0,m+k0,8-k0); if(p>=0)S->rest(p,1,k0,m+k0,8-k0); yc[f]=kx(yc[f],g[i]); if(e<0)continue;
    KV v=scaled(ul,sm(g[i],th)),w=masked(v,0xffffffffULL); S->rate(cl,1,&w); if(skip[cl])continue; if(!kz(one[cl])){v=kz(kx(one[cl],th))?v:scaled(ul,sm(g[i],one[cl])); ka(&w,&v);} S->vec(e,0,&w,0);}}
  for(int k=2;k<20;k++)y=kx(y,sm(sm(yc[k],th),sm(SC(c,sUM),k64(MIDC[k]))));}
 void flush(){for(size_t i=0;i<str.size();i++)for(int k=0;k<str[i].blocks;k++){auto&s=str[i]; KV v; aos2kv(&t[i][(s.wide?68:64)*k],&v); S->vec(L->m[s.first+k],0,&v,s.wide?&t[i][68*k+64]:k<s.extra?&t[i][64*s.blocks+4*k]:0);}}};
