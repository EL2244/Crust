// g++ -O2 -std=c++17 -o named_tower named_tower.cpp ; ./named_tower CONFIG RUNS (0-3 towers, 4 deferred products, 5 hiding ranks)
// Interactive toy of the named-response protocol. char 2, tensor basis, K=B, F=GF(|B|^c). Levels 0,1 named, level 2 clear.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef vector<u> P; typedef vector<P> M; typedef double D_;
int MB,C; u QF,QB; P EX,LG,Bel,BE; mt19937_64 rg(1);
u mul(u a,u b){return a&&b?EX[LG[a]+LG[b]]:0;} u inv(u a){return EX[QF-1-LG[a]];} u fr(u a){return a?EX[(unsigned long)LG[a]*QB%(QF-1)]:0;}
u tr(u a){u s=0;for(int i=0;i<C;i++)s^=a,a=fr(a);return s;} u rB(){return Bel[rg()%QB];} u rF(){return rg()%QF;} u rGen(){for(;;){u x=rF();if(fr(x)!=x)return x;}}
M XB; void trim(P&a){while(a.size()&&!a.back())a.pop_back();}
P pm(const P&a,const P&b){if(a.empty()||b.empty())return{};P r(a.size()+b.size()-1);for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)r[i+j]^=mul(a[i],b[j]);return r;}
void pa(P&a,const P&b,u c=1){if(a.size()<b.size())a.resize(b.size());for(size_t i=0;i<b.size();i++)a[i]^=mul(c,b[i]);}
u pe(const P&a,u x){u s=0;for(size_t i=a.size();i--;)s=mul(s,x)^a[i];return s;}
P pdiv(P&a,P b){trim(a);trim(b);P q(a.size()>=b.size()?a.size()-b.size()+1:0);u il=inv(b.back());for(int i=q.size();i--;){u c=mul(a[i+b.size()-1],il);q[i]=c;if(c)for(size_t j=0;j<b.size();j++)a[i+j]^=mul(c,b[j]);}trim(a);return q;}
void init(int mb,int c){MB=mb;C=c;int m=mb*c;QF=1u<<m;QB=1u<<mb;u po=m==16?0x1100B:m==21?0x200005:0x11D;EX.assign(2*QF,0);LG.assign(QF,0);u x=1;for(u i=0;i<QF-1;i++){EX[i]=EX[i+QF-1]=x;LG[x]=i;x<<=1;if(x&QF)x^=po;}assert(x==1);Bel={0};for(u i=0;i<QB-1;i++)Bel.push_back(EX[i*((QF-1)/(QB-1))]);BE={};for(int i=0;i<c;i++)BE.push_back(EX[i]);
 XB={{1}};P s={0,1};for(int b=0;b<7;b++){for(int i=0;i<1<<b;i++)XB.push_back(pm(XB[i],s));P t=pm(s,s);pa(t,s);s=t;}}
P evb(u x,int n){P o(n);o[0]=1;for(int h=1;h<n;h*=2){for(int i=0;i<h&&h+i<n;i++)o[h+i]=mul(o[i],x);x=mul(x,x)^x;}return o;}
P mono(const u*a,int n){P r;for(int i=0;i<n;i++)if(a[i])pa(r,XB[i],a[i]);return r;}
P cells(P p,int n,bool cut=0){trim(p);P o(max<int>(n,p.size()));for(int i=p.size();i--;)if(p[i]){u c=o[i]=p[i];pa(p,XB[i],c);}if(!cut)assert((int)o.size()==n);o.resize(n);return o;}
u dot(const u*a,const u*b,int n){u s=0;for(int i=0;i<n;i++)s^=mul(a[i],b[i]);return s;}
// rows (coefs|rhs); returns false if inconsistent; ker: one kernel vector if asked
bool solve(M A,int n,P&x,P*ker=0){vector<int>pv;int r=0;for(int c=0;c<n;c++){int p=r;while(p<(int)A.size()&&!A[p][c])p++;if(p==(int)A.size()){if(ker&&ker->empty()){ker->assign(n,0);(*ker)[c]=1;for(int i=0;i<r;i++)(*ker)[pv[i]]=A[i][c];}continue;}swap(A[p],A[r]);u iv=inv(A[r][c]);for(auto&v:A[r])v=mul(v,iv);for(int i=0;i<(int)A.size();i++)if(i!=r&&A[i][c]){u f=A[i][c];for(int j=c;j<=n;j++)A[i][j]^=mul(f,A[r][j]);}pv.push_back(c);r++;}
 for(int i=r;i<(int)A.size();i++)if(A[i][n])return 0;x.assign(n,0);for(int i=0;i<r;i++)x[pv[i]]=A[i][n];return 1;}
void addF(M&A,const P&row){for(u b:BE){P o;for(u v:row)o.push_back(tr(mul(b,v)));A.push_back(o);}}
P interp(const P&xs,const P&ys){P Z={1};for(u x:xs)Z=pm(Z,{x,1});P r;for(size_t i=0;i<xs.size();i++)if(ys[i]){P a=Z,q=pdiv(a,{xs[i],1});pa(r,q,mul(ys[i],inv(pe(q,xs[i]))));}return r;}
P eqv(const P&r){P o={1};for(u x:r){int h=o.size();o.resize(2*h);for(int i=0;i<h;i++)o[h+i]=mul(o[i],x),o[i]^=o[h+i];}return o;}
int lg(int x){int l=0;while(1<<l<x)l++;return l;} D_ lc(D_ n,D_ k){return(lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2.);}
struct Eq{P w;u v;};
struct Lv{int w,k,n,e,r,A,s,mu,tau,d,tp,t,prod=0,N,k2,Th,H,Np,kp; P D; M U,Hm,Uz,Mu; vector<M> z; P xi,y,yp,yr,yl,wb,h,g,g2,V2; u vb,ze;
 // prover's reading: numerators, denominator, block of points that fit
 M Pn; P Dn; vector<int> blk;
 void set(int pad=0){N=k+e-1;k2=k+(C-1)*mu;Th=max(A,k2+r)-1;H=k/mu;Np=N+pad;kp=k2+pad;D.assign(Bel.begin(),Bel.begin()+n);}
 int out(){return s*Np+kp;}
 void read(const P&T){Pn.clear();for(int i=0;i<w;i++)Pn.push_back(mono(&T[i*k],k));Dn={1};}
 void put(int lo,int hi){U.resize(w,P(n));blk.clear();for(int x=lo;x<hi;x++){blk.push_back(x);u iv=inv(pe(Dn,D[x]));for(int i=0;i<w;i++)U[i][x]=mul(pe(Pn[i],D[x]),iv);}}
 void pole(u x0,int inf){for(int i=0;i<w;i++){if(inf)pa(Pn[i],XB[k],i?rB():1);else{Pn[i]=pm(Pn[i],{x0,1});pa(Pn[i],{i?rB():1});}}if(!inf)Dn={x0,1};}
 bool alive(int a,P&q){P s_;for(int i=0;i<w;i++)pa(s_,pm(z[a][i],Pn[i]));q=pdiv(s_,Dn);trim(q);return s_.empty()&&(int)q.size()<=N;}
 void drawz(int force){z.assign(s,M(w));P q;for(int a=0;a<s;a++)do{if(prod){int w2=(w+1)/2;M a1(2),a2(w2);for(auto&p:a1)for(int j=0;j<=r;j++)p.push_back(rB());for(auto&p:a2)for(int j=0;j<=r;j++)p.push_back(rB());for(int i=0;i<w;i++)z[a][i]=pm(a1[i%2],a2[i/2]);}else for(int i=0;i<w;i++){z[a][i].assign(e,0);for(auto&v:z[a][i])v=rB();}}while(force&&!alive(a,q));
  Uz.assign(s,P(n));for(int a=0;a<s;a++)for(int x=0;x<n;x++)for(int i=0;i<w;i++)Uz[a][x]^=mul(pe(z[a][i],D[x]),U[i][x]);}
 void drawu(const P*kill=0){int L=s*Np,np=L+tau-1;assert(np<=(int)QB);Hm.assign(tau,P(L));if(!tau)return;M uu(d,P(np));for(auto&p:uu)for(auto&v:p)v=rB();M E;for(int x=0;x<np;x++)E.push_back(evb(Bel[x],max(L,tau)));
  if(kill){M A_;P kv(np);for(int j=0;j<tau;j++){P row(np+1);for(int x=0;x<np;x++){P tmp=*kill;for(int i=0;i<d;i++){u v=mul(E[x][j],dot(&tmp[0],&E[x][0],L));if(!i)row[x]=v;row[np]^=mul(v,uu[i][x]);for(int c=0;c<L;c++)tmp[c]=mul(tmp[c],Bel[c]);}}A_.push_back(row);}P sol;bool ok=solve(A_,np,sol);assert(ok);for(int x=0;x<np;x++)uu[0][x]^=sol[x];}
  for(int x=0;x<np;x++)for(int c=0;c<L;c++){u m=0;for(int i=d;i--;)m=mul(m,Bel[c])^uu[i][x];m=mul(m,E[x][c]);if(m)for(int j=0;j<tau;j++)Hm[j][c]^=mul(m,E[x][j]);}}
 P resp(){P o;for(int a=0;a<s;a++){P q;if(!alive(a,q)){P xs,ys;for(int i=0;i<N;i++)xs.push_back(D[blk[i]]),ys.push_back(Uz[a][blk[i]]);q=interp(xs,ys);}P c=cells(q,Np);o.insert(o.end(),c.begin(),c.end());}return o;}
 P name(const P&G){P o;for(auto&h_:Hm)o.push_back(dot(&h_[0],&G[0],s*Np));return o;}
 void drawxi(){xi.clear();for(int i=0;i<tp;i++)xi.push_back(rF());} P name2(const P&G){P o;for(u x:xi){P E=evb(x,s*Np);o.push_back(dot(&E[0],&G[0],s*Np));}return o;}
 P table(){P T;for(int i=0;i<w;i++){P a=Pn[i],q=pdiv(a,Dn),c=cells(q,k,1);T.insert(T.end(),c.begin(),c.end());}return T;}
 // g that meets the names and fits as many points of blk as linear algebra allows
 void fixg(const P&Y){int L=s*Np;for(int a_=(L-(int)Y.size()-C*tp)/s;a_>=0;a_--){M A_;for(size_t j=0;j<Y.size();j++){P r_=Hm[j];r_.push_back(Y[j]);A_.push_back(r_);}for(int j=0;j<tp;j++){P r_=evb(xi[j],L);r_.push_back(yp[j]);addF(A_,r_);}
   for(int i=0;i<a_&&i<(int)blk.size();i++)for(int a=0;a<s;a++){P r_(L+1),E=evb(D[blk[i]],Np);copy(E.begin(),E.end(),r_.begin()+a*Np);r_[L]=Uz[a][blk[i]];A_.push_back(r_);}if(solve(A_,L,g))return;}assert(0);}
 // sumcheck on rows and low columns for the prover's table; a false value is carried along; then h in C; fixed: coins given by the caller
 M la,lb_; int nosel=0; // pairs of public tables that ride on these rounds
 void rounds(P om,u v,const P*fixed=0){int W=1<<lg(w);P T=table();T.resize(W*k);om.resize(W*k);P cr,cl;int n_=W*k,q=0;
  auto rnd=[&](auto i0,auto i1,P&co){int h_=n_/2;u c0=0,c2=0,s1=0;for(int i=0;i<h_;i++)c0^=mul(om[i0(i)],T[i0(i)]),s1^=mul(om[i1(i)],T[i1(i)]),c2^=mul(om[i0(i)]^om[i1(i)],T[i0(i)]^T[i1(i)]);u x=fixed?(*fixed)[q++]:rF();for(size_t j=0;j<la.size();j++){P&A_=la[j],&B_=lb_[j];int m=A_.size()/2;if(!m){c0^=mul(A_[0],B_[0]);if(!nosel)A_[0]=mul(A_[0],1^x);continue;}for(int i=0;i<m;i++){c0^=mul(A_[2*i],B_[2*i]);c2^=mul(A_[2*i]^A_[2*i+1],B_[2*i]^B_[2*i+1]);A_[i]=A_[2*i]^mul(x,A_[2*i]^A_[2*i+1]);B_[i]=B_[2*i]^mul(x,B_[2*i]^B_[2*i+1]);}A_.resize(m);B_.resize(m);}v=c0^mul(x,v^c2)^mul(mul(x,x),c2);P a(h_),b(h_);for(int i=0;i<h_;i++)a[i]=om[i0(i)]^mul(x,om[i0(i)]^om[i1(i)]),b[i]=T[i0(i)]^mul(x,T[i0(i)]^T[i1(i)]);om=a;T=b;n_=h_;co.push_back(x);};
  for(int j=0;j<lg(w);j++)rnd([&](int i){return i/k*2*k+i%k;},[&](int i){return i/k*2*k+k+i%k;},cr);
  for(int j=0;j<lg(mu);j++)rnd([&](int i){return 2*i;},[&](int i){return 2*i+1;},cl);
  for(size_t j=0;j<la.size();j++)v^=mul(la[j][0],lb_[j][0]);yr=eqv(cr);yl=eqv(cl);wb=om;vb=v;h=T;}
 void fixh(){u dl=vb^dot(&wb[0],&h[0],H);if(dl)for(int a=0;a<H;a++)if(wb[a]){h[a]^=mul(dl,inv(wb[a]));break;}}
 bool inC(){return dot(&wb[0],&h[0],H)==vb;}
 P phi(){P E=evb(ze,kp/mu+1),o(kp);for(int c=0;c<kp;c++)o[c]=mul(yl[c%mu],E[c/mu]);return o;} u hz(){P E=evb(ze,H);return dot(&E[0],&h[0],H);}
 void setz(u zeta,bool word=1){ze=zeta;P zc,o;for(int j=0;j<C;j++)zc.push_back(zeta),zeta=fr(zeta);Mu.clear();M Lg;for(int j=0;j<C;j++){P ys(C);ys[j]=1;Lg.push_back(interp(zc,ys));}for(int i=0;i<w;i++){P b,m,sp={1};u yv=yr[i];for(int j=0;j<C;j++)pa(b,Lg[j],yv),yv=fr(yv);for(size_t j=0;j<b.size();j++)pa(m,sp,b[j]),sp=pm(sp,XB[mu]);Mu.push_back(m);}
  if(word){V2.assign(n,0);for(int x=0;x<n;x++)for(int i=0;i<w;i++)V2[x]^=mul(pe(Mu[i],D[x]),U[i][x]);}}
 bool exact2(){P s_;for(int i=0;i<w;i++)pa(s_,pm(Mu[i],Pn[i]));P q=pdiv(s_,Dn);trim(q);if(s_.size()||(int)q.size()>kp)return 0;g2=cells(q,kp);P f=phi();return dot(&f[0],&g2[0],kp)==hz();}
 void second(){if(exact2())return;P f=phi();f.push_back(hz());for(int a_=kp-C;;a_--){M A_;addF(A_,f);for(int i=0;i<a_;i++){P r_=evb(D[blk[i]],kp);r_.push_back(V2[blk[i]]);A_.push_back(r_);}if(solve(A_,kp,g2))return;if(!a_){g2.assign(kp,0);return;}}}
 bool inS(const u*G,int x){P E=evb(D[x],Np);for(int a=0;a<s;a++)if(dot(&E[0],G+a*Np,Np)!=Uz[a][x])return 0;return 1;}
 bool pass(const u*T,int x){P E=evb(D[x],kp);return inS(T,x)&&dot(&E[0],T+s*Np,kp)==V2[x];} int npass(const u*T){int c=0;for(int x=0;x<n;x++)c+=pass(T,x);return c;}
 // equations on the next table (length S); useH: clear name
 void eqs(vector<Eq>&E,int S,bool useH,bool pts){auto put_=[&](const P&a,int o,u v){P x(S);copy(a.begin(),a.end(),x.begin()+o);E.push_back({x,v});};if(useH)for(int j=0;j<tau;j++)put_(Hm[j],0,y[j]);for(int j=0;j<tp;j++)put_(evb(xi[j],s*Np),0,yp[j]);put_(phi(),s*Np,hz());
  if(pts)for(int j=0;j<t;j++){int x=rg()%n;for(int a=0;a<s;a++)put_(evb(D[x],Np),a*Np,Uz[a][x]);put_(evb(D[x],kp),s*Np,V2[x]);}}
 bool extract(const u*G,P&T){vector<int>S;for(int x=0;x<n;x++)if(inS(G,x))S.push_back(x);if((int)S.size()<A)return 0;int m=k+r;P xs;for(int i=0;i<m;i++)xs.push_back(D[S[i]]);M Lg;for(int i=0;i<m;i++){P ys(m);ys[i]=1;Lg.push_back(interp(xs,ys));}
  M A_;for(size_t q=m;q<S.size();q++){P l(m);for(int i=0;i<m;i++)l[i]=pe(Lg[i],D[S[q]]);for(int i=0;i<w;i++){P row(r+2),pw(m,1);u px=1;for(int j=0;j<=r;j++){u v=mul(px,U[i][S[q]]);for(int b=0;b<m;b++)v^=mul(mul(l[b],pw[b]),U[i][S[b]]),pw[b]=mul(pw[b],xs[b]);row[j]=v;px=mul(px,D[S[q]]);}bool nz=0;for(u v:row)nz|=v;if(nz)A_.push_back(row);}}
  P x_,ker;solve(A_,r+1,x_,&ker);if(ker.empty())return 0;T.clear();for(int i=0;i<w;i++){P p;for(int b=0;b<m;b++)pa(p,Lg[b],mul(pe(ker,xs[b]),U[i][S[b]]));P q=pdiv(p,ker),c=cells(q,k,1);T.insert(T.end(),c.begin(),c.end());}return 1;}
 D_ lb(int d_,int nu){return lc(n,d_+nu)-lc(A-nu,d_);} D_ eps1(){D_ q=s*(MB-2*prod),x=pow(2,lb(N,r+1)-q*(r+1));for(int o=0;o<=r-e;o++)x+=pow(2,lb(k+o,2*o+1)-q*(e+o));return x;}
 D_ Lam(){D_ S=0;for(int nu=0;nu<=r;nu++){D_ b=0;for(int d_=0;d_<=nu;d_++){int ka=k+2*d_;b+=A-nu+d_<ka?INFINITY:pow(2,lc(n,nu-d_)+lc(n,ka)-lc(A-nu+d_,ka));}S+=min(b,pow(2,lb(N,nu)))*pow(2,-(D_)s*(MB-prod)*nu);}return S;}
 D_ epsname(){if(!tau)return 0;D_ b=1;for(int m=0;m<40;m++){D_ L=Lam()*pow(2,m);b=min(b,pow(2,-m)+pow(2,(d+1)*log2(L)-lgamma(d+2)/log(2.)-MB*tau*d));}D_ L2=pow((n-N+1.)/(A-N+1),d-1);return b+(d>1?L2*L2/2*pow(s*N/(D_)QF,tp):0);}
 D_ alg(){return (2.*(lg(w)+lg(mu))+8)/QF+(H+r-1.)/(QF-QB);} D_ q(){return pow(Th/(D_)n,t);}};
Eq merge(vector<Eq>&E){P g;for(int i=0;i<lg(E.size());i++)g.push_back(rF());P e=eqv(g);Eq o{P(E[0].w.size()),0};for(size_t i=0;i<E.size();i++)pa(o.w,E[i].w,e[i]),o.v^=mul(e[i],E[i].v);return o;}
bool holds(vector<Eq>&E,const P&T){for(auto&x:E)if(dot(&x.w[0],&T[0],x.w.size())!=x.v)return 0;return 1;}
struct Cf{const char*nm;int m,lie,noH,post,fixg,fr0,fr1,pad,killu,tp0;};
Lv B0,B1,B2;
void run(Cf c,int runs){long acc=0,val0=0,viol=0,extok=0,big=0,clean=0;int mx[3]={};Lv a,b,l;int mc=max(c.m,4);
 for(int it=0;it<runs;it++){a=B0;b=B1;l=B2;if(c.tp0>=0)a.tp=c.tp0;a.set(c.pad);b.w=(a.out()+b.k-1)/b.k;b.set();int S1=b.w*b.k;l.w=(b.out()+l.k-1)/l.k;l.set();int S2=l.w*l.k,S0=a.w*a.k;
  M om(mc,P(S0)),Tb(max(c.m,1),P(S0));P v(mc);for(auto&p:om)for(auto&x:p)x=rF();for(auto&p:Tb)for(auto&x:p)x=rB();for(int j=0;j<mc;j++)v[j]=j<c.m?dot(&om[j][0],&Tb[j][0],S0):dot(&om[j][0],&Tb[0][0],S0)^((c.lie||c.m)?1+rg()%(QF-1):0);
  auto wit=[&](const P&T){for(int j=0;j<mc;j++)if(dot(&om[j][0],&T[0],S0)!=v[j])return false;return true;};
  int m=max(c.m,1);auto sel=[&](Lv&L,const P&T,int j,int mm){L.read(T);L.put(j*L.n/mm,(j+1)*L.n/mm);};for(int j=m;j--;)sel(a,Tb[j],j,m);if(c.fr0)a.pole(Bel[QB-1],c.fr0-1),a.put(0,a.n);
  a.drawz(c.fr0);M G(m);if(c.fr0)G[0]=a.resp();else for(int j=m;j--;)sel(a,Tb[j],j,m),G[j]=a.resp();if(c.killu){P k_=G[0];pa(k_,G[1]);a.drawu(&k_);}else a.drawu();a.y=a.name(G[0]);
  a.drawxi();a.yp=a.name2(G[0]);int co=rg()%mc,j=co<c.m?co:0;if(c.killu&&j>1)j=0;if(j)sel(a,Tb[j],j,m);a.g=G[j];if(c.post)a.y=a.name(a.g),a.yp=a.name2(a.g);if(j&&c.fixg)a.fixg(a.y);
  a.rounds(om[co],v[co]);a.fixh();bool ok=a.inC();a.setz(rGen());a.second();P T1=a.g;T1.insert(T1.end(),a.g2.begin(),a.g2.end());while((int)T1.size()<S1)T1.push_back(c.lie||c.m?rB():0);
  int p0=a.npass(&T1[0]);{vector<Eq>E;a.eqs(E,S1,!c.noH,0);if(ok&&holds(E,T1)){if(p0>a.Th){P X;if(!a.extract(&T1[0],X)||!wit(X))val0+=!(c.m&&co==0);}if(!(c.m&&co==0)&&(c.lie||c.m))mx[0]=max(mx[0],p0);}}
  sel(b,T1,0,1);if(c.fr1)b.pole(Bel[QB-1],c.fr1-1),b.put(0,b.n);b.drawz(c.fr1);b.drawu();b.g=b.resp();b.y=b.name(b.g);b.drawxi();b.yp=b.name2(b.g);vector<Eq>E;a.eqs(E,S1,!c.noH,1);auto ptsok=[&](Lv&L,const P&T){vector<Eq>X(E.end()-L.t*(L.s+1),E.end());return holds(X,T);};bool bad=(c.m&&co==0)||(p0<=a.Th&&ptsok(a,T1));Eq e1=merge(E);
  bool f1=dot(&e1.w[0],&T1[0],S1)!=e1.v;b.rounds(e1.w,e1.v);b.fixh();ok&=b.inC();b.setz(rGen());b.second();P T2=b.g;T2.insert(T2.end(),b.g2.begin(),b.g2.end());while((int)T2.size()<S2)T2.push_back(rB());
  if(f1||c.fr1)mx[1]=max(mx[1],b.npass(&T2[0]));
  sel(l,T2,0,1);l.drawz(0);l.g=l.resp();E.clear();b.eqs(E,S2,1,1);bad|=b.npass(&T2[0])<=b.Th&&ptsok(b,T2);Eq e2=merge(E);bool f2=dot(&e2.w[0],&T2[0],S2)!=e2.v;l.rounds(e2.w,e2.v);l.fixh();ok&=l.inC();l.setz(rGen());l.second();P T3=l.g;T3.insert(T3.end(),l.g2.begin(),l.g2.end());E.clear();l.eqs(E,l.out(),0,0);ok&=holds(E,T3);int p2=l.npass(&T3[0]);if(f2)mx[2]=max(mx[2],p2);
  if(ok&&p2>l.Th){big++;P X2,X1,X0;bool e_=l.extract(&T3[0],X2)&&b.extract(&X2[0],X1)&&a.extract(&X1[0],X0)&&wit(X0);extok+=e_&&X0==Tb[0];viol+=!e_;clean+=!e_&&!bad;}E.clear();l.eqs(E,l.out(),0,1);acc+=ok&&holds(E,T3);}
 D_ pi0=c.m?1./mc:0,b0=pi0+a.eps1()+a.epsname()+a.alg(),bm=b0+a.q()+b.eps1()+b.epsname()+b.alg()+b.q()+l.eps1()+l.alg();
 auto m1=[](D_ x){return min(1.,x);}; printf("%-42s acc %.3f (%.3f) valid0 %.4f (%.4f) fail %.3f (%.3f) clean-fail %.4f (%.4f) extracted %.3f/%.3f pass %d/%d %d/%d %d/%d\n",c.nm,acc/(D_)runs,m1(bm+l.q()),val0/(D_)runs,m1(b0-pi0),viol/(D_)runs,m1(bm),clean/(D_)runs,m1(bm-pi0-a.q()-b.q()),extok/(D_)runs,big/(D_)runs,mx[0],a.Th,mx[1],b.Th,mx[2],l.Th);fflush(stdout);}
// all zeta: fraction rows, best h; count zeta with an exact second polynomial
void allz(int inf,int reps){int mxc=0;Lv a;for(int it=0;it<reps;it++){a=B0;a.set();P T(a.w*a.k),om=T;for(auto&x:T)x=rB();for(auto&x:om)x=rF();a.read(T);a.pole(Bel[QB-1],inf);a.put(0,a.n);a.rounds(om,rF());a.fixh();
  vector<pair<u,u>> good;for(u z=0;z<QF;z++)if(fr(z)!=z){a.setz(z,0);P s_;for(int i=0;i<a.w;i++)pa(s_,pm(a.Mu[i],a.Pn[i]));P q=pdiv(s_,a.Dn);trim(q);if(s_.empty()&&(int)q.size()<=a.k2){P g=cells(q,a.k2),f=a.phi();good.push_back({z,dot(&f[0],&g[0],a.k2)});}}
  for(int tr_=0;tr_<3000&&(int)good.size()>=a.H;tr_++){M A_;P r_=a.wb;r_.push_back(a.vb);A_.push_back(r_);for(int i=0;i<a.H-1;i++){auto&g=good[rg()%good.size()];r_=evb(g.first,a.H);r_.push_back(g.second);A_.push_back(r_);}if(!solve(A_,a.H,a.h))continue;int c=0;for(auto&g:good)a.ze=g.first,c+=a.hz()==g.second;mxc=max(mxc,c);}}
 printf("all zeta, pole %s: most zeta won by one h in C: %d (bound H+d-1 = %d for d = 1)\n",inf?"at infinity":"in B",mxc,a.H);}
int rk(M A){int r=0,n=A[0].size();for(int c=0;c<n&&r<(int)A.size();c++){int p=r;while(p<(int)A.size()&&!A[p][c])p++;if(p==(int)A.size())continue;swap(A[p],A[r]);u iv=inv(A[r][c]);for(size_t i=r+1;i<A.size();i++)if(A[i][c]){u f=mul(A[i][c],iv);for(int j=c;j<n;j++)A[i][j]^=mul(f,A[r][j]);}r++;}return r;}
// whether a and b are coprime and the larger of their degrees is d
bool coprime_of_degree(P a,P b,int d){trim(a);trim(b);if((int)max(a.size(),b.size())!=d+1)return 0;while(b.size()){pdiv(a,b);swap(a,b);}return a.size()==1;}
// Hiding, one repetition. The rows are data (each with t random coefficients), C rows that mask the fold, and the rows mk_ that mask g. The view is g, the fold over F and t columns.
// A run leaks if the data raise the rank of the view above that of the prover's randomness. With stop set, the prover stops as in Proposition 2 of multilevel-reed-solomon-rows.
void hide(const char*nm,int prod,vector<int>mk_,int k,int e,int t,int runs,bool stop){int leak=0,mx=0,stops=0;for(int it=0;it<runs;it++){Lv a;a.w=8;a.k=k;a.n=60;a.e=e;a.r=prod?(e-1)/2:e-1;a.A=0;a.s=1;a.mu=2;a.prod=prod;a.set();P T(8*k);a.read(T);a.put(0,a.n);a.drawz(0);P y(8);for(auto&v:y)v=rF();u b=rF();for(int j=0;j<C;j++)y[j]=mul(b,BE[j]);for(int i:mk_)y[i]=0;
  if(stop&&!coprime_of_degree(a.z[0][mk_[0]],a.z[0][mk_[1]],e-1)){stops++;continue;}
  M co,da;for(int i=0;i<8;i++)for(int c=0;c<k;c++){P v=cells(pm(a.z[0][i],XB[c]),a.N);for(int q=0;q<k;q++)for(u be:BE)v.push_back(q==c?tr(mul(be,y[i])):0);for(int x=0;x<t;x++)for(int j=0;j<8;j++)v.push_back(j==i?pe(XB[c],a.D[7+5*x]):0);
   bool coin=i<C||c<t||count(mk_.begin(),mk_.end(),i);(coin?co:da).push_back(v);}int r0=rk(co);co.insert(co.end(),da.begin(),da.end());int d=rk(co)-r0;leak+=d>0;mx=max(mx,d);}
 printf("hiding rank test, %-56s leaks in %d/%d runs, most symbols %d, stopped %d\n",nm,leak,runs-stops,mx,stops);}
Lv mk(int w,int k,int n,int e,int r,int A,int s,int mu,int tau,int d,int tp,int t,int prod=0){Lv a;a.w=w;a.k=k;a.n=n;a.e=e;a.r=r;a.A=A;a.s=s;a.mu=mu;a.tau=tau;a.d=d;a.tp=tp;a.t=t;a.prod=prod;return a;}
int main(int ac,char**av){if(ac<3)return fputs("usage: named_tower CONFIG RUNS\n",stderr),2;int cfg=atoi(av[1]),R=atoi(av[2]);rg.seed(cfg*77+5);if(cfg==4){init(8,2);for(int ns=0;ns<2;ns++)for(int lie=0;lie<2;lie++){int ok=0;for(int it=0;it<R;it++){Lv a=mk(10,4,60,3,2,9,1,2,0,1,0,1);a.set();P T(40),om(40);for(auto&x:T)x=rB();for(auto&x:om)x=rF();a.read(T);a.nosel=ns;u v=dot(&om[0],&T[0],40)^lie;for(int j=0;j<3;j++){P x(4),y(4);for(auto&t:x)t=rF();for(auto&t:y)t=rB();v^=dot(&x[0],&y[0],4);a.la.push_back(x);a.lb_.push_back(y);}a.rounds(om,v);ok+=a.inC();}printf("deferred products, selector %s, %s sum: true h lies in C in %d/%d\n",ns?"omitted (control)":"on",lie?"false":"true",ok,R);}return 0;} if(cfg==5){init(8,2);hide("two mask rows, e-1<=k-t",0,{2,3},12,6,3,R,1);hide("one mask row (control)",0,{2},12,6,3,R,0);hide("two mask rows, e-1=k-t+1 (control)",0,{2,3},12,11,3,R,1);hide("products, mask rows (0,1),(1,2): no common factor",1,{2,5},12,7,3,R,1);hide("products, mask rows (0,1),(1,1): common factor (control)",1,{2,3},12,7,3,R,0);return 0;}
 if(cfg<3){init(8,2);B0=cfg==0?mk(4,8,240,8,7,23,2,2,9,2,2,1):cfg==1?mk(4,8,240,4,6,20,2,2,14,1,0,1):mk(4,8,240,15,7,30,3,2,7,3,3,1,1);B1=mk(0,4,200,6,5,15,2,2,6,2,2,1);B2=mk(0,4,200,6,5,15,2,2,0,1,0,1);}
 else{init(7,3);B0=mk(4,8,120,5,4,17,3,2,10,2,1,1);B1=mk(0,4,100,4,3,11,3,2,6,2,1,1);B2=mk(0,4,100,4,3,11,3,2,0,1,0,1);}
 for(Lv*p:{&B0,&B1,&B2}){p->set();printf("level k%d n%d e%d r%d A%d s%d N%d k2 %d Th%d (Johnson %.0f) tau%d d%d tp%d prod%d: eps1 2^%.1f Lambda 2^%.1f",p->k,p->n,p->e,p->r,p->A,p->s,p->N,p->k2,p->Th,sqrt(p->n*(p->k-1.)),p->tau,p->d,p->tp,p->prod,log2(p->eps1()),log2(p->Lam()));if(p->tau)printf(" names 2^%.1f",log2(p->epsname()));puts("");}
 //       name m lie noH post fixg fr0 fr1 pad killu tp0
 Cf L[]={{"honest",0,0,0,0,0,0,0,0,0,-1},
 {"false claim, h and g2 adjusted",0,1,0,0,0,0,0,0,0,-1},{"4 planted tables, switch",4,0,0,0,0,0,0,0,0,-1},{"  same, first name only",4,0,0,0,0,0,0,0,0,0},
 {"  same, two points only (tau=0)",4,0,1,0,0,0,0,0,0,2},{"  CONTROL names removed",4,0,1,0,0,0,0,0,0,0},{"  CONTROL names after the coin",4,0,0,1,0,0,0,0,0,-1},{"  false name adjusted through g",4,0,0,0,1,0,0,0,0,-1},
 {"  u kills one difference (forced)",4,0,0,0,0,0,0,0,1,-1},{"  CONTROL same, second name removed",4,0,0,0,0,0,0,0,1,0},
 {"pole at level 0 (forced z), false claim",0,1,0,0,0,1,0,0,0,-1},{"degree k at level 0 (forced z), false",0,1,0,0,0,2,0,0,0,-1},{"pole at level 1 (forced z), false claim",0,1,0,0,0,0,1,0,0,-1},{"pole at level 1, true claim",0,0,0,0,0,0,1,0,0,-1},{"degree k at level 1, true claim",0,0,0,0,0,0,2,0,0,-1},
 {"CONTROL weights on 16 padded cells, false",0,1,0,0,0,0,0,16,0,-1},{"CONTROL padded, name adjusted through g",4,0,0,0,1,0,0,16,0,-1}};
 for(auto&c:L){if(c.killu&&B0.d<2)continue;run(c,R);} if(cfg==0)allz(0,6),allz(1,2);return 0;}
