// g++ -O2 -fopenmp -std=c++17 -o optimiser optimiser.cpp ; ./optimiser LOG2_BITS LEVELS SECONDS[,SECONDS..] [key=value ..]
// Size/time optimiser for multi-level Reed-Solomon commitments; B=GF(2^32), F=GF(2^128), every round <= 2^-LAM after grinding.
// Inner levels: J sampled folds at the Johnson radius, U unique decoding, M one row by long multipliers, V one row by seeds, K one row by outside values after folds,
//   N named response (clear name), O name (or g itself) in a side oracle with no test of its own, and by Proposition 4 of notes/short-proofs/multilevel-reed-solomon-johnson.md: D g in its own tree, B two trees on the same points;
//   Q quotient form with committed quotient, X quotient form handed down with its samples, which a side oracle names,
//   A first-derivative radius of 2026/2056 (stated for large characteristic; hypothetical here), F folded code, E folded code under K (unproved), I free level (Th < 1.1k at no cost; hypothetical, no bound).
// Last levels: G (clear g, g2, h over B), S (seeded multipliers over F), P (quotient form).
// ov 1: a hash, then a hash on g; 2: g encoded, hash on g; 3: g encoded, seeded pair hash; 4, 5: a hash, then seeded pair hash or the rank-keeping hash on the name, with rounds on the oracle's rows.
// d>=100 prints 100 d + f, n = t f 2^(d-3). Paths: mean shared (log2(n/t)-0.86).
// circ=1: cost = 64*(hash calls + 64-bit aux words/190) in place of bytes. Time constants are in seconds (../prototype/commit_time.cpp).
// X3: extra samples or values at level 0 (default 3, coded samples: two coordinates lie on a fixed curve for speed; X3=0 is hypothetical, at the same price a sample). base=1 only labels the tower of plain folds.
// Levels allowed beside J, U: mlev M, kv V, jp K, fo A, frs F (E with jp), ideal=x I handing down x k; named=1 N (orc O, mix none at level 0, omask bit i-1 allows ov i),
//   named=-1 with dtree=1 D, dtree=2 D and B; named=2 with deep=2 Q (orc X). Last level: G; S for lastG=0 and in circuits of plain folds; also P for deep>0. mask, salt: masked level 0. QN, WD, FN, TF, EPS, PR: search grid and pruning.
#include <bits/stdc++.h>
using namespace std; typedef long L; typedef double D; typedef string S;
D LAM=132,BF=0.125e-9,HS=14e-9,GT=25e-9,B1=0.6e-9,CP=0.2e-9,XO=0.6e-9,CM=0.4e-9,CF=1.5e-9,TMAX=1,EPS=0.015,AX=64./190,FT=1.6;
int GM=24,named=0,lastG=1,ideal=0,dtree=0,mask=0,salt=0,QN=8,circ=0,fo=0,frs=0,deep=0,jp=0,mlev=0,kv=0,X3=3,FN=1,TF=0,orc=0,PR=0,omask=25,mix=0; const int FF[3][3]={{8,0,0},{8,11,0},{8,10,13}};
#define DLOOP(di) int d0=4+di/FN,ff=FF[FN-1][di%FN],d=FN>1?d0*100+ff:d0; D dl=circ?d0:d0+log2(ff/8.)-.86;
#define NN(t) (((t)*ff<<d0)>>3)
static inline D lf(D x){return x<16?log(tgamma(x+1)):(x+.5)*log(x)-x+.91893853320467274+1/(12*x);} D lc(D n,D k){return (lf(n)-lf(k)-lf(n-k))*1.4426950408889634;}
L cd(L a,L b){return (a+b-1)/b;} int cl(D x){return max(0,(int)ceil(log2(x)-1e-12));}
D ctime_(L w,L n,L k,int xb=0){return n*(w*log2(k)*BF+(cd(4*w+xb,64)+1)*HS);}
L foldA(L n,L k,int R,int gf,int nv){static thread_local map<int,vector<pair<D,D>>> C; auto&c=C[(R*32+gf)*64+nv]; if(c.empty()){D B=ldexp(1,gf);int NP=R+3; for(int lL=2;lL<=40;lL++){D Lm=floor(pow(2,lL/2.)),br=0; for(int f=2;f<9;f++){L Dd=(L)B>>f;if(Dd<1)continue; D lp=3*(128+log2(Lm)-log2(Dd))-NP*(128-log2(nv)),th=0;for(int i=1;i<=R;i++)th+=pow(2,min(200.,128+lp/i)); br=max(br,B-Dd-2-th);} c.push_back({Lm,br});}}
 L best=n; for(auto&q:c){D Lm=q.first,r=q.second; if(r<1)continue; L d=ceil(n/r),a=ceil((n+sqrt((D)n*n+4*Lm*n*(k-1)*(Lm-1)))/(2*Lm))+R*d; if(a<best&&a-2*R*d>=k)best=a;} return best;}
D logL(L n,L k,L A){ // log2 bound on families of A-sets of [n] with pairwise intersections < k
 if((D)A*A>(D)n*(k-1))return log2(n*(D)(A-k+1)/((D)A*A-(D)n*(k-1))); D best=lc(n,k)-lc(A,k); D den=n+k-1-2*A; if(den>0){L j0=floor(((D)n*(k-1)-(D)A*A)/den)+1; for(L u:{0,1,2,4,8,16}){L j=j0+u; if(j<0||j>=k)continue; D dd=(D)(A-j)*(A-j)-(D)(n-j)*(k-1-j); if(dd>0)best=min(best,lc(n,j)-lc(A,j)+log2((n-j)*(D)(A-k+1)/dd));}} return best;}
// least rho: 2^(-e rho) C(n,N+rho)/C(As-rho,N) <= 2^-(LAM+ex); mode 0: N=k+r; 1: N=k+2r; 2: N=k+r and As>=k+3r
L rho_for(L n,L k,L As,D e,int mode,D ex){int m=mode==1?2:1; L hi=(As-k+m)/(m+1); if(mode==2)hi=min(hi,(As-k)/3+1); if(hi<1)return 0; auto ok=[&](L rho){L N=k+m*(rho-1); return -e*rho+lc(n,N+rho)-lc(As-rho,N)<=-(LAM+ex);};
 L prev=0; for(D x=1;;x=x*1.3+1){L y=min(hi,(L)x); if(ok(y)){L lo=prev,h=y; while(h-lo>1){L md=(lo+h)/2; if(ok(md))h=md; else lo=md;} return h;} prev=y; if(y==hi)return 0;}}
D lb(L n,L A,L d,L nu){return lc(n,d+nu)-lc(A-nu,d);}
// multipliers with e<=rho; p(nu)=2^(-ee nu+lw (nu-e)^+) (lw>0: seeds in a quadratic extension). returns rho, sets e
L short_for(L n,L k,L A,D ee,D lw,D ex,L&e){L r0=rho_for(n,k,A,ee,0,ex); e=r0; if(A-1<k+2)return r0; L em=ceil((lb(n,A,k,1)+LAM+ex+2)/ee); if(em<2||(r0&&em>=r0))return r0; L N=k+em-1,hi=min(2*em-1,A-N); if(hi<=em)return r0;
 auto ok=[&](L rho){return lb(n,A,N,rho)-ee*rho+lw*(rho-em)<=-(LAM+ex+1);}; L prev=em,f=0; for(D x=1;;x=x*1.4+1){L y=min(hi,em+(L)x); if(ok(y)){L lo=prev,h=y; while(h-lo>1){L md=(lo+h)/2; if(ok(md))h=md; else lo=md;} f=h;break;} prev=y; if(y==hi)break;}
 if(!f)return r0; L om=f-1-em; if(om>0&&(lb(n,A,k+om,2*om+1)-ee*(em+om)+lw*om>-(LAM+ex+4+log2(om))||lb(n,A,k+1,3)-ee*(em+1)+lw>-(LAM+ex+4)))return r0; e=em; return f;}
// quotient form (packed, theta0 = 27, one set K, eta = 1, L = 32); projection ground 8 bits; end points of the sums
L deep_p(L n,L k,L a,L w,L&t0){L d=k-1,m=a-d; if(m<2)return 0; D l1=LAM-8; auto ok=[&](L t){return lb(n,a,d,t)-32.*t<=-(l1+1.7);}; L prev=0,f=0; for(D x=1;;x=x*1.3+1){L y=min(m,(L)x); if(ok(y)){L lo=prev,h=y; while(h-lo>1){L md=(lo+h)/2; if(ok(md))h=md; else lo=md;} f=h;break;} prev=y; if(y==m)return 0;} t0=f;
 L r=t0-1,mp=min(2*r+1,m),mq=min(m,2*r+28); D T0=lc(n,k)-lc(a,k),T1=lc(n,d+mp)-lc(a,d+mp)+32.*(r+1-mp),o=2*log2(n)-1+32.*r+lb(n,a,d,r),q=r+2<=m?lc(n,d+mq)-lc(a-r-2,m-mq)+32.*(2*r-mq+28)+2*log2(mq):1e18,p=100;
 for(int i=0;i<3;i++){auto b=[&](D x){return 128-log2(x+2*p+w/4+1);}; p=max(max((2*T0+2*l1+LAM+4)/b(d),(2*T1+2*l1+LAM+4)/b(d+2*r)),min((o+l1+LAM+5)/b(r),(q+log2(p+1)+l1+LAM+5)/b(mq)));} return ceil(p);}
L theta(L n,L t,int g){return n*pow(pow(2,g-LAM)-20*ldexp(1,-128),1./t);} // (Th/n)^t + merge error <= 2^(g-LAM)
int gz(D a){return max(0,(int)ceil(LAM-128+log2(a)+1e-9));} int nonce(int g){return g<=0?0:g<=10?2:g<=18?3:4;}
D tailT(L n,L k,L A,D ee,L*pv=0){if(pv)*pv=0; // tail form: log2 L with all types above nu0 dead
 for(L v:{6L,10L,14L,20L,32L}){D m=-1e9; for(L u:{0L,(v+1)/2,v+1})m=max(m,lc(n,u)+logL(n,k+2*(v+1-u),A-u)); if(m+log2(v+2)+1-ee*(v+1)<=-(LAM+2)){if(pv)*pv=v; return logL(n,k+2*v,A-v);}} return 1e18;}
D a1(D r){if(r>=11-3*sqrt(13.))return (3*r+2*sqrt(r*(5-r)*(2-r)))/(8-r); D c=sqrt(r/2),lo=0,hi=1; for(int i=0;i<50;i++){D u=(lo+hi)/2; (u*u*(u+3)>c?hi:lo)=u;} return c*(1+hi);}
L kvrho(L n,L Dg,L A,D l,D X){L best=0; for(D m=2;m<400;m=ceil(m*1.15)){D d1=floor((m*A-1)/Dg),s1=d1*(d1+1)/2,sl=(d1+1)*m*A-Dg*s1-n*m*(m+1)/2; if(sl<=0)continue; D u=max(d1,(m*A*s1-Dg*s1*(2*d1+1)/3)/sl); for(L c=4;c<=(best?best-1:16);c++){D d2=2*c*l*u+1,G=log2(max(2*(Dg+1)*d2*n/(A-Dg),n*l)); if(64*c-log2((d2+1)*d1*d2)-(c-1)*G-max(G,c*log2(l))>=X){best=c;break;}}} return best;} // seed bound; d2 from the linearised count, tower_count.py checks the exact count
D M(D by,D calls,D aux){return circ?64*calls+AX*aux:by;}
D opc(L t,D col,int d,int np){return t*(ceil(col/64)+d+1)+ceil((t*20+16.*np)/64)+1;} // openings, tops, positions and weights
struct P{D t,b; S s;}; typedef vector<P> V;
void thin(V&o){sort(o.begin(),o.end(),[](auto&a,auto&b){return a.t<b.t||(a.t==b.t&&a.b<b.b);}); V r; D m=1e18,lt=-1; for(auto&x:o)if(x.b<m-1e-9){m=x.b; if(r.size()&&x.t<lt*(1+EPS))r.back()=x; else r.push_back(x),lt=x.t;} o=r;}
float IE; struct Acc{ // best bytes per time bucket
 vector<P> m; template<class F>void add(D t,D b,F f){if(t>TMAX)return; int q=max(0,(int)(__builtin_log2f((float)t*1e5f)*IE)+1); if(q>=(int)m.size())m.resize(q+1,{0,1e18,""}); if(b<m[q].b)m[q]={t,b,f()};} void join(Acc&a){for(auto&x:a.m)if(x.b<1e18)add(x.t,x.b,[&]{return x.s;});} V get(){V o; for(auto&x:m)if(x.b<1e18)o.push_back(x); thin(o); return o;}};
S fmt(const char*f,...){char b[400];va_list a;va_start(a,f);vsnprintf(b,400,f,a);va_end(a);return b;}
vector<L> TS,WS; int GS[]={12,14,16,18,20,21,22,23,24,26,28,30};
D OFF=0; int quant(D s){return ceil(QN*(log2(s)-OFF)-1e-7);} L dq(int e){return ceil(pow(2,OFF+e/(D)QN)-1e-6);}
map<pair<int,int>,V> ML; map<array<int,4>,V> MB;
// shapes of last levels
struct C{L k,t,n,rho,Th,mu;int d,g,s,mm;L e;D lk,lr;int md;D dl;}; vector<C> CL; // md: 0 uniform, 1 tensor basis+powers (A>=k+3r+1), 2 Lagrange powers, 3 trace seeds (md 1-3 in circuits only), 4 products (inner levels), 9 level S
void mklast(){set<L> ks; for(D x=32;x<9000;x*=1.045){L u=1L<<max(2,cl(x)-4); ks.insert(cd(x,u)*u);} vector<L> kv(ks.begin(),ks.end());
#pragma omp parallel for schedule(dynamic)
 for(size_t ki=0;ki<kv.size();ki++){L k=kv[ki]; vector<C> o; map<int,int> cnt; for(int di=0;di<23*FN;di++)for(L t:TS){DLOOP(di) L n=NN(t); if(n<4*k||n>1L<<31)continue; if(ctime_(4,n,k)>TMAX)break;
  for(int g:GS){if(g>GM||ldexp(GT,g)>TMAX)break; L Th=theta(n,t,g); if(Th<k*1.05||Th>5*k)continue; if(PR&&ldexp(GT,g)<TMAX/4000&&g<GM)continue; int ky=(di*40+g)*100;
   if(!lastG||circ){L rho=rho_for(n,k,Th,128-6,2,-8); if(rho&&cnt[ky]++<3)o.push_back({k,t,n,rho,Th,0,d,g,4,0,rho,log2(k),0,9,dl}); if(!lastG)continue;}
   if(deep&&cnt[ky+9]<5){L t0,p=deep_p(n,k,Th+1,256,t0); if(p&&p<k)cnt[ky+9]++,o.push_back({k,t,n,t0,Th,0,d,g,0,0,p,log2(k),0,0,dl});}
   for(int md=circ;md<=3*circ;md++)for(int s=1;s<(circ?3:4);s++){int c2=ky+10*s+md; if(cnt[c2]>=3)continue; L e_,rho=md==1?(e_=rho_for(n,k,Th,32*s-8,2,0)):md==2?(e_=rho_for(n,k,Th+1,32*s-8,0,0)):short_for(n,k,Th+1,32*s,md?8:0,0,e_); if(!rho)continue; D bb=1e18; int bm=0; for(int mm=1;mm<10;mm++){L mu=1<<mm; if(k%mu||k+3*mu+rho-2>Th)break; D b=12*mu+16*(k/mu)+(circ?0:34*mm); if(b<bb)bb=b,bm=mm;} if(bm)cnt[c2]++,o.push_back({k,t,n,rho,Th,1L<<bm,d,g,s,bm,e_,log2(k),log2(e_+1),md,dl});}}}
#pragma omp critical
  CL.insert(CL.end(),o.begin(),o.end());}}
D seedaux(int md,L e,int R){return md==1?e*(3.*R+2):md==2?e*(3.*R+2+log2(e)):e*(5.*R+4+log2(e));} D seedby(int md,int s,L e){return (md==3?16.:8.)*s*e;}
// last level for a table of dq(e) symbols; e2>0: a second tree with dq(e2) symbols on the same points, own clear g, the later z covers both trees
V&last(int e,int e2,int first=0){auto key=make_pair(e+first*100000,e2); auto it=ML.find(key); if(it!=ML.end())return it->second; L Sz=dq(e),S2=e2>0?dq(e2):0; Acc O; int mr=first*mask;
#pragma omp parallel
 {Acc o;
#pragma omp for schedule(static,256)
 for(size_t ci=0;ci<CL.size();ci++){auto&x=CL[ci];L k=x.k,t=x.t,n=x.n,w=cd(Sz,k),w2=S2?cd(S2,k):0; if(w>8192||w+w2<3||(w+w2)*t>16*k||(w+w2)*t*4<k)continue; if(x.md==9){if(first||w2||named||jp||mlev||kv)continue; w=cd(w,4)*4;} if(!x.s&&w2)continue; if(mr&&x.s>1)continue;
  L wm=w+mr*(x.s?4+2*x.s:6); int R=cl(wm+w2),two=w2?2:1; D col=4.*wm+first*salt,c=n*((wm+w2)*x.lk*BF+(ceil(col/64)+1+(w2?cd(4*w2,64)+1:0))*HS)+ldexp(GT,x.g)+(Sz+S2)*CF; if(c>TMAX)continue;
  D base=32+t*(col+32*x.dl)+nonce(x.g)+(w2?50+t*(4.*w2+32*x.dl):0),oc=opc(t,col,x.d,0)+(w2?t*(cd(4*w2,64)+x.d+1)+2:0),oa=t*1.7*x.d*two;
  if(!x.s){int z=gz(sqrt(k/2.)*2+4); D mu=sqrt(k); o.add(c+Sz*min(x.e*0.9e-9,12*x.lk*BF+4*CM)+ldexp(GT,z)+ldexp(GT,8),M(base+16.*x.e+4*(k-1)+16*sqrt(2.*k)+54+nonce(z),oc+64.*x.e/64+4.*k/64+48*mu/64+2*R+2*x.lk+4,oa+t*(w/2.+3*x.lk+40)+x.e*(2.*R+4.*t)+.3*k),[&]{return fmt("P(w%ld k%ld d%d t%ld g%d p%ld t0 %ld Th%ld)",w,k,x.d,t,x.g,x.e,x.rho,x.Th);});}
  else if(x.md==9){int R4=cl(w/4); o.add(c+ldexp(GT,8),M(base+16*(2*k+x.rho-1)+34*R4+2,oc+ceil(32.*x.rho/64)+ceil(16.*(k+x.rho)/64)+ceil(16.*k/64)+R4+x.lk+2,oa+x.rho*w/2.+t*(x.rho*(w/16.+4)+(k+x.rho)/4.+w/16.+3*x.lk)+k/4.),[&]{return fmt("S(w%ld k%ld d%d t%ld g%d rho%ld Th%ld)",w,k,x.d,t,x.g,x.rho,x.Th);});}
  else{L N=k+x.e-1,H=k/x.mu; int z=gz(H+x.rho-2),ln=t*(w+2*w2)*x.e*x.s>1500000,rd=R+x.mm; o.add(c+(wm+2*w2)*x.s*((k+x.e)*(x.lr*BF+CM/2)+4*x.e*XO+ln*t*x.e*CM/2)+ldexp(GT,z),M(base+4.*x.s*N*two+4*(k+3*x.mu-4)+16*(H-1)+34*rd+nonce(z)+ln*(34*R+16),oc+two*(ceil(seedby(x.md,x.s,x.e)/64)+ceil(4.*x.s*N/64)+1)+ceil(4.*(k+3*x.mu)/64)+ceil(H/4.)+1+rd+R+cl(H),oa+t*((w+w2)/2.+50)+two*seedaux(x.md,x.e,R)+.5*k*two+4*(w+w2)),[&]{return fmt("G(w%ld+%ld k%ld d%d t%ld g%d s%d md%d e%ld rho%ld Th%ld mu%ld)",w,w2,k,x.d,t,x.g,x.s,x.md,x.e,x.rho,x.Th,x.mu);});}}
#pragma omp critical
 O.join(o);}
 return ML[key]=O.get();}
struct SO{D t,b,T;L w,k,tq,Th;int d;D l2;}; map<int,array<vector<SO>,5>> MO; // side oracles: class 0..3 beta = 1,2,4,8; 4 seeded pair hash
array<vector<SO>,5>&sideO_(int e,int g); array<vector<SO>,5>&sideO(int e,int g){static thread_local unordered_map<int,array<vector<SO>,5>*> c; auto&q=c[e*64+g]; if(!q)q=&sideO_(e,g); return *q;}
array<vector<SO>,5>&sideO_(int e,int g){array<vector<SO>,5>*p=0;
#pragma omp critical(so)
 {auto it=MO.find(e*64+g); if(it!=MO.end())p=&it->second;} if(p)return *p; L Sz=dq(e); array<vector<SO>,5> r; array<map<int,SO>,5> m;
 for(int wi=8;wi<=40;wi++){L w=cd(llround(pow(2,wi/4.)),4)*4,k=cd(Sz,w); if(k<16||k>20000)continue; for(int di=0;di<23*FN;di++){DLOOP(di) for(L t:TS){L n=NN(t); if(n<4*k||n>1L<<31)continue; D c=ctime_(w,n,k); if(c>TMAX*.3)break; L Th=theta(n,t,g); if(Th<k-1)continue; if(Th>3*k)break; D T=logL(n,k,Th+1),b0=32+t*(4.*w+32*dl);
   for(int q=0;q<5;q++){int dd=1<<q; D tt=c,b; if(q<4)b=b0+4*ceil(((dd+1)*T-lf(dd+1)*1.4427+LAM)/(32*dd)); else{D u=ceil((2*T+LAM-1)/(128-log2(w))); b=b0+16*u; tt+=w*(k+u)*(2e-9+4*log2(k)*BF);} int bk=ceil(log2(tt)*3); auto it=m[q].find(bk); if(it==m[q].end()||b<it->second.b)m[q][bk]={tt,b,T,w,k,t,Th,d,log2((n-k+1.)/(Th+2-k))};}}}}
 for(int q=0;q<5;q++){D mn=1e18; for(auto&x:m[q])if(x.second.b<mn-40)mn=x.second.b,r[q].push_back(x.second);}
#pragma omp critical(so)
 p=&(MO.emplace(e*64+g,r).first->second);
 return *p;}
V&best(int e,int first,int lev,int e2);
typedef map<pair<int,int>,V> CM_; map<int,CM_> MC; // fi: 1 level 0, 0 inner, 2 two trees
CM_&cand(int e,int fi){auto it=MC.find(4*e+fi); if(it!=MC.end())return it->second; int first=fi==1,db=fi==2; L Sz=dq(e); map<pair<int,int>,Acc> O; int mr=first*mask,lS=cl(Sz);
#pragma omp parallel for collapse(2) schedule(dynamic)
 for(size_t wi=0;wi<WS.size();wi++)for(int di=0;di<23*FN;di++){DLOOP(di) L w=WS[wi],k0=cd(Sz,w); if(k0<128||4*k0>Sz||w>2048||(PR&&(w<16||w>400)))continue; map<pair<int,int>,Acc> o;
  for(L t:TS){L n=NN(t); if(n<1.15*k0||n>1L<<31)continue; D c=ctime_(w+4*mr,n,k0,first*salt)+db*n*1.5*HS; if(c>TMAX*(PR&&!first?.5:1))break; if(PR&&c<TMAX*(first?.3:.004))continue; D col=4.*w+16*mr+first*salt,jo=sqrt((D)n*k0),lk=log2(k0);
   for(int g:GS){D tg=ldexp(GT,g); if(g>GM||c+tg>TMAX)break; if(PR&&g<GM&&tg<c/(first?150:60))continue; L Th=theta(n,t,g); if(Th<=k0)continue; D base=32+t*(col+32*dl)+nonce(g)+db*(64+t*32*dl); if(db&&Th<=jo)continue; int R=max(1,first||db?cl(w)+mr:cl(cd(w,4)));
    auto J=[&](const char*nm,int R,int NP,int gf,D tx,L S2,int m){o[{quant(S2),0}].add(c+tx+tg+(R+!!NP)*ldexp(GT,gf+4)+Sz*CF+NP*Sz*CP,M(base+16*NP*(R+1)+(32+nonce(gf+4))*R+!!NP*3,opc(t*1,col,d,NP)+R*(1+ceil(NP/4.))+ceil(NP*(lS+1)/4.)+1,t*(1.7*d+(first?w/4.:w/16.)+m*3*lk+4)+2.*NP*(lS+R)+2*w),[&]{return fmt("%s(w%ld k%ld d%d t%ld g%d gf%d np%d m%d Th%ld)",nm,w,k0,d,t,g,gf,NP,m,Th);});};
    if(Th<=jo&&Th>.5*jo&&fo)for(int gf=11;gf<=19;gf+=2)if(a1((D)k0/n)*n*1.005+R*2.*n/ldexp(1,gf)<=Th){J("A",R,R+4+X3*first,gf,0,4*k0,1);break;}
    if(Th<=jo&&frs){static const D FB[4][11]={{2,3,1.18,1.8,2.43,3.06,3.7,4.34,4.98,5.63,6.28},{3,4,1.3,1.98,2.68,3.39,4.1,4.82,5.53,6.26,6.98},{4,5,1.37,2.11,2.85,3.61,4.36,5.12,5.89,6.65,7.42},{8,5,1.49,2.28,3.07,3.87,4.67,5.48,6.29,7.1,7.91}}; // folded_radius.out: radii at rates 2^-2..2^-10
      for(auto&q:FB){int m=q[0]; if(m*(first?2:8)>w)continue; D x=log2((D)n/k0); int i=min(9,max(2,(int)x)); D b=x<2?q[2]*x/2:q[i]+(q[i+1]-q[i])*(x-i); int xs=ceil(3*(32*(q[1]-1)+24)/123),R2=max(1,cl((first?w:w/4.)/m)+mr); for(int gf=11;gf<=19;gf+=2)if(n*pow(2,-b)+R2*2.*n/ldexp(1,gf)<=Th){J("F",R2,R2+3+xs+X3*first,gf,n*w*(log2(m)+(FT-1)*(lk+log2(m)))*BF,4*k0*m,m);break;}
       if(jp)for(int hh=16;hh<=512;hh*=2){L k1=k0*m,mu=1L<<cl((D)k1/hh),k=cd(k1,mu)*mu,H=k/mu,kk=k+4*mu+8; D x2=log2((D)n*m/kk); int i2=min(9,max(2,(int)x2)); D b2=x2<2?q[2]*x2/2:q[i2]+(q[i2+1]-q[i2])*(x2-i2); int NP=R2+3+xs+X3*first,sg=ceil((5*(118+32*(q[1]-1)+24)+238)/(128-log2(k+24.*mu))); for(int gf=11;gf<=19;gf+=2)if(n*pow(2,-b2)+R2*2.*n/ldexp(1,gf)+n/65536.+11<=Th){
        o[{quant(kk),0}].add(c+n*w*(log2(m)+(FT-1)*(lk+log2(m)))*BF+tg+(R2+1)*ldexp(GT,gf+4)+ldexp(GT,16)+3*ldexp(GT,14)+Sz*CF+NP*Sz*CP+k*(4.*sg*1e-9+8*lk*B1),M(base+16*NP*(R2+1)+(32+nonce(gf+4))*R2+3+64*sg+8+34*cl(mu)+16*(H-1)+3+!first*50,opc(t,col,d,sg+1+t*(m-1))+R2*(1+ceil(NP/4.))+ceil(NP*(lS+1)/4.)+1+sg*1.25+2+cl(mu)+cl(H)+H/4.+5+!first*2,t*(1.7*d+w/4.+m*((first?3:9)*lk+100))+2.*NP*(lS+R2)+2*w+sg*(2*lk+100)+H/4.),[&]{return fmt("E(w%ld k%ld d%d t%ld g%d gf%d np%d sg%d Th%ld mu%ld m%d)",w,k,d,t,g,gf,NP,sg,Th,mu,m);}); break;}}}}
    if(Th>jo){if(Th>1.3*jo&&Th<(n+k0)/2)continue;
     for(int gf=7;gf<=19;gf+=2){ if(2*Th>n+k0){L dd=ceil(n/(ldexp(1,gf)-2)); if((n+k0)/2+R*dd<=Th){J("U",R,0,gf,0,4*k0,1);break;} continue;} if(foldA(n,k0,R,gf,lS)-1<=Th){J(db?"B":"J",R,R+3+X3*first,gf,0,4*k0,1);break;}}
     if((mlev||kv)&&Th<1.2*jo&&!db){L A=Th+1; int R2=cl(w+mr*6); for(int hh=8;hh<=512;hh*=2){L mu=1L<<cl((D)k0/hh),k=cd(k0,mu)*mu,H=k/mu;
       auto put=[&](char ch,L S2,D lL,L v0,D tx,int md,L e_,L rho,int ln){int nr=R2+cl(mu)-(ch=='V'),gr=ceil(5+lL),z=ceil(5+lL+log2(H+v0+4)); if(z>26)return; o[{quant(S2),0}].add(c+tg+mr*n*2*lk*BF+(nr+4)*ldexp(GT,gr)+ldexp(GT,z)+Sz*CF+(2+X3*first)*Sz*CP+tx,M(base+mr*t*8+32+16*X3*first+(32+nonce(gr))*nr+nonce(gr+2)+16*(H-1)+nonce(z)+ln*(34*R2+16),opc(t,col+8*mr,d,3)+ceil((R2+1)/2.)*(1+X3*first/2.)+3+first+nr+cl(H)+H/4.+(ch=='V'?ceil(e_/4.):ceil(16.*e_/64)+R2+cl(e_)),t*(1.7*d+w/4.+3*lk+30)+(4+2*X3*first)*lS+2*w+H/4.+(ch=='V'?t*e_*(w/16.+2)+e_*w/2.:t*(w/4.+3*log2(e_))+seedaux(3,e_,R2))),[&]{return fmt("%c(w%ld k%ld d%d t%ld g%d md%d e%ld rho%ld Th%ld mu%ld nu%ld gr%d gz%d)",ch,w,k,d,t,g,md,e_,rho,Th,mu,v0,gr,z);});};
       if(kv&&(D)A*A>1.0005*n*(k+4*mu+32)){D lL=logL(n,k+4*mu+32,A); L rho=kvrho(n,k+2*mu+15,A,cd(w+6*mr,2),LAM+1-ceil(5+lL+log2(H+20))); if(rho)put('V',2*(k+2*mu+rho-1),lL,16,(k+2*mu)*(w*(.625*CM+log2(rho)*BF)+6*lk*B1),0,rho,rho,0);}
       if(mlev&&(D)(A-8)*(A-8)>(D)n*(k+8*mu+16))for(int pr=0;pr<2-(mr||circ);pr++){L kk=k+4*mu,v0; tailT(n,kk,A,32-pr-(circ?log2(w)/2:0),&v0); if(!v0||(D)A*A<=(D)n*(k+8*mu+2*v0))continue; L rho=rho_for(n,kk,A,32-2*pr,pr,2); if(!rho)continue; L e_=pr?2*rho-1:rho,N=kk+e_-1; D nf=pr?2*sqrt(w)+1:w+2*mr;
         put('M',N,logL(n,k+8*mu+2*v0,A),v0,N*(w*CM/2+nf*log2(rho+1)*BF+3*lk*B1)+nf*rho*4*XO+((D)t*nf*rho>1500000)*t*nf*rho*CM/2,4*pr,e_,rho,(D)t*nf*rho>1500000);}}}
     if(jp&&Th<1.3*jo){int R2=first?cl(w)+mr:cl(cd(w,4)); if(R2<1)R2=1; L Jn=3+ceil(n*pow(2,128./8-32))+8,a0=Th+1-Jn; for(int gf=7;gf<=19;gf+=2){if(foldA(n,k0,R2,gf,lS)>a0)continue; int NP=R2+3+X3*first;
       for(int hh=8;hh<=512;hh*=2){L mu=1L<<cl((D)k0/hh),k=cd(k0,mu)*mu,H=k/mu,kk=k+4*mu+8; if(a0<=kk||(D)a0*a0<=(D)n*kk*1.0002||foldA(n,k,R2,gf,lS)>a0)continue; D lL=log2(n*(D)(a0-kk+1)/((D)a0*a0-(D)n*(kk-1))); int sg=ceil((5*(118+lL)+238)/(128-log2(k+24.*mu))),z=16;
        o[{quant(kk),0}].add(c+tg+(R2+1)*ldexp(GT,gf+4)+ldexp(GT,z)+3*ldexp(GT,14)+Sz*CF+NP*Sz*CP+k*(4.*sg*1e-9+8*lk*B1),M(base+16*NP*(R2+1)+(32+nonce(gf+4))*R2+3+64*sg+8+34*cl(mu)+16*(H-1)+nonce(z)+!first*50,opc(t,col,d,sg+1)+R2*(1+ceil(NP/4.))+ceil(NP*(lS+1)/4.)+1+sg*1.25+2+cl(mu)+cl(H)+H/4.+5+!first*2,t*(1.7*d+w/4.+(first?3:9)*lk+100)+2.*NP*(lS+R2)+2*w+sg*(2*lk+100)+H/4.),[&]{return fmt("K(w%ld k%ld d%d t%ld g%d gf%d np%d sg%d Th%ld mu%ld)",w,k,d,t,g,gf,NP,sg,Th,mu);});} break;}}
     if(!named||db||(mix&&first))continue;}
    if(mix&&first)continue; // mix: no name at level 0
    if(ideal){if(Th<1.1*k0)J("I",R,0,1,0,ideal*k0,1); continue;}
    if(!named||(Th>5*k0&&Th<0.97*jo)||Th>1.15*jo)continue;
    if(deep>1&&Th<4*k0&&!circ){L t0,p=deep_p(n,k0,Th+1,w,t0); if(p){int z=gz(sqrt(2.*k0)+4); D tt=c+tg+ldexp(GT,z)+Sz*CF+Sz*min(p*0.9e-9,12*lk*BF+4*CM),by=base+16*sqrt(2.*k0)+54+nonce(z)+34*cl(w)+16; auto f=[&](char ch){return fmt("%c(w%ld k%ld d%d t%ld g%d p%ld t0 %ld Th%ld)",ch,w,k0,d,t,g,p,t0,Th);}; if(p<2500)o[{quant(k0),0}].add(tt,by+16*p,[&]{return f('Q');});
      if(orc&&p>250)for(int q=0;q<4;q++)for(auto&y:sideO(quant(4*p),g)[q]){int d2=1<<q; L tp=q?ceil((2*(d2-1)*y.l2+LAM-1)/(128-log2(4.*p))):0; o[{quant(k0+4*p),0}].add(tt+y.t+d2*4*p*(5*log2(4.*p)*B1+4*XO+1.2e-9),by+y.b+16*tp,[&]{S z=f('X'); z.pop_back(); return z+fmt(" tp%ld ob%d ow%ld ok%ld od%d ot%ld oh%ld ou%ld)",tp,d2,y.w,y.k,y.d,y.tq,y.Th,(L)ceil(((d2+1)*y.T-lf(d2+1)*1.4427+LAM)/(d2*32)));});}}}
    if(named==2)continue;
    if(PR&&!first&&(w<32||w>220||c<.012*TMAX))continue;
    for(int hh=PR?16:8;hh<=(PR&&!first?64:128);hh*=2){L mu=1L<<cl((D)k0/hh),k=cd(k0,mu)*mu,H=k/mu,A=Th+1; if(k+3*mu>Th)continue; D T0=logL(n,k,A);
     if(PR&&!first&&T0>(orc?400000:120000))continue;
     for(int s=1;s<(circ||PR?3:4);s++)for(int md=0;md<5;md++){if(PR&&md==4&&(!first||n>6*k))continue; if(circ?md<1||md>3:md>0&&md<4)continue; int R=cl(w+mr*(4+2*s)),prod=md==4; D ee=s*(32-2*prod)-(md==1||md==2?log2(w):0); L e_,rho; if(prod)rho=rho_for(n,k,A,ee,1,2),e_=2*rho-1; else if(md==1||md==2)rho=e_=rho_for(n,k,A,ee,md==1?2:0,2); else rho=short_for(n,k,A,ee,md?log2(w):0,2,e_); if(!rho||(prod&&mr)||(mr&&s>1))continue; L r=rho-1,N=k+e_-1,em=min(e_,rho); if(k+3*mu+r-1>Th)continue; D e1=prod?31*s:ee,pb=128-log2((D)s*N);
      D T=min(logL(n,N,A),max(T0,max(logL(n,k+2,A),logL(n,k,Th)+log2(n))-e1+3)+LAM+3),Tt=T0<40?min(T,tailT(n,k,A,e1)):T; L S2=s*N+k+3*mu; int z=gz(H+r),ln=(D)t*(prod?2*sqrt(w):w)*em*s>1500000,rd=R+cl(mu);
      D by=base+34*rd+16*(H-1)+nonce(z)+mr*t*8*s+ln*(34*R+16),nf=prod?2.12*sqrt(w)+2:w+2*s*mr,ca=opc(t,col+8*s*mr,d,2)+ceil(seedby(md,s,e_)/64)+rd+cl(H)+H/4.+2+R+cl(e_),au=t*(1.7*d+w/2.+3*lk+3*log2(e_)+14)+seedaux(md,e_,R)+e_/4.+4*w+H/4.;
      auto tm=[&](D tn,int dd){return c+mr*n*2*s*lk*BF+tg+ldexp(GT,z)+Sz*CF+N*(w*s*CM/2+nf*s*log2(em+1)*BF+s*lk*B1)+dd*(N+tn)*((s==3?15:s+4)*lk*B1+4*s*XO)+(md==3?w*em*s*1e-9:nf*s*em*4*XO)+ln*t*nf*em*s*CM/2+!!dd*(N+tn)*(s*lk*B1+4e-9+dd*(s*CM/2+1e-9));};
      auto f=[&](char ch,int dd,L tau,L tp){return fmt("%c(w%ld k%ld d%d t%ld g%d s%d md%d e%ld rho%ld Th%ld mu%ld dd%d tau%ld tp%ld)",ch,w,k,d,t,g,s,md,e_,rho,Th,mu,dd,tau,tp);};
      if(dtree&&s*N<(dtree>1&&first?900000:70000))o[{quant(k+3*mu),quant(s*N)}].add(tm(0,0),M(by,ca,au),[&]{return f('D',0,0,0);});
      if(named<0)continue; {L tp=ceil((2*Tt+LAM+1)/pb); if(tp<=8||(circ&&tp<4000))o[{quant(S2),0}].add(tm(0,0)+tp*N*s*2e-9,M(by+16*tp,ca+tp/2.+1,au+tp*(2*lk+4)),[&]{return f('N',0,0,tp);});} if(circ)continue;
      int kb=s==2?64:32; D l2=log2((n-N+1.)/(A-N+1));
      if(orc&&T>(first?24000:40000)&&Th<jo){Acc&oa=o[{quant(S2),0}]; auto po=[&](int ov,int dd,int d2,L tau,D t0,L cells){int q=ov==3||ov==4?4:cl(d2); D x2=ov==1?(dd-1)*l2:0; if(ov==5)t0+=d2*cells*(5*log2(cells)*B1+4*XO+1.2e-9); if(ov>3)t0+=cells*8e-9; for(auto&y:sideO(quant(cells),g)[q]){if(y.t<c/200)continue; if(y.t>c*.6)break; D lf2=(dd-1)*l2+(ov==5)*(d2-1)*y.l2; L tp=lf2<=0?0:ceil((2*lf2+LAM-1)/pb);
         oa.add(t0+y.t+tp*N*s*2e-9,by+y.b+(dd+1.)/dd*x2/8+16*tp+(ov>3)*34*cl(y.w),[&]{L u=q==4?ceil((2*y.T+LAM-1)/(128-log2(y.w))):ceil(((d2+1)*(y.T+x2)-lf(d2+1)*1.4427+LAM)/(d2*kb)); S z=f('O',dd,tau,tp); z.pop_back(); return z+fmt(" ov%d ob%d ow%ld ok%ld od%d ot%ld oh%ld ou%ld)",ov,d2,y.w,y.k,y.d,y.tq,y.Th,u);});}};
       for(int dd=1;dd<=8;dd*=2){L tau=ceil(((dd+1)*T-lf(dd+1)*1.4427+LAM+1)/(dd*kb)),ce=tau*kb/32; D tn=tau*kb/32./s,t0=tm(tn,dd); if(omask&1)po(1,dd,dd,tau,t0+(N+tn)*(s*lk*B1+4e-9+dd*(s*CM/2+1e-9+4*s*XO)),ce); if(omask&2)po(2,dd,dd,0,tm(.01*N,dd),s*N);
        if(dd<8){if(omask&8)po(4,dd,1,tau,t0,ce); if(omask&16)for(int d2=2;d2<=8;d2*=2)po(5,dd,d2,tau,t0,ce);}}
       if(omask&4)po(3,1,1,0,tm(0,0),s*N);}
      for(int dd=1;dd<=32;dd*=2){L tau=ceil(((dd+1)*T-lf(dd+1)*1.4427+LAM+1)/(dd*kb)),tp=dd==1?0:ceil((2*(dd-1)*log2((n-N+1.)/(A-N+1))+LAM-1)/pb); D nb=tau*kb/8.,tt=tm(tau*kb/32./s,dd)+tp*N*s*2e-9;
       if(nb<40000)o[{quant(S2),0}].add(tt,by+nb+16*tp,[&]{return f('N',dd,tau,tp);});}}}}}
#pragma omp critical
  for(auto&kv:o)O[kv.first].join(kv.second);}
 CM_ r; for(auto&kv:O)r[kv.first]=kv.second.get();
 // drop candidates dominated by one with a smaller next table and smaller side table
 for(auto&a:r){V keep; for(auto&p:a.second){bool dom=0; for(auto&b:r){if(b.first==a.first||b.first.first>a.first.first||b.first.second>a.first.second)continue; auto q=upper_bound(b.second.begin(),b.second.end(),p.t,[](D t,const P&x){return t<x.t;}); if(q!=b.second.begin()&&(q-1)->b<=p.b){dom=1;break;}} if(!dom)keep.push_back(p);} a.second=keep;}
 return MC[4*e+fi]=r;}
V comb(const V&x,const V&y,D add,const char*sep){static vector<array<int,2>> ix; static vector<D> bb; int nb=__builtin_log2f(TMAX*1e5f)*IE+3; bb.assign(nb,1e18); ix.resize(nb);
 for(size_t i=0;i<x.size();i++)for(size_t j=0;j<y.size();j++){D t=x[i].t+y[j].t; if(t>TMAX)break; int q=max(0,(int)(__builtin_log2f((float)t*1e5f)*IE)+1); D b=x[i].b+y[j].b; if(b<bb[q])bb[q]=b,ix[q]={(int)i,(int)j};}
 V o; D m=1e18; for(int q=0;q<nb;q++)if(bb[q]<m){m=bb[q]; auto&p=x[ix[q][0]];auto&r=y[ix[q][1]]; o.push_back({p.t+r.t,m+add,p.s+fmt("=%.0f,%.3f%s",p.b,p.t,sep)+r.s});} return o;}
// e2>0: a side table waits for the last level; e2=-1: no side tables below
V&best(int e,int first,int lev,int e2){array<int,4> key={e,first,lev,e2}; auto it=MB.find(key); if(it!=MB.end())return it->second; V o=last(e,max(e2,0),first);
 if(e2>0){V z=comb(last(e2,0),best(e,first,lev,-1),circ?64:18," & "); o.insert(o.end(),z.begin(),z.end());}
 if(lev>0&&dq(e)>12000)for(auto&kv:cand(e,first)){if(kv.second.empty())continue; int s=kv.first.second; if(s&&e2)continue; V z=comb(kv.second,best(kv.first.first,0,lev-1,s?s:e2),0," "); o.insert(o.end(),z.begin(),z.end());}
 if(dtree>1&&e2>0&&lev>0&&dq(e)>40000)for(auto&kv:cand(quant(dq(e)+dq(e2)),2))if(kv.second.size()){V z=comb(kv.second,best(kv.first.first,0,lev-1,0),0," "); o.insert(o.end(),z.begin(),z.end());} // two trees on the same points at Johnson (type B)
 thin(o); return MB[key]=o;}
int main(int c,char**v){D lw=atof(v[1]);int lev=atoi(v[2]); vector<D> bud; {stringstream s(v[3]);S x;while(getline(s,x,','))bud.push_back(atof(x.c_str()));} TMAX=bud.back(); S tag; int WD=2;
 for(int i=4;i<c;i++){S a=v[i];auto p=a.find('=');S k=a.substr(0,p);D x=atof(a.c_str()+p+1);tag+=a+" ";
#define O(n) if(k==#n)n=x;
  O(GM)O(named)O(lastG)O(ideal)O(dtree)O(LAM)O(BF)O(HS)O(CM)O(CF)O(mask)O(salt)O(QN)O(WD)O(EPS)O(deep)O(GT)O(B1)O(CP)O(XO)O(circ)O(fo)O(frs)O(AX)O(jp)O(mlev)O(kv)O(FT)O(X3)O(FN)O(TF)O(orc)O(PR)O(omask)O(mix)}
 for(L t=5;t<640;t+=max(1,(t<40?1:t<80?2:t<160?4:t<320?8:16)>>TF))TS.push_back(t); for(int i=2*WD;i<=13*WD;i++)WS.push_back(llround(pow(2,i/(D)WD)));
 OFF=lw-floor(lw*QN)/QN; IE=1/log2(1+EPS); mklast(); fprintf(stderr,"CL %zu\n",CL.size()); V&f=best(quant(pow(2,lw)/32),1,lev,0); printf("FRONT 2^%g %s:",lw,tag.c_str()); for(auto&x:f)printf(" %.4f,%.0f",x.t,x.b); puts(""); for(D T:bud){P*b=0; for(auto&x:f)if(x.t<=T)b=&x; if(b)printf("W 2^%g %sT %g: %.0f %s, %.3f s: %s\n",lw,tag.c_str(),T,circ?b->b/64:b->b,circ?"calls":"B",b->t,b->s.c_str());}}
