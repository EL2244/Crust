// Finds the largest mass at the two ends of an even distribution on [-X, X] whose Fisher information after noise is at most J.
// Build: g++ -O2 _joint_engines_solver.cpp -lquadmath. Use: a.out RATIO LOG2_J X GRID_FACTOR. Give all four. The line that begins LAW, less that word, is a line of _joint_engines_laws.txt or _joint_engines_frazil.txt. With a fifth argument it prints only the least information on [-X, X].
// The search for the mass ends within TOL bits of the level, read from the environment (0.15 if it is not set).
#include <quadmath.h>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
using namespace std; typedef __float128 Q;
struct dd{double h,l; dd(double a=0,double b=0):h(a),l(b){} dd(Q x){h=(double)x;l=(double)(x-(Q)h);} Q q()const{return (Q)h+(Q)l;}};
static inline dd qs(double a,double b){double s=a+b;return dd(s,b-(s-a));}
static inline dd operator+(dd a,dd b){double s=a.h+b.h,v=s-a.h,e=(a.h-(s-v))+(b.h-v);double t=a.l+b.l,w=t-a.l,f=(a.l-(t-w))+(b.l-w);e+=t;dd r=qs(s,e);r.l+=f;return qs(r.h,r.l);}
static inline dd operator-(dd a){return dd(-a.h,-a.l);} static inline dd operator-(dd a,dd b){return a+(-b);}
static inline dd operator*(dd a,dd b){double p=a.h*b.h,e=fma(a.h,b.h,-p);e+=a.h*b.l+a.l*b.h;return qs(p,e);}
Q al,ab,sb; vector<Q> g,wg; 
Q ph(Q d){return expq(-d*d/(2*ab))/sqrtq(2*M_PIq*ab);}
void col(Q x,vector<Q>&K,vector<Q>&A){int M=g.size();K.resize(M);A.resize(M);for(int j=0;j<M;j++){Q a=ph(g[j]-x),b=ph(g[j]+x);K[j]=(a+b)/2;A[j]=(a*(g[j]-(g[j]-x)/ab)+b*(g[j]-(g[j]+x)/ab))/2;}}
int N,M; vector<Q> xs,w; vector<vector<Q>> K,A; vector<Q> f,a,psi;
Q evalJ(const vector<Q>&ww){f.assign(M,0);a.assign(M,0);psi.assign(M,0);for(int i=0;i<N;i++)for(int j=0;j<M;j++){f[j]+=ww[i]*K[i][j];a[j]+=ww[i]*A[i][j];}Q J=0;for(int j=0;j<M;j++){psi[j]=a[j]/f[j];J+=wg[j]*a[j]*psi[j];}return J;}
Q grad(const vector<Q>&k,const vector<Q>&aa,Q s=1){Q r=0;for(int j=0;j<M;j++)r+=wg[j]*(2*s*aa[j]*psi[j]-s*s*psi[j]*psi[j]*k[j]);return r;}
// minimise J - lam w0 - t sum log w, sum w = 1
Q newton(Q lam,Q t,int maxit){Q J=0;for(int it=0;it<maxit;it++){J=evalJ(w);vector<vector<dd>> B(N,vector<dd>(M));vector<Q> gr(N);
  for(int i=0;i<N;i++){for(int j=0;j<M;j++)B[i][j]=dd(sqrtq(2*wg[j]/f[j])*(A[i][j]-psi[j]*K[i][j])*w[i]);gr[i]=(grad(K[i],A[i])-(i==0?lam:0))*w[i]-t;}
  vector<vector<dd>> H(N,vector<dd>(N));for(int i=0;i<N;i++)for(int k=0;k<=i;k++){dd s;for(int j=0;j<M;j++)s=s+B[i][j]*B[k][j];if(i==k)s=s+dd(t);H[i][k]=s;}
  vector<Q> dg(N);bool ok=true;for(int i=0;i<N;i++){for(int k=0;k<=i;k++){dd s=H[i][k];for(int j=0;j<k;j++)s=s-H[i][j]*H[k][j];if(i==k){Q v=s.q();if(v<=0){v=t;ok=false;}dg[i]=sqrtq(v);H[i][i]=dd(dg[i]);}else H[i][k]=dd(s.q()/dg[k]);}}
  auto solve=[&](vector<Q> b){for(int i=0;i<N;i++){Q s=b[i];for(int j=0;j<i;j++)s-=H[i][j].q()*b[j];b[i]=s/dg[i];}for(int i=N-1;i>=0;i--){Q s=b[i];for(int j=i+1;j<N;j++)s-=H[j][i].q()*b[j];b[i]=s/dg[i];}return b;};
  vector<Q> u=solve(gr),v=solve(w);Q wu=0,wv=0;for(int i=0;i<N;i++){wu+=w[i]*u[i];wv+=w[i]*v[i];}Q nu=-wu/wv;vector<Q> d(N);Q dec=0;for(int i=0;i<N;i++){d[i]=-(u[i]+nu*v[i]);dec-=d[i]*gr[i];}
  Q st=1;for(int i=0;i<N;i++)if(d[i]<0)st=min(st,(Q)(-0.97Q/d[i]));
  Q obj0=J-lam*w[0];for(int i=0;i<N;i++)obj0-=t*logq(w[i]);
  for(int ls=0;ls<40;ls++){vector<Q> nw(N);for(int i=0;i<N;i++)nw[i]=w[i]*(1+st*d[i]);Q o=evalJ(nw)-lam*nw[0];for(int i=0;i<N;i++)o-=t*logq(nw[i]);if(o<=obj0-0.01Q*st*dec||dec<1e-3Q*t){w=nw;break;}st/=2;}
  Q s=0;for(auto&z:w)s+=z;for(auto&z:w)z/=s; if(dec<0.02Q*t)break;}
  return evalJ(w);}
int main(int c,char**v){Q G=atof(v[1]),tau=powq(2,atof(v[2])),X=atof(v[3]);Q hf=c>4?atof(v[4]):0.4;al=G/(1+G);ab=1-al;sb=sqrtq(ab);X*=sqrtq(al);
  Q hg=0.3Q*sb;for(Q y=0;y<X+13*sb;y+=hg){g.push_back(y);wg.push_back(y==0?hg:2*hg);}M=g.size();
  Q h=hf*sb;{Q x=X;while(x>h/2){xs.push_back(x);Q d=(X-x)/sb;Q fac=(hf>0.2&&d<9)?0.5Q:(hf>0.2&&d<14)?0.75Q:1;x-=h*fac;}xs.push_back(0);}N=xs.size();K.resize(N);A.resize(N);for(int i=0;i<N;i++)col(xs[i],K[i],A[i]);
  w.resize(N);Q s=0;for(int i=0;i<N;i++){w[i]=expq(-xs[i]*xs[i]/(2*al))*(xs[i]==0?1:2);s+=w[i];}for(auto&z:w)z/=s;
  Q J=evalJ(w);Q t=max(J,tau)/N;Q tend=tau*1e-3Q/N;Q lam=0;
  while(true){J=newton(lam,t,25);if(t<=tend)break;t=max(tend,min(t/8,max(J/N/4,t/64)));}
  Q Jmin=J; Q best=1e30Q; vector<Q> bw=w; auto dump=[&](vector<Q>&u){printf("LAW %s %s %s %s",v[1],v[2],v[3],v[4]);printf(" %d",(int)u.size());for(auto z:u)printf(" %.11e",(double)z);evalJ(u);for(auto z:psi)printf(" %.13e",(double)z);printf("\n");}; 
  auto cert=[&](){ // bound on end mass from psi of the present point, scale s
    evalJ(w);int F=8*N;vector<Q> t1(F+1),t2(F+1);vector<Q> k,aa;for(int i=0;i<=F;i++){col(X*i/F,k,aa);Q p=0,r=0;for(int j=0;j<M;j++){p+=wg[j]*2*aa[j]*psi[j];r+=wg[j]*psi[j]*psi[j]*k[j];}
      if(getenv("DELTA")){Q dl=atof(getenv("DELTA")),x=X*i/F;auto P=[&](Q y,int e){Q s=0;for(int j=0;j<M;j++){Q u=ph(g[j]-y),v=ph(g[j]+y);s+=wg[j]/2*(e==1?psi[j]*(u-v):psi[j]*psi[j]*(u+v));}return s;};Q ep=expq(x*dl-al*dl*dl/2),em=expq(-x*dl-al*dl*dl/2);p=(ep*P(x-al*dl,1)-em*P(x+al*dl,1))/dl;r=(ep*P(x-al*dl,2)+em*P(x+al*dl,2)+2*r)/4;}
      t1[i]=p;t2[i]=r;}
    Q b=1e30Q;for(Q sc=0.25Q;sc<4;sc*=1.03Q){Q mn=1e30Q;for(int i=0;i<=F;i++)mn=min(mn,sc*t1[i]-sc*sc*t2[i]);Q top=sc*t1[F]-sc*sc*t2[F];if(tau-mn<0)return (Q)0;if(top>mn)b=min(b,(tau-mn)/(top-mn));}return b;};
  if(c>5){printf("log2Jmin %.3f log2w0 %.3f\n",(double)log2q(Jmin),(double)log2q(w[0]));return 0;}
  if(Jmin>tau){dump(w);Q b=cert();printf("G %g tau %g X %g N %d infeasible log2Jmin %.2f cert %.2f\n",(double)G,atof(v[2]),atof(v[3]),N,(double)log2q(Jmin),b>0?(double)log2q(b):-999.0);return 0;}
  // search lam so that J = tau
  Q tol=getenv("TOL")?atof(getenv("TOL")):0.15,lo=-1,hi=-1;lam=tau/w[0]/16;Q eta=w[0];
  for(int it=0;it<14;it++){J=newton(lam,tend*30,30);J=newton(lam,tend,30);if(J<=tau){eta=max(eta,w[0]);lo=lam;}else hi=lam;Q b=cert();if(b<best){best=b;bw=w;}
    if(fabsq(log2q(J/tau))<tol)break; if(lo<0)lam/=4;else if(hi<0)lam*=4;else lam=sqrtq(lo*hi);}
  dump(bw);int cnt=0;for(auto z:w)if(z>eta/2)cnt++;
  printf("G %g tau %g X %g N %d log2Jmin %.2f log2J %.2f log2eta %.2f cert %.2f heavy %d\n",(double)G,atof(v[2]),atof(v[3]),N,(double)log2q(Jmin),(double)log2q(J),(double)log2q(w[0]),(double)log2q(best),cnt);}
