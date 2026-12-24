// g++ -O2 -fopenmp opening.cpp -o opening
// Bytes of the flat block proof's opening at a model time. Lagrangian DP over table sizes; times are model constants.
// usage: opening places slots T1,T2,.. key=val..
//   lists=1: the retuned protocol J, with challenges of WD bytes and its last fold sent in the clear; reg=7 uses bound (j), reg=3 bound (j').
//   otherwise: one small-field row per level. For the last level the search compares the projected-quotient test with the polynomial-multiplier test.
//   LAM: bits of the round error. LO: lower end of the search for the price of the whole time, in bytes.
// In the output, J is a level of protocol J, K an inner level of R, and P or G a last level by projected quotients or by polynomial multipliers.
#include <bits/stdc++.h>
using namespace std; typedef long L; typedef double D; typedef string S;
D LAM=134,HC=33e-9,GT=33e-9,BF=.097e-9,CP=.2e-9,NB=32,DB=88,B1=.6e-9,LO=6000; int lists=0,reg=7,WD=32,RMAX=5,GM=26;
static inline D lf(D x){return lgamma(x+1);} D lc(D n,D k){return (lf(n)-lf(k)-lf(n-k))*1.4426950408889634;}
L cd(L a,L b){return (a+b-1)/b;} int cl(D x){return max(0,(int)ceil(log2(x)-1e-12));}
D lb(L n,L A,L d,L nu){return lc(n,d+nu)-lc(A-nu,d);}
L rho_for(L n,L k,L As,D e,D ex){L hi=(As-k+1)/2; if(hi<1)return 0; auto ok=[&](L rho){L N=k+rho-1; return -e*rho+lc(n,N+rho)-lc(As-rho,N)<=-(LAM+ex);};
 L prev=0; for(D x=1;;x=x*1.3+1){L y=min(hi,(L)x); if(ok(y)){L lo=prev,h=y; while(h-lo>1){L md=(lo+h)/2; if(ok(md))h=md; else lo=md;} return h;} prev=y; if(y==hi)return 0;}}
L short_for(L n,L k,L A,D ee,D ex,L&e){L r0=rho_for(n,k,A,ee,ex); e=r0; if(A-1<k+2)return r0; L em=ceil((lb(n,A,k,1)+LAM+ex+2)/ee); if(em<2||(r0&&em>=r0))return r0; L N=k+em-1,hi=min(2*em-1,A-N); if(hi<=em)return r0;
 auto ok=[&](L rho){return lb(n,A,N,rho)-ee*rho<=-(LAM+ex+1);}; L prev=em,f=0; for(D x=1;;x=x*1.4+1){L y=min(hi,em+(L)x); if(ok(y)){L lo=prev,h=y; while(h-lo>1){L md=(lo+h)/2; if(ok(md))h=md; else lo=md;} f=h;break;} prev=y; if(y==hi)break;}
 if(!f)return r0; L om=f-1-em; if(om>0&&(lb(n,A,k+om,2*om+1)-ee*(em+om)>-(LAM+ex+4+log2(om))||lb(n,A,k+1,3)-ee*(em+1)>-(LAM+ex+4)))return r0; e=em; return f;}
L deep_p(L n,L k,L a,L w,L&t0){L d=k-1,m=a-d; if(m<2)return 0; D l1=LAM-8; auto ok=[&](L t){return lb(n,a,d,t)-32.*t<=-(l1+1.7);}; L prev=0,f=0; for(D x=1;;x=x*1.3+1){L y=min(m,(L)x); if(ok(y)){L lo=prev,h=y; while(h-lo>1){L md=(lo+h)/2; if(ok(md))h=md; else lo=md;} f=h;break;} prev=y; if(y==m)return 0;} t0=f;
 L r=t0-1,mp=min(2*r+1,m),mq=min(m,2*r+28); D T0=lc(n,k)-lc(a,k),T1=lc(n,d+mp)-lc(a,d+mp)+32.*(r+1-mp),o=2*log2(n)-1+32.*r+lb(n,a,d,r),q=r+2<=m?lc(n,d+mq)-lc(a-r-2,m-mq)+32.*(2*r-mq+28)+2*log2(mq):1e18,p=100;
 for(int i=0;i<3;i++){auto b=[&](D x){return 128-log2(x+2*p+w/4+1);}; p=max(max((2*T0+2*l1+LAM+4)/b(d),(2*T1+2*l1+LAM+4)/b(d+2*r)),min((o+l1+LAM+5)/b(r),(q+log2(p+1)+l1+LAM+5)/b(mq)));} return ceil(p);}
// path bytes: NB a node, siblings by the mean
D pathb(D n,int t){D s=0,x=n; auto u=[&](D y){return y*(1-pow(1-1/y,t));}; while(x>1){D y=ceil(x/2),c=x>64.*t?t-t*(t-1)/x*.5:2*u(y)-u(x); s+=c*NB; x=y;} return s+32;}
D ct(D w,D n,D K){return n*(w*log2(K)*BF+(ceil(4*w/DB)+1)*HC);}
int nonce(int g){return g<=10?0:(g-6+7)/8;}
D ja(D n,D k,D Lm){return (n+sqrt(n*n+4*Lm*n*(k-1)*(Lm+1)))/(2*(Lm+1))+1;} // least a with Johnson list <= Lm
struct R{D c,b,t;S s;D nx=0,b0=0,t0=0;S s0;}; D LM; int QN=5; map<pair<int,int>,R> MEM; int quant(D s){return ceil(QN*log2(s)-1e-9);} D dq(int e){return pow(2,e/(D)QN);}
S fmt(const char*f,...){char b[400];va_list a;va_start(a,f);vsnprintf(b,400,f,a);va_end(a);return b;}
struct C{L k,n,t,g,Th,e,rho,mu;int ty;D pb;}; vector<C> CL;
void mklast(){set<L> ks; for(D x=32;x<2600;x*=1.04){L u=1L<<max(2,cl(x)-4); ks.insert(cd(x,u)*u);} vector<L> kv(ks.begin(),ks.end());
#pragma omp parallel for schedule(dynamic)
 for(size_t i=0;i<kv.size();i++){L k=kv[i]; vector<C> o; for(int t=7;t<30;t++)for(int g=14;g<=GM;g++)for(D a:{1.3,1.4,1.5,1.6,1.7,1.8,1.9,2.,2.1,2.2,2.35,2.5,2.7,2.9}){L Th=a*k; D n=ceil(Th*pow(2,(LAM-g+.001)/t)); if(n>3e7||n<30*k)continue; D pb=pathb(n,t);
   {L t0,p=deep_p(n,k,Th+1,256,t0); if(p&&p<k)o.push_back({k,(L)n,t,g,Th,p,t0,0,1,pb});}
   {L e,rho=short_for(n,k,Th+1,32,-8,e); if(rho){D bb=1e18;int bm=0; for(int q=1;q<10;q++){L mu=1<<q; if(k%mu||k+3*mu+rho-2>Th)break; D b=12*mu+16*(k/mu)+32*q; if(b<bb)bb=b,bm=q;} if(bm)o.push_back({k,(L)n,t,g,Th,e,rho,1L<<bm,0,pb});}}}
#pragma omp critical
  CL.insert(CL.end(),o.begin(),o.end());}}
R last(D Sz){R r={1e18,0,0,""}; if(Sz<40000){D b=4*Sz; r={b,b,0,fmt("clear(%.0f)",b)};}
 for(auto&x:CL){L w=ceil(Sz/x.k); if(w>400||w<8)continue; D b,t; int Rr=cl(w);
  if(!x.ty)b=4*(x.k+x.e-1)+4*(x.k+3*x.mu-4)+16*(x.k/x.mu-1)+32*(Rr+cl(x.mu))+2-8*x.t; else{D bb=1e9; for(int q=1;q<8;q++)bb=min(bb,16.*(cd(x.k,1<<q)-1+(1<<q)-1)+32*q); b=16*x.e+4*(x.k-1)+bb+32*Rr+2-4*x.t;}
  b+=x.t*4*w+x.pb+nonce(x.g); t=ct(w,x.n,x.k)+ldexp(GT,x.g)+(x.ty?Sz*x.e*.9e-9:0); D cc=b+LM*t; if(cc<r.c)r={cc,b,t,fmt("%c(w%ld k%ld n%ld t%ld g%ld e%ld rho%ld Th%ld mu%ld)=%.0f,%.3f","GP"[x.ty],w,x.k,x.n,x.t,x.g,x.e,x.rho,x.Th,x.mu,b,t)};} return r;}
// best (t,g,n) for a threshold function A(n); cost bytes t*col+paths
template<class F>bool inner(D w,D K,F A,D&b,D&tm,int&bt,int&bg,D&bn){D best=1e18; for(int g=14;g<=GM;g++){if(LM*ldexp(GT,g)>1500||(LM*ldexp(GT,g)<40&&g<GM))continue; D pc=1e18; int up=0; for(int t=8;t<160;t++){D q=pow(2,-(LAM-g+.001)/t),lo=K*1.5,hi=min(2.2e8,K*20000); if(A(hi)>q*hi)continue; if(A(lo)<=q*lo)break; for(int i=0;i<22;i++){D md=sqrt(lo*hi); (A(md)<=q*md?hi:lo)=md;} D n=hi,T=ct(w,n,K)+ldexp(GT,g); if(LM*T>best)continue; D B=t*4*w+pathb(n,t)+nonce(g),c=B+LM*T; if(c<best)best=c,b=B,tm=T,bt=t,bg=g,bn=n; if(c>pc&&++up>2)break; pc=c;}} return best<1e18;}
R best(D Sz,int l);
R bq1(int e,int l){auto k=make_pair(e,l); auto it=MEM.find(k); if(it!=MEM.end())return it->second; return MEM[k]=best(dq(e),l);}
R bq(D Sz,int l){l=l>1?2:l; int e=quant(Sz); R a=bq1(e,l),b=bq1(e-1,l); D x=e-QN*log2(Sz); if(a.c>1e17||b.c>1e17)return a; a.c+=x*(b.c-a.c); a.b+=x*(b.b-a.b); a.t+=x*(b.t-a.t); return a;}
R ex(D Sz,int l){R r=best(Sz,l); if(r.nx){R u=ex(r.nx,min(l+1,2)); r.b=r.b0+u.b; r.t=r.t0+u.t; r.s=r.s0+u.s;} return r;}
R best(D Sz,int l){R r=l?last(Sz):R{1e18,0,0,""}; if(l>5||Sz<(lists?3000:60000))return r; int c=WD/4,lS=cl(Sz); vector<int> ws;
 if(!l)ws={32,64,128,256}; else if(lists)for(int q=2;q<=RMAX;q++)ws.push_back(c<<q); else ws={16,20,32,44,48,64,72,88,96,108,128,132};
 for(int w:ws){D K=ceil(Sz/w); if(K<64)continue; D b,tm,n; int t,g;
  if(lists){int Rr=l?cl(w/c):cl(w); for(int mg:{3,4,6,8,12,16,32,64,128,256}){auto E=[&](D n){return reg==7?7*log2(mg+.5)+2*log2(n)-log2(3.)-1.5*log2(K/n):log2(8/3.)+3*log2(mg+.5)+2*log2(n)-log2(K);};
    for(int gf:{4,12,16,18,20,22}){D k=K; auto A=[&](D n){return E(n)-gf>8*WD-LAM-.01?1e18:(1+.5/mg)*sqrt(n*k)+1;}; if(!inner(w,k,A,b,tm,t,g,n))continue; int X=max(4,(int)LAM-127);
     b+=WD*2*Rr+Rr*nonce(gf)+WD+nonce(4); tm+=Rr*ldexp(GT,gf); if(!l)b+=530*nonce(X+1),tm+=1100*ldexp(GT,X)+Sz*CP*2*(WD/16.); D nx=c*K;
     R u=bq(nx,l+1); if(u.s[0]=='c')b-=WD*(t+1); D cc=b+LM*tm+u.c; if(cc<r.c){S z=fmt("J(w%d k%.0f n%.0f t%d g%d m%d gf%d)=%.0f,%.3f ",w,k,n,t,g,mg,gf,b,tm); r={cc,b+u.b,tm+u.t,z+u.s,nx,b,tm,z};}}} continue;}
  int Rr=cl(w/4.);
  for(int gf:{14,15,16,17,18,19,20,21}){if(LM*ldexp(GT,gf)*(Rr+1)>500||(LM*ldexp(GT,gf)*(Rr+1)<50&&gf<21))continue; D bud=ldexp(1,gf-(int)(LAM-128)); for(D lJ:{5.,7.,9.}){int tau=Rr+3; D x=3*lJ+tau*log2(lS-1.),u=x<0?1:ceil(pow(2,(x+3*log2(Rr/3.))/(Rr+3))),Dd=x<0?1:ceil(pow(2,(x-Rr*log2(u))/3))+1,rem=bud-Dd-u-Rr-3; if(rem<8)continue;
    for(int H=16;H<=256;H*=2){D mu=ldexp(1,cl(K/H)),k=ceil(K/mu)*mu,N1=k+4*mu+7; if(mu<2)continue;
     auto A=[&](D n){D a=ja(n,k,pow(2,lJ))+Rr*n/rem; return max(a,ja(n,N1,512))+n/65536+11;}; if(!inner(w,k,A,b,tm,t,g,n))continue;
     int np=tau+3*!l; b+=16*np*(Rr+1)+32*Rr+(Rr+1)*nonce(gf); tm+=(Rr+1)*ldexp(GT,gf)+np*Sz*CP*(l?3:1); if(!l)b+=530*nonce(LAM-126),tm+=1100*ldexp(GT,LAM-127);
     int t3=ceil((5*(LAM-15+9)+2*(LAM-15))/(128-log2(N1+16*mu))); b+=64*t3+32*cl(mu)+16*(k/mu-1)+6+(l>0)*32; tm+=3*ldexp(GT,16)+k*(4*t3*1e-9+8*log2(k)*B1); D nx=N1;
     R v=bq(nx,l+1); D cc=b+LM*tm+v.c; if(cc<r.c){S z=fmt("K(w%d k%.0f n%.0f t%d g%d gf%d np%d t3 %d H%.0f A%.0f)=%.0f,%.3f ",w,k,n,t,g,gf,np,t3,k/mu,A(n),b,tm); r={cc,b+v.b,tm+v.t,z+v.s,nx,b,tm,z};}}}}}
 return r;}
int main(int c,char**v){D pl=atof(v[1]),sl=atof(v[2]); vector<D> bud; {stringstream s(v[3]);S x;while(getline(s,x,','))bud.push_back(atof(x.c_str()));} S tag;
 for(int i=4;i<c;i++){S a=v[i];auto p=a.find('=');S k=a.substr(0,p);D x=atof(a.c_str()+p+1);tag+=a+" ";
#define O(n) if(k==#n)n=x;
  O(LAM)O(LO)O(lists)O(reg)O(WD)}
 if(!lists)mklast(); D Sz=ceil(pl/512)*1024*sl; for(D T:bud){D lo=LO/T,hi=9e4/T; R a,b; a.b=0;b.b=0; for(int i=0;i<9;i++){LM=sqrt(lo*hi); MEM.clear(); R r=ex(Sz,0); if(r.t>T)lo=LM,a=r; else hi=LM,b=r;} D ib=a.b&&a.t>b.t?b.b+(a.b-b.b)*(T-b.t)/(a.t-b.t):b.b; printf("%g %g %sT %g: %.0f (interp %.0f) B %.3f s: %s\n",pl,sl,tag.c_str(),T,b.b,ib,b.t,b.s.c_str()); fflush(stdout);}}
