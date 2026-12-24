// g++ -O2 -std=c++17 -fopenmp certificate.cpp -o certificate; cut -d' ' -f1-11 layers.txt | ./certificate | sort -n
// Certificate for the staggered test. Logs are int64 in units of 2^-30 bit, rounded outward; sums are 128-bit integers, rounded up.
// stdin rows: id n k L A e e' c' l0 l1 l2.
#include <bits/stdc++.h>
using namespace std; typedef long long I; typedef unsigned __int128 U; typedef long double R;
const I S=1LL<<30, NEG=-(1LL<<60); I up(R x){return (I)ceill(x*S)+2;} I dn(R x){return (I)floorl(x*S)-2;}
unsigned long long tab[1024];
struct Acc{I ref=NEG;U a=0;void add(I x){if(x<NEG/2)return;I ip=x>>30;if(ip>ref){I s=ip-ref;a=a?(s>126?1:(a>>s)+1):0;ref=ip;}I s=ref-ip;a+=s>81?1:((((U)tab[(x>>20)&1023])<<40)>>s)+1;}
 I lg(){return a?up(log2l((R)a))+(ref-80)*S+64:NEG;}};
I sum(initializer_list<I>v){Acc a;for(I x:v)a.add(x);return a.lg();}
struct Sh{R n;int k,L,A,ep,cp,d,Ab;vector<I>fu,fd,nu;I q1,LS;
 Sh(R n,int k,int L,int A,int ep,int cp):n(n),k(k),L(L),A(A),ep(ep),cp(cp),d(k-1),Ab(A-k+1),fu(A+3,0),fd(A+3,0),nu(A+3,0){for(int i=1;i<A+3;i++)fu[i]=fu[i-1]+up(log2l(i)),fd[i]=fd[i-1]+dn(log2l(i)),nu[i]=nu[i-1]+up(log2l(n-i+1));q1=up(-log2l(1-exp2l(-L)));LS=L*S;}
 I Cn(int j){return nu[j]-fd[j];} I Cd(int a,int b){assert(b>=0&&a>=b);return max(0LL,fd[a]-fu[b]-fu[a-b]);}
 I b(int v){return Cn(d+v)-Cd(A-v,d);} I w(int s,int i,int u){return Cn(u)-s*(i+u)*LS;}
 I Lc(int i,int u){int top=min(2*i+1,Ab-u);I m=1LL<<62;for(int t=0;t<6;t++){int j=max(top-t,i+1),g=2*i+1-j;m=min(m,g*LS+(g?q1:0)+Cn(d+j)-Cd(A-u,d+j));}return m;}
 I pairs(int e,I mu,vector<int>&Um){int s=Um.size();vector<int>X{0};for(double x=1;x<k;x=max(x+1,x*1.3))X.push_back((int)x);X.push_back(k);int nb=X.size();
  vector<int>ul{0,1,2,3,4,6,8,11,14,18,22,26,30,34,38,44,52,64,80,120,200,400,1<<20};vector<vector<int>>Uc(s);vector<vector<I>>Wc(s),Ft(s);vector<vector<vector<I>>>Fc(s);
  for(int i=0;i<s;i++){vector<Acc>t(nb);for(int c=0;ul[c]<=Um[i];c++){int hi=min(ul[c+1]-1,Um[i]);Uc[i].push_back(hi);Acc a;vector<Acc>f(nb);for(int u=ul[c];u<=hi;u++){I x=min(w(1,i,u)-mu,0LL);a.add(x);for(int B=0;B<nb;B++){I y=x+Cn(k+2*i-X[B])-Cd(A-u-X[B],k+2*i-X[B]);f[B].add(y);t[B].add(y);}}
    Wc[i].push_back(a.lg());Fc[i].push_back({});for(auto&y:f)Fc[i].back().push_back(y.lg());}for(auto&y:t)Ft[i].push_back(y.lg());}
  vector<I>Wt;for(int i=0;i<s;i++){Acc a;for(I y:Wc[i])a.add(y);Wt.push_back(a.lg());}assert(nb<=64);Acc P;I v[2][32];
  for(int i=0;i<s;i++)for(int h=0;h<=i;h++)for(int t=0;t<=d+i+h;t++){int D=(t+k/2)%(d+i+h+1),im=d+i+h-D;if(D<i)continue;I pr=-min(D,e)*LS,ub=S+Ft[i][0]+Ft[h][0];
    for(int z=0;z<2;z++){int a=z?h:i,c=z?i:h,j=max(2*D-a+1,0),o=A-Um[c]-im;if(o>=j)ub=min(ub,Ft[a][0]+Cn(j)-Cd(o,j));}
    if(((ub+pr)>>30)<P.ref-50){P.add(ub+pr);continue;}
    {I cm=NEG;for(int B=0;B<nb&&X[B]<=im;B+=4){int ym=B+4<nb?min(X[B+4]-1,im):im;I m=S+min(Cn(X[B])+Ft[i][B]+Ft[h][B],Ft[i][0]+Ft[h][0]);   // coarse classes: one range of u', every fourth bound on common points
      for(int z=0;z<2;z++){int a=z?h:i,c=z?i:h,j=max(2*D-a+1,0),j2=max(k+2*c-D-j,0),u=Um[c],o=A-u-ym;if(o>=j){I m1=Ft[a][0]+Cn(j)-Cd(o,j);m=min(m,m1);m=min(m,S+m1+Cn(j2)-Cd(A-u-j,j2)+Wt[c]);}}cm=max(cm,m);}
     if(((cm+pr)>>30)<P.ref-50){P.add(cm+pr+4*S);continue;}}
    for(int B=0;B<nb&&X[B]<=im;B++){int ym=B+1<nb?min(X[B+1]-1,im):im;I mx[2]={1LL<<62,1LL<<62};
     for(int z=0;z<(i==h?1:2);z++){int a=z?h:i,c=z?i:h,j=max(2*D-a+1,0),j2=max(k+2*c-D-j,0);mx[z]=NEG;
      for(size_t q=0;q<Uc[c].size();q++){int u=Uc[c][q],o=A-u-ym;I m=S+min(Cn(X[B])+Ft[a][B]+Fc[c][q][B],Ft[a][0]+Fc[c][q][0]);
       if(o>=j){I m1=Ft[a][0]+Cn(j)-Cd(o,j);m=min(m,m1);m=min(m,S+m1+Cn(j2)-Cd(A-u-j,j2)+Wc[c][q]);}v[z][q]=m;mx[z]=max(mx[z],m);}}
     int z=mx[1]<mx[0];for(size_t q=0;q<Uc[z?i:h].size();q++)P.add(v[z][q]+pr);}}
  return P.lg()-e*LS;}
 // returns lg eps_1 (or +inf); out = description
 I cert(int e,R l0,R l1,R l2,string&out,int mg){char bf[600];R t=1-exp2l(l2-(R)cp*L);if(t<=0){out="claim gap";return -NEG;}I mu=dn(log2l(t/3.07)-l2),eps=dn(-l1-3),be=mu+eps,sh=dn(-l1-4.01),eL=e*LS;
  int rho=1;while(rho<=Ab&&b(rho)-2*rho*LS-mu>sh)rho++;if(rho>Ab||rho>e){out="no rho";return -NEG;}int r=rho-1,r1=0;while(r1<rho&&w(1,0,r1)>sh)r1++;
  int n0=min(rho,max(0,Ab-ep)),r2=n0;while(r2<rho&&Cn(A)-(r2+Ab)*LS-mu>sh)r2++;I gA=up(exp2l(2-(R)L*e/2)),p2=up(log2l(d+2*r+1))+gA-eL,p3=up(log2l(2*d+3*rho+1))+gA-2*eL;
  Acc s0,s1,bb,pre;int top=min(r,Ab-2);for(int v=0;v<=top;v++){if(v<r1)s0.add(b(v+2));else{pre.add(b(v+2));s1.add(pre.lg()+b(v+2)-v*LS);}}
  for(int v=n0;v<r2;v++)bb.add(Cn(A)+max(0LL,2*v+1-Ab>0?q1+(2*v+1-Ab)*LS:0)-(v+Ab)*LS);
  I S0=s0.lg()+2*q1-eL-be,S1=s1.lg()+S+3*q1+p3-2*be,B=bb.a?2*bb.lg()+p2-2*be:NEG,tH=(dn(-l0-2)-p3)/3+be-mg*S,tW=min(mu-4*S,sh-6*S);
  auto cl=[&](int i,int u){int j=max(0,k+2*i-e);return w(2,i,u)+Cn(j)-Cd(A-u,j);};vector<int>Um;
  for(int i=0;i<=r;i++){int m=-1;for(int u=0;i+u<=r&&k+2*i+u<=A;u++)if(w(1,i,u)>tW||Lc(i,u)+w(2,i,u)>tH||cl(i,u)-mu>sh-8*S)m=u;if(m<0)break;Um.push_back(m);}
  Acc Om,CL,hu;I mw=NEG;for(int u=0;u<=r;u++){I m=NEG;for(int i=0;i+u<=r;i++)if(i>=(int)Um.size()||u>Um[i])Om.add(Lc(i,u)+w(2,i,u)),CL.add(cl(i,u)),m=max(m,w(1,i,u));hu.add(m);mw=max(mw,m);}
  I H=Om.a?3*(Om.lg()-be)+p3:NEG,g1=sum({-eL,w(1,0,r1),w(1,0,n0),hu.lg(),eps+up(log2l(5)),b(rho)-2*rho*LS-mu,r2<rho?Cn(A)-(r2+Ab)*LS-mu:NEG,CL.lg()-mu}),g2=sum({mu+up(log2l(3)),mw,-cp*LS});
  I rest=sum({S0,S1,B,H,S-eL/2}),P=rest>dn(-l0)||g1>dn(-l1)?0:pairs(e,mu,Um)-eps,e1=sum({rest,P});auto f=[](I x){return max(-(double)x/S,-99999.);};auto g=[&](I x){return min(f(x),99999.);};
  snprintf(bf,600,"e %d rho %d r1 %d n0 %d r2 %d low %d,%d | S0 %.0f S1 %.0f B %.0f H %.0f P %.1f | eps1 %.2f g1 %.3f g2 %.3f",e,rho,r1,n0,r2,(int)Um.size()-1,Um[0],g(S0),g(S1),g(B),g(H),g(P),g(e1),g(g1),g(g2));out=bf;
  return g1>dn(-l1)||g2>dn(-l2)?-NEG:e1;}
 I best(int e,R l0,R l1,R l2,string&o){I m=-NEG+1;for(int mg:{30,9,5}){string s;I x=cert(e,l0,l1,l2,s,mg);if(x<m)m=x,o=s;if(m<=dn(-l0))break;}return m;}};
int main(){for(int i=0;i<1024;i++)tab[i]=(unsigned long long)ceill(exp2l(40+(i+1)/1024.L))+1;vector<array<R,11>>r;array<R,11>x;while(cin>>x[0]){for(int i=1;i<11;i++)cin>>x[i];r.push_back(x);}
 #pragma omp parallel for schedule(dynamic)
 for(size_t i=0;i<r.size();i++){auto&y=r[i];Sh s(y[1],y[2],y[3],y[4],y[6],y[7]);string o;int e=y[5];I m=s.best(e,y[8],y[9],y[10],o);bool ok=m<=dn(-y[8]);
  #pragma omp critical
  {printf("%d k %d L %d A %d need %.2Lf %.2Lf %.2Lf %s margin %.1f | %s\n",(int)y[0],s.k,s.L,s.A,y[8],y[9],y[10],ok?"OK":"MISS",-(double)m/S-(double)y[8],o.c_str());fflush(stdout);}}}
