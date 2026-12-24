// g++ -O2 -std=c++17 -o live_responses live_responses.cpp
// Bound Lambda on the mean count of live responses at twelve named levels of the priced towers, Q = 2^32, one repetition (floats; all (d,u) for nu<=400, grid above), beside the packing bounds; eps1, grinding at zeta.
#include <bits/stdc++.h>
using namespace std; typedef long L; typedef long double D;
D lc(D n,D k){return (lgammal(n+1)-lgammal(k+1)-lgammal(n-k+1))/logl(2);}
D lJ(L n,L A,L k){if(A<k)return 1e9; D b=lc(n,k)-lc(A,k),den=n+k-1-2*A; L j0=den>0?max(0.L,floorl(((D)n*(k-1)-(D)A*A)/den)+1):0; for(L u:{0,1,2,3,4,6,8,12,16,24,32}){L j=j0+u; if(j>=k)break; D dd=(D)(A-j)*(A-j)-(D)(n-j)*(k-1-j); if(dd>0)b=min(b,lc(n,j)-lc(A,j)+log2l((n-j)*(D)(A-k+1)/dd));} return b;}
D la(D a,D b){if(a<b)swap(a,b);return a+log2l(1+exp2l(b-a));}
int main(){struct R{L k,n,A,pr,e,rho,mu;}; vector<R> rs={{933888,6029312,1166695,0,90902,129785,16384},{34816,253440,43778,0,3577,5195,512},{233472,1892352,298025,0,24857,36002,4096},{233472,737280,306424,1,46029,23015,4096},{6144,57728,8122,0,684,977,256},{819200,19464192,1216512,0,118505,177652,32768},{5632,344064,8534,0,1054,1777,256},{2944,311296,4864,0,609,1038,128},{4864,765952,8292,0,1080,1904,256},{17408,7340032,34952,0,4440,8244,512},{6912,8650752,16896,0,2024,4034,256},{4864,6291456,12288,0,1424,2830,128}}; // pr: product multipliers
 for(auto x:rs){L n=x.n,A=x.A,k=x.k,N=k+x.e-1,r=x.rho-1; D ee=32-x.pr,J0=lJ(n,A,k),JN=lJ(n,A,N),lam=-1e9,big=-1e9; auto b=[&](L d,L nu){return lc(n,d+nu)-lc(A-nu,d);};
  for(L nu=0;nu<=r;nu=nu<400||nu>r-40?nu+1:min(r-40+1,(L)(nu*1.02)+1)){D s=-1e9; if(nu<=400)for(L u=0;u<=nu;u++)s=la(s,lc(n,u)+lJ(n,A-u,k+2*(nu-u))); else{for(int i=0;i<=200;i++){L u=nu*i/200; s=max(s,lc(n,u)+lJ(n,A-u,k+2*(nu-u)));} s+=log2l(nu)+8;}
   D v=min(s,b(N,nu))-ee*nu; if(nu<=400)lam=la(lam,v); else big=max(big,v);}
  D e1=b(N,x.rho)-(32-2*x.pr)*x.rho; for(L om=0;om<=r-x.e;om++)e1=la(e1,b(k+om,2*om+1)-ee*(x.e+om));
  printf("k %ld n/k %.2f A/k %.3f prod %ld: lg J(A,k) %.1Lf, lg Lambda - that %.4Lf (terms nu>400 <= %.0Lf), lg J(A,N) %.1Lf, shorter by %.1Lf%%, lg eps1 %.1Lf, zeta needs %.1f ground bits, table %.2fk\n",k,1.*n/k,1.*A/k,x.pr,J0,lam-J0,big,JN,100*(1-J0/JN),e1,4+log2(k/x.mu+r-1),(N+k+3.*x.mu)/k);}}
