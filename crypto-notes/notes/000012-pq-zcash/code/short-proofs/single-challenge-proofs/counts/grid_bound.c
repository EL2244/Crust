// gcc -O2 -ffp-contract=off -fopenmp grid_bound.c -o grid_bound -lm; ./grid_bound m tr tc k nY nX D
// An upper bound for the error V of Theorem E, at every integer a, with b on a grid on which S is made monotone.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef long long ll;
ll k,dQ,dP,nX,nY; int tr,tc;
// smallest F not certified (=Gam+1) for given eY
static ll g1(ll a,ll b,ll eY){ if(eY<0) return 0; ll r=b*(a-(dQ-1+eY))-a*(k-1); if(r<=0) return 0; ll eX=(r-1)/a; // a*eX<r
  ll F=(eX+1)*(eY+1)-1, D=a-eY-dQ+1, A=a-dP, B=b-k+1; if(A<0) return 0;
  // largest F'<=F with F' <= A*(B-min(eX,F'/D)) (real b')
  ll F1=A*(B-eX); ll F2=(ll)(((__int128)A*B*D)/(D+A)); ll M=F1>F2?F1:F2; if(M<F)F=M; return F+1; }
static ll Gam1(ll a,ll b){ if(b<k||a<dP) return 0; double u=1-(double)(k-1)/b-(double)(dQ-1)/a; if(u<=0) return 0;
  ll hi=(ll)(u*a/2)+2, lo=0, best=0; // (eX+1)(eY+1) increasing on [0,hi], cap decreasing: golden by bisection on crossing
  ll l=lo,h=hi; while(h-l>2){ ll m1=l+(h-l)/3,m2=h-(h-l)/3; ll v1=g1(a,b,m1),v2=g1(a,b,m2); if(v1>best)best=v1; if(v2>best)best=v2; if(v1<v2) l=m1; else h=m2; }
  for(ll e=l-2;e<=h+2;e++){ ll v=g1(a,b,e); if(v>best)best=v;} return best; }
int main(int n,char**v){ ll m=atoll(v[1]); tr=atoi(v[2]); tc=atoi(v[3]); k=atoll(v[4]); nY=atoll(v[5]); nX=atoll(v[6]); int dg=atoi(v[7]); int NB=n>8?atoi(v[8]):300;
  ll dW=m+tr; dP=dg*(dW-1)+1; dQ=dP-m;
  ll *e=malloc(8*(NB+5)); int ne=0; e[ne++]=0; e[ne++]=k-1; for(int i=0;i<=NB;i++){ ll x=(ll)floor(k*pow((double)nX/k,(double)i/NB)+.5); if(x>nX)x=nX; if(x>e[ne-1])e[ne++]=x;} e[ne-1]=nX;
  ll A0=dP-1, NA=nY-A0+1; float *gs=malloc(4*NA*(size_t)ne); float *ws=malloc(4*NA*(size_t)ne); int *ns=malloc(4*NA);
  #pragma omp parallel for schedule(dynamic,64)
  for(ll a=A0;a<=nY;a++){ double px[2048],py[2048]; int h=0; ll run=0;
    // lower bound of S_b: step function L(b)=max_{e_i<=b}Gam1(a,e_i); hull points (0,0),(e_{i+1}-1,L(e_i)),(nX,L(nX))
    px[0]=0;py[0]=0;h=1;
    for(int i=1;i<ne;i++){ ll g=Gam1(a,e[i]); if(g>run)run=g; double x=(i+1<ne)?e[i+1]-1:nX,y=run; if(x<=px[h-1]) continue;
      while(h>1&&(py[h-1]-py[h-2])*(x-px[h-1])>=(y-py[h-1])*(px[h-1]-px[h-2]))h--; px[h]=x;py[h]=y;h++; }
    size_t o=(size_t)(a-A0)*ne; for(int i=1;i<h;i++){ gs[o+i-1]=(float)((py[i]-py[i-1])/(px[i]-px[i-1])*(1-2e-7)); ws[o+i-1]=(float)(px[i]-px[i-1]); } ns[a-A0]=h-1; }
  double *W=malloc(8*NA),*C=malloc(8*NA); double cs[]={1.0,1.01,1.02,1.03,1.05,1.07,1.1,1.15,1.2}; int T=tc+2; double best[100]; for(int j=0;j<=T;j++)best[j]=0;
  for(int c=0;c<9;c++){ ll a0=(ll)(cs[c]*(dP-1));
    for(ll a=A0;a<=nY;a++){ double x=(a>a0?a:a0); W[a-A0]=pow(x/nY,tr)*(1+1e-12);} double fl=W[0];
    for(int j=1;j<=T;j++){ double s=0; C[0]=W[0]; for(ll i=1;i<NA;i++){ double d=W[i]-C[i-1]; if(d>s)s=d; C[i]=C[i-1]+s; } // greedy convex increasing majorant on integers
      #pragma omp parallel for schedule(static)
      for(ll i=0;i<NA;i++){ size_t o=(size_t)i*ne; double t=0; for(int q=0;q<ns[i];q++){ double x=i-(double)gs[o+q]; double y; if(x<=0)y=C[0]; else { ll f=(ll)x; y=(f+1<NA)?C[f]+(x-f)*(C[f+1]-C[f]):C[f]; } t+=y*ws[o+q]; } t=t/nX*(1+1e-10); W[i]=t>fl?t:fl; }
      double b=-log2(W[NA-1]); if(b>best[j])best[j]=b; } }
  printf("m %lld tr %d tc %d k %lld nY %lld nX %lld dP %lld dQ %lld | cap rows %.1f cols %.1f | V(tc-1,tc,tc+1,tc+2) %.3f %.3f %.3f %.3f\n",m,tr,tc,k,nY,nX,dP,dQ,tr*log2((double)nY/(dP-1)),tc*log2((double)nX/(k-1)),best[tc-1],best[tc],best[tc+1],best[tc+2]); }
