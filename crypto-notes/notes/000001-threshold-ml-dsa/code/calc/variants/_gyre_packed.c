// Helpers of gyre_packed_toy.py: lattice reduction and two searches over all sets of nodes.
#include <complex.h>
#include <string.h>
// LLL on int64 rows with long double Gram-Schmidt. lll(B, n, m, delta): in place.
#include <math.h>
#include <stdlib.h>
#include <stdint.h>
typedef long double ld;
void lll(int64_t *B, int n, int m, double delta) {
  ld *mu = calloc((size_t)n*n, sizeof(ld)), *r = calloc((size_t)n*n, sizeof(ld));
  int k = 0;
  while (k < n) {
    for (int it = 0; it < 1000; it++) {
      for (int j = 0; j <= k; j++) {
        ld s = 0; int64_t *a = B + (size_t)k*m, *b = B + (size_t)j*m;
        for (int t = 0; t < m; t++) s += (ld)a[t]*b[t];
        for (int i = 0; i < j; i++) s -= mu[j*n+i]*r[k*n+i];
        r[k*n+j] = s; if (j < k) mu[k*n+j] = r[j*n+j] > 0 ? s/r[j*n+j] : 0;
      }
      int red = 0;
      for (int j = k-1; j >= 0; j--) {
        ld x = roundl(mu[k*n+j]);
        if (fabsl(mu[k*n+j]) > 0.51L) { red = 1; int64_t xi = (int64_t)x;
          for (int t = 0; t < m; t++) B[(size_t)k*m+t] -= xi*B[(size_t)j*m+t];
          for (int i = 0; i < j; i++) mu[k*n+i] -= x*mu[j*n+i];
          mu[k*n+j] -= x; }
      }
      if (!red) break;
    }
    if (k > 0 && delta*r[(k-1)*n+k-1] > r[k*n+k] + mu[k*n+k-1]*mu[k*n+k-1]*r[(k-1)*n+k-1]) {
      for (int t = 0; t < m; t++) { int64_t x = B[(size_t)k*m+t]; B[(size_t)k*m+t] = B[(size_t)(k-1)*m+t]; B[(size_t)(k-1)*m+t] = x; }
      k--; if (k == 0) { ld s = 0; for (int t = 0; t < m; t++) s += (ld)B[t]*B[t]; r[0] = s; k = 1; }
    } else k++;
  }
  free(mu); free(r);
}
// For every set H of h nodes: a reduced basis of the integer functionals on H that kill degree < h-1; returns the largest squared row norm.
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}
double hmax(int o,int ph,int*emb,double complex*V,double complex*Vi,int*nodes,int N,int h,int*best,int stride,int off){
  int P[8],E[8],np=0,x=o; for(int p=2;x>1;p++) if(x%p==0){int e=1;while(x%p==0){x/=p;e*=p;}P[np]=p;E[np++]=e;}
  double complex z[256]; for(int k=0;k<o;k++) z[k]=cexp(2*I*M_PI*k/o);
  int c[64]; for(int i=0;i<h;i++)c[i]=i; double bst=0; long cnt=0;
  int64_t*B=malloc(sizeof(int64_t)*ph*ph*h);
  for(;;){
    if(cnt++%stride==off){
    int mx[8]={0};
    for(int i=0;i<h;i++){int v[8]={0};
      for(int k=0;k<h;k++) if(k!=i){int d=((nodes[c[i]]-nodes[c[k]])%o+o)%o,r=o/gcd(d,o);
        for(int a=0;a<np;a++) if(E[a]%r==0) v[a]+=E[a]/r;}
      for(int a=0;a<np;a++) if(v[a]>mx[a]) mx[a]=v[a];}
    for(int i=0;i<h;i++){ double complex w[32];
      for(int t=0;t<ph;t++){double complex p=1; for(int a=0;a<np;a++) for(int j=0;j<mx[a];j++) p*=1-z[(emb[t]*(o/E[a]))%o];
        for(int k=0;k<h;k++) if(k!=i) p/=z[emb[t]*nodes[c[i]]%o]-z[emb[t]*nodes[c[k]]%o]; w[t]=p;}
      for(int r=0;r<ph;r++) for(int b=0;b<ph;b++){double complex s=0; for(int t=0;t<ph;t++) s+=Vi[r*ph+t]*w[t]*V[t*ph+b];
        double re=creal(s); if(fabs(re-round(re))>1e-3) return -1; B[r*ph*h+i*ph+b]=llround(re);} }
    lll(B,ph,ph*h,0.99);
    for(int r=0;r<ph;r++){double s=0; for(int k=0;k<ph*h;k++) s+=(double)B[r*ph*h+k]*B[r*ph*h+k]; if(s>bst){bst=s; for(int i=0;i<h;i++)best[i]=nodes[c[i]];}}
    }
    int i=h-1; while(i>=0&&c[i]==N-h+i)i--; if(i<0)break; c[i]++; for(int j=i+1;j<h;j++)c[j]=c[j-1]+1;
  }
  free(B); return bst;
}
// For every set C of f nodes: upper bounds on the norm of the simulator's map. ub = min(cond max_t F_t, sum_t kap_t F_t); rows = (sum_i (sum_t kap_t |row_i(t)|)^2)^(1/2).
typedef double complex cx;
double simub(int o,int ne,int*emb,double*kap,double cond,int*nodes,int N,int f,int l,float*ub,unsigned*mask){
  cx z[16][64]; for(int t=0;t<ne;t++) for(int i=0;i<N;i++) z[t][i]=cexp(2*I*M_PI*(emb[t]*nodes[i]%o)/o);
  int up=(l+1)/2,dn=l-up,c[64]; for(int i=0;i<f;i++)c[i]=i; long n=0; double rows=0;
  for(;;){ double mx=0,sm=0,r[64]={0}; unsigned m=0; for(int k=0;k<f;k++) m|=1u<<c[k];
    for(int t=0;t<ne;t++){ cx h[32]={1}; for(int k=0;k<f;k++) for(int d=1;d<up;d++) h[d]+=z[t][c[k]]*h[d-1];
      double F=0; for(int i=0;i<N;i++) if(!(m>>i&1)){ double p=1; for(int k=0;k<f;k++){cx a=z[t][i]-z[t][c[k]]; p*=creal(a)*creal(a)+cimag(a)*cimag(a);}
        cx a=0; double s=0; for(int d=0;d<up;d++){a=a*z[t][i]+h[d]; double v=creal(a)*creal(a)+cimag(a)*cimag(a); s+=v; if(d<dn)s+=v;}
        F+=p*s; r[i]+=kap[t]*sqrt(p*s);} 
      F=sqrt(F); if(F>mx)mx=F; sm+=kap[t]*F; }
    double R=0; for(int i=0;i<N;i++)R+=r[i]*r[i]; if(R>rows)rows=R;
    ub[n]=(float)(fmin(cond*mx,sm)*1.000001); mask[n++]=m;
    int i=f-1; while(i>=0&&c[i]==N-f+i)i--; if(i<0)break; c[i]++; for(int j=i+1;j<f;j++)c[j]=c[j-1]+1; }
  return sqrt(rows);
}
