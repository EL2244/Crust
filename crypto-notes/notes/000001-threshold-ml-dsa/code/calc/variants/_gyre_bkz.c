// Helper of the scripts on packed points: BKZ with Schnorr-Euchner enumeration on int64 rows, for small dimensions.
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long double ld;
static int n,m; static int64_t*B; static double *mu,*r;
static void gso(int from){ for(int k=from;k<n;k++){ for(int j=0;j<=k;j++){ double s=0; for(int t=0;t<m;t++) s+=(double)B[k*m+t]*B[j*m+t];
  for(int i=0;i<j;i++) s-=mu[j*n+i]*mu[k*n+i]*r[i]; if(j<k) mu[k*n+j]=s/r[j]; else r[k]=s; } } }
static void row(int k){ for(int j=0;j<=k;j++){ double s=0; for(int t=0;t<m;t++) s+=(double)B[k*m+t]*B[j*m+t];
  for(int i=0;i<j;i++) s-=mu[j*n+i]*mu[k*n+i]*r[i]; if(j<k) mu[k*n+j]=s/r[j]; else r[k]=s; } }
static void lll(int start){ int k=start<1?1:start; row(0); for(int i=1;i<k;i++) row(i);
  while(k<n){ for(int it=0;it<100;it++){ row(k); int red=0; for(int j=k-1;j>=0;j--){ double x=round(mu[k*n+j]); if(fabs(mu[k*n+j])>0.51){red=1; int64_t xi=(int64_t)x; for(int t=0;t<m;t++)B[k*m+t]-=xi*B[j*m+t]; for(int i=0;i<j;i++)mu[k*n+i]-=x*mu[j*n+i]; mu[k*n+j]-=x;} } if(!red)break; }
    if(0.99*r[k-1]>r[k]+mu[k*n+k-1]*mu[k*n+k-1]*r[k-1]){ for(int t=0;t<m;t++){int64_t x=B[k*m+t];B[k*m+t]=B[(k-1)*m+t];B[(k-1)*m+t]=x;} k--; if(k==0){row(0);k=1;} } else k++; } }
static int enumr(int a,int e,double bound,int*best){ int d=e-a; double x[128],c[128],l[129],dx[128],ddx[128]; int found=0;
  for(int i=0;i<d;i++){x[i]=0;c[i]=0;l[i]=0;dx[i]=0;ddx[i]=0;} l[d]=0; x[0]=1; int k=0,top=0;
  for(;;){ double y=x[k]-c[k]; double v=l[k+1]+y*y*r[a+k];
    if(v<bound){ if(k>0){ l[k]=v; k--; double s=0; for(int j=k+1;j<=top;j++) s-=x[j]*mu[(a+j)*n+a+k]; c[k]=s; x[k]=round(s); dx[k]=0; ddx[k]=(s<x[k])?1:-1; continue; }
      else if(v>1e-9){ bound=v; found=1; for(int i=0;i<d;i++)best[i]=(int)x[i]; } }
    else { k++; if(k==d) return found; }
    if(k>=top){ top=k; x[k]+=1; } else { ddx[k]=-ddx[k]; dx[k]=ddx[k]-dx[k]; x[k]+=dx[k]; } } }
// insert the combination by unimodular steps on the block
static void insert(int a,int d,int*u){ for(;;){ int i=-1; for(int t=0;t<d;t++) if(u[t]){ if(i<0||abs(u[t])<abs(u[i])) i=t; } int more=0;
    for(int t=0;t<d;t++) if(t!=i&&u[t]){ int q=(int)round((double)u[t]/u[i]); // u_t b_t + u_i b_i = (u_t - q u_i) b_t + u_i (b_i + q b_t)
      u[t]-=q*u[i]; for(int s=0;s<m;s++) B[(a+i)*m+s]+=q*B[(a+t)*m+s]; if(u[t]) more=1; }
    if(!more){ int64_t*tmp=malloc(8*m); memcpy(tmp,B+(a+i)*m,8*m); memmove(B+(a+1)*m,B+a*m,8*(size_t)m*i); memcpy(B+a*m,tmp,8*m); free(tmp); return; } } }
void bkz(int64_t*Bi,int ni,int mi,int beta,int tours,double*gs){ B=Bi;n=ni;m=mi; mu=calloc(n*n,8); r=calloc(n,8); lll(1);
  for(int t=0;t<tours;t++){ int ch=0; for(int a=0;a<n-1;a++){ int e=a+beta<n?a+beta:n; int u[128]; if(enumr(a,e,0.99*r[a],u)){ insert(a,e-a,u); lll(a); ch=1; } } if(!ch)break; }
  gso(0); for(int i=0;i<n;i++) gs[i]=sqrt(r[i]); free(mu); free(r); }
