// Helper of rime_levers_basis_toy.py: LLL and BKZ with Schnorr-Euchner enumeration on one segment of a basis, in floating point.
// Each row holds k real coordinates, which carry the norm, and k entries of the unimodular matrix that follows the steps.
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n,m; static double *B,*mu,*r,*tmp;
static void row(int k){ for(int j=0;j<=k;j++){ double s=0; for(int t=0;t<n;t++) s+=B[k*m+t]*B[j*m+t];
  for(int i=0;i<j;i++) s-=mu[j*n+i]*mu[k*n+i]*r[i]; if(j<k) mu[k*n+j]=s/r[j]; else r[k]=s; } }
static void lll(int start,int end){ int k=start<1?1:start; if(start<1) row(0); long guard=0;
  while(k<end&&guard++<2000000){ for(int it=0;it<50;it++){ row(k); int red=0; for(int j=k-1;j>=0;j--){ double x=round(mu[k*n+j]); if(fabs(mu[k*n+j])>0.51){ red=1;
        for(int t=0;t<m;t++)B[k*m+t]-=x*B[j*m+t]; for(int i=0;i<j;i++)mu[k*n+i]-=x*mu[j*n+i]; mu[k*n+j]-=x; } } if(!red)break; }
    if(0.99*r[k-1]>r[k]+mu[k*n+k-1]*mu[k*n+k-1]*r[k-1]){ memcpy(tmp,B+k*m,8*m); memcpy(B+k*m,B+(k-1)*m,8*m); memcpy(B+(k-1)*m,tmp,8*m); k--; if(k==0){row(0);k=1;} } else k++; } }
static int enumr(int a,int e,double bound,int*best){ int d=e-a,found=0,k=0,top=0; double x[64],c[64],l[65],dx[64],ddx[64],b0=bound; long nodes=0;
  for(int i=0;i<d;i++){x[i]=c[i]=l[i]=dx[i]=ddx[i]=0;} l[d]=0; x[0]=1;
  for(;;){ double y=x[k]-c[k],v=l[k+1]+y*y*r[a+k],cut=bound*(d>24?fmin(1.0,1.15*(d-k)/d+0.1):1.0);
    if(++nodes>20000000) return found;
    if(v<cut){ if(k>0){ l[k]=v; k--; double s=0; for(int j=k+1;j<=top;j++) s-=x[j]*mu[(a+j)*n+a+k]; c[k]=s; x[k]=round(s); dx[k]=0; ddx[k]=(s<x[k])?1:-1; continue; }
      else if(v>1e-9*b0){ bound=v; found=1; for(int i=0;i<d;i++)best[i]=(int)x[i]; } }
    else { k++; if(k==d) return found; }
    if(k>=top){ top=k; x[k]+=1; } else { ddx[k]=-ddx[k]; dx[k]=ddx[k]-dx[k]; x[k]+=dx[k]; } } }
static void insert(int a,int d,int*u){ for(;;){ int i=-1,more=0; for(int t=0;t<d;t++) if(u[t]&&(i<0||abs(u[t])<abs(u[i]))) i=t;
    for(int t=0;t<d;t++) if(t!=i&&u[t]){ int q=(int)round((double)u[t]/u[i]); u[t]-=q*u[i]; for(int s=0;s<m;s++) B[(a+i)*m+s]+=q*B[(a+t)*m+s]; if(u[t]) more=1; }
    if(!more){ memcpy(tmp,B+(a+i)*m,8*m); memmove(B+(a+1)*m,B+a*m,8*(size_t)m*i); memcpy(B+a*m,tmp,8*m); return; } } }
void segment(double*Bi,int k,int beta,int tours){ if(beta>64&&k>64){fputs("segment: block size >64\n",stderr);exit(2);} B=Bi; n=k; m=2*k; mu=calloc(n*n,8); r=calloc(n,8); tmp=malloc(8*m); lll(0,n);
  for(int t=0;t<tours&&beta>2;t++){ int ch=0; for(int a=0;a<n-1;a++){ int e=a+beta<n?a+beta:n,u[64]; lll(e-1>a?e-1:a,e);
      if(enumr(a,e,0.99*r[a],u)){ insert(a,e-a,u); lll(a,e); ch=1; } } lll(1,n); if(!ch)break; }
  free(mu); free(r); free(tmp); }
