/* family.c -- usage: family k Amax | sort -k1,1n -s   (output is already in lexicographic order of codes; the stable sort puts A first)
   All u = Y + sum of k-1 further terms +-Y^e, e = 1 mod 4, 1 < e < 256, that are the least of their Galois conjugates containing +Y
   (term +Y^e has code 2e, -Y^e has 2e+1; codes sorted ascending; lexicographic order).  Prints round(1000 max_w |u(w)|^2) and the signed exponents. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
static double complex z[512];static int inv[512],k,e[16];static double Am;
static int cmp(const void*a,const void*b){return *(int*)a-*(int*)b;}
static int code(int x){return x<256?2*x:2*(x-256)+1;}
static void rec(int m,int from,double complex*u){
 if(m==k){double A=0;for(int j=0;j<32;j++){double v=creal(u[j])*creal(u[j])+cimag(u[j])*cimag(u[j]);if(v>A){A=v;if(A>Am+.001)return;}}
  long key=lround(1000*A);if(key>lround(1000*Am))return;int c[16],d[16];for(int a=0;a<k;a++)c[a]=code(e[a]);
  for(int b=1;b<k;b++){for(int a=0;a<k;a++)d[a]=code(e[a]*inv[e[b]]&511);qsort(d,k,sizeof(int),cmp);for(int a=0;a<k;a++){if(d[a]<c[a])return;if(d[a]>c[a])break;}}
  if(fabs(1000*A-floor(1000*A)-.5)<1e-7)fprintf(stderr,"borderline rounding %.12f\n",A);
  printf("%ld",key);for(int a=0;a<k;a++)printf(" %d",e[a]<256?e[a]:256-e[a]);printf("\n");return;}
 double complex v[32];for(int p=from;p<64;p++)for(int s=0;s<2;s++){e[m]=4*p+1+256*s;for(int j=0;j<32;j++)v[j]=u[j]+z[(2*j+1)*e[m]&511];rec(m+1,p+1,v);}}
int main(int c,char**a){k=atoi(a[1]);Am=atof(a[2]);for(int i=0;i<512;i++)z[i]=cexp(I*M_PI*i/256);for(int i=1;i<512;i+=2)for(int j=1;j<512;j+=2)if((i*j&511)==1)inv[i]=j;
 double complex u[32];e[0]=1;for(int j=0;j<32;j++)u[j]=z[2*j+1];rec(1,1,u);return 0;}
