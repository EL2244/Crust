// args: MODE OFF R G last [mass]. Mode 0: misfit on one index. Chance that a key has any misfitting index: mode 1 upper (expected count, dominated states merged below mass), mode 2 lower (keep one state of 8, the largest in a fixed order)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define S(q,u,p) (((q)*2+(u))*16+(p))
#define NS (600*32)
static int OFF=42,R=50,G=16,X=1;
static int nn(int i){int n=(i+OFF)/R; return n>G?G:n;}
static int lo(int i){int n=nn(i); return n?31*(n-1):0;}
static int hi(int i){int n=nn(i); return n>=G-1?31*G-1+X:31*n+30;}
static int step(int s,int i,int d){int q=s/32,u=s/16&1,p=s&15; if(q<lo(i))q=lo(i),u=p=0; if(q>hi(i))return -1;
 if(!u&&p<=d)return S(q,1,p+15-d); int p3=p>d?p:d; return S(q+1,0,p3-d);}
static double (*A)[481],(*B)[481],pi[NS];
static double layer(int l){double mis=0; for(int s=0;s<NS;s++)A[s][0]=pi[s];
  for(int w=0;w<35;w++){int i=35*l+w,m=w<32?15*w:480,a=i?lo(i-1):0,b=(i?hi(i-1):0)+1;
   for(int s=S(a,0,0);s<S(b+1,0,0);s++){ if(w<32)for(int d=0;d<16;d++){int t=step(s,i,d); if(t<0){for(int c=0;c<=m;c++)mis+=A[s][c]/16;} else for(int c=0;c<=m;c++)B[t][c+15-d]+=A[s][c]/16;}
    else for(int c=0;c<=480;c++){if(A[s][c]==0)continue; int t=step(s,i,c>>4*(34-w)&15); if(t<0)mis+=A[s][c]; else B[t][c]+=A[s][c];} memset(A[s],0,481*8);} void*x=A;A=B;B=x;}
  for(int s=0;s<NS;s++){double y=0; for(int c=0;c<=480;c++)y+=A[s][c],A[s][c]=0; pi[s]=y;} return mis;}
int main(int c,char**v){int md=atoi(v[1]); if(c>2)OFF=atoi(v[2]),R=atoi(v[3]),G=atoi(v[4]),X=atoi(v[5]); A=calloc(NS,481*8);B=calloc(NS,481*8); pi[0]=1; double m=0;
 for(int l=0;l<22;l++){m+=layer(l);
  if(md==1){m*=8; double t=0; int q=599; for(int s=0;s<NS;s++)pi[s]*=8; for(;q>=0;q--){double y=0; for(int s=S(q,0,0);s<S(q+1,0,0);s++)y+=pi[s]; if(t+y>atof(v[6]))break; t+=y;} if(q>=0){for(int s=0;s<S(q+1,0,0);s++)pi[s]=0; pi[S(q+1,0,0)]+=1;}}
  if(md==2){double up=m; m=-expm1(8*log1p(-m)); for(int q=599;q>=0;q--)for(int k=47;k>=0;k--)for(int u=0;u<2;u++){int p=k-8*u; if(p<0||p>15)continue; int s=S(q,u,p); if(pi[s]==0)continue; double n=fmin(1,up+pi[s]),a=-expm1(8*log1p(-up)),b=n>=1?1:-expm1(8*log1p(-n)); pi[s]=(up<1e-9&&n<1e-9)?8*pi[s]*(1-8e-9):b-a; up=n;}}}
 printf("mode %d OFF %d R %d G %d X %d: 2^%.2f\n",md,OFF,R,G,X,log2(m));}
