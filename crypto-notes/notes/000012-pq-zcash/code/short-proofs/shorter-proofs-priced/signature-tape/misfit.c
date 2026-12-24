// exact misfit of the greedy tape on uniform digits. args: G B0 R(x16) [top layers with all chains at 15 steps] ; group g = 31 strips (last 32); chain i of batch n may use groups n-1,n
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
enum{NS=64*32,CS=496}; static double A[NS][CS],B[NS][CS];
static int nx(int u,int a){int q=u>>5,p=u&15; if(!(u&16)&&p+a<=15)return q<<5|16|p+a; return q+1<<5|(p+a>15?p+a-15:0);}
int main(int c,char**v){if(c<4||atoi(v[1])<1||atoi(v[3])<1)return puts("misfit G B0 R [top layers]"),2; int G=atoi(v[1]),B0=atoi(v[2]),R=atoi(v[3]),pb=0; double f=0; A[0][0]=1;
 for(int i=0;i<770;i++){int n=i<B0?0:1+(i-B0)*16/R; if(n>G)n=G; int b=n?31*(n-1):0,e=n>=G-1?31*G+1:31*(n+1),w=i%35,m=w<32?15*w+1:481; memset(B,0,sizeof B);
  for(int u=0;u<NS;u++){int q=pb+(u>>5); if(q>=e){for(int s=0;s<m;s++)f+=A[u][s]; continue;} int x=q<b?0:u-32*(b-pb);
   if(c>4&&i>=770-35*atoi(v[4]))B[nx(x,15)][0]+=A[u][0]; else if(w<32)for(int a=0;a<16;a++){double*d=B[nx(x,a)]+a,*s=A[u]; for(int k=0;k<m;k++)d[k]+=s[k]/16;}
   else for(int s=0;s<m;s++)B[nx(x,15-(s>>4*(34-w)&15))][w<34?s:0]+=A[u][s];}
  memcpy(A,B,sizeof A); pb=b;}
 printf("G %d B0 %d R %d/16 misfit 2^%.2f\n",G,B0,R,log2(f));}
