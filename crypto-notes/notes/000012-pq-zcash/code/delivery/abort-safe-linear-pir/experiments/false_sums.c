// clang -O3 -w false_sums.c -o false_sums
// clear short mask, polynomial tables, k = 4 bins, rho = 2, one need, sg slack coefficients; true replies, s false pi with one error D orthogonal to r' and zero on the named bin.  Pass rate of the s tests before the cell openings, which pass 1/8 each
#include <stdio.h>
typedef unsigned long long u64;static u64 s0=88172645463325252ULL;static int p;static int ru(int n){s0^=s0<<13;s0^=s0>>7;s0^=s0<<17;return((s0*0x2545F4914F6CDD1DULL)>>32)*n>>32;}
static int ev(int*c,int n,int x){int y=0;while(n--)y=(y*x+c[n])%p;return y;}
int main(){for(p=7;p<12;p+=4)for(int sg=0;sg<3;sg++){printf("p %d slack %d:",p,sg);for(int s=1;s<4;s++){long k[2]={0};for(int b=0;b<2;b++)for(int it=0;it<2000000;it++){int r[4][2],g[4][2],mu[4],D[4]={0},x[3],ok=1;
   for(int a=0;a<4;a++)for(int i=0;i<2;i++)r[a][i]=ru(p),g[a][i]=ru(p);for(int i=0;i<4;i++)mu[i]=ru(p);for(int a=0;a<3;a++)D[1+a]=(r[1+(a+1)%3][0]*r[1+(a+2)%3][1]+(p-r[1+(a+2)%3][0])*r[1+(a+1)%3][1])%p;if(!(D[1]|D[2]|D[3])){it--;continue;}
   for(int j=0;j<s;j++){x[j]=ru(p);for(int i=0;i<j;i++)if(x[i]==x[j]){j--;break;}}for(int j=0;j<s;j++){int u=0,w=0,m=ev(mu,sg<1?2:1+sg,x[j]);for(int a=0;a<4;a++){int y=ev(r[a],2,x[j]);w+=D[a]*y;u+=D[a]*(((a==b)+(x[j]*x[j]+1)*ev(g[a],sg,x[j])+(p-m)*y)%p);}ok&=u%p==0&&w%p==0;}k[b]+=ok;}
  printf(" s %d %.5f / %.5f",s,k[0]/2e6,k[1]/2e6);}puts("");}}
