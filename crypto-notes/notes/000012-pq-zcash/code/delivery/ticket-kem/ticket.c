// gcc -O3 -march=native ticket.c -lm   (-DM and -DLQ set the rank and the bits of the modulus)
// re-derivation of one ticket (u = A r + e1, tau = <b,r> + e2 mod q0, phi(u) as four random linear forms mod 42-bit numbers, for timing); u and tau checked against schoolbook
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#ifndef M
#define M 22
#define LQ 21
#endif
#define AL __attribute__((aligned(64)))
static double Fr[32][32] AL,Fi[32][32] AL,Gr[32][32] AL,Gi[32][32] AL,Ar[M+1][M][32] AL,Ai[M+1][M][32] AL,rr[M][32] AL,ri[M][32] AL;
static int32_t A[M+1][M][64],r[M][64],e[M+1][64],u[M+1][64];static uint64_t g[4][M*64],ell[4]={2199023262209ULL,2199023268353ULL,3199023262209ULL,4199023262209ULL},ph[4];
static void fw(const int32_t*a,double*restrict or_,double*restrict oi){double x[32] AL={0},y[32] AL={0};for(int j=0;j<32;j++){double p=a[j],q=a[j+32];for(int k=0;k<32;k++){x[k]+=p*Fr[j][k]-q*Fi[j][k];y[k]+=p*Fi[j][k]+q*Fr[j][k];}}for(int k=0;k<32;k++)or_[k]=x[k],oi[k]=y[k];}
static double mx;
static void tk(int chk){for(int b=0;b<M;b++)fw(r[b],rr[b],ri[b]);
 for(int a=0;a<=M;a++){double x[32] AL={0},y[32] AL={0},s[32] AL={0},t[32] AL={0};
  for(int b=0;b<M;b++)for(int k=0;k<32;k++){x[k]+=Ar[a][b][k]*rr[b][k]-Ai[a][b][k]*ri[b][k];y[k]+=Ar[a][b][k]*ri[b][k]+Ai[a][b][k]*rr[b][k];}
  for(int k=0;k<32;k++)for(int j=0;j<32;j++){s[j]+=x[k]*Gr[k][j]-y[k]*Gi[k][j];t[j]+=x[k]*Gi[k][j]+y[k]*Gr[k][j];}
  for(int j=0;j<32;j++){double p=rint(s[j]),q=rint(t[j]);if(chk){if(fabs(p-s[j])>mx)mx=fabs(p-s[j]);if(fabs(q-t[j])>mx)mx=fabs(q-t[j]);}u[a][j]=((int64_t)p+e[a][j])&((1<<LQ)-1);u[a][j+32]=((int64_t)q+e[a][j+32])&((1<<LQ)-1);}}
 for(int t=0;t<4;t++){unsigned __int128 c=0;for(int j=0;j<M*64;j++)c+=(unsigned __int128)g[t][j]*(uint32_t)(&u[0][0])[j];ph[t]=c%ell[t];}}
int main(){for(int j=0;j<32;j++)for(int k=0;k<32;k++){double w=M_PI*j*(4*k+1)/64;Fr[j][k]=cos(w);Fi[j][k]=sin(w);Gr[k][j]=cos(w)/32;Gi[k][j]=-sin(w)/32;}
 srand48(1);for(int a=0;a<=M;a++)for(int b=0;b<M;b++){for(int j=0;j<64;j++)A[a][b][j]=(lrand48()&((1<<LQ)-1))-(1<<(LQ-1));fw(A[a][b],Ar[a][b],Ai[a][b]);}
 for(int t=0;t<4;t++)for(int j=0;j<M*64;j++)g[t][j]=(((uint64_t)lrand48()<<31)^lrand48())%ell[t];
 int bad=0;for(int it=0;it<200;it++){for(int b=0;b<=M;b++)for(int j=0;j<64;j++){long v=lrand48();if(b<M)r[b][j]=(v&1)-(v>>1&1);e[b][j]=(v>>2&1)-(v>>3&1);}tk(1);
  for(int a=0;a<=M;a++)for(int j=0;j<64;j++){int64_t c=e[a][j];for(int b=0;b<M;b++)for(int k=0;k<64;k++)c+=(int64_t)(k<=j?A[a][b][j-k]:-A[a][b][64+j-k])*r[b][k];bad+=(c&((1<<LQ)-1))!=u[a][j];}}
 double best=1e9,sum=0;uint64_t z=0;for(int rep=0;rep<20;rep++){struct timespec a,b;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&a);for(int it=0;it<1000;it++){r[0][it&63]=(ph[0]&1);tk(0);z+=ph[1];}clock_gettime(CLOCK_THREAD_CPUTIME_ID,&b);double d=((b.tv_sec-a.tv_sec)*1e9+b.tv_nsec-a.tv_nsec)/1e6;sum+=d;if(d<best)best=d;}
 printf("rank %d: mismatches %d, rounding error 2^%.0f; a ticket: best %.1f us, mean %.1f us (%d)\n",M,bad,log2(mx),best,sum/20,(int)(z&1));}
