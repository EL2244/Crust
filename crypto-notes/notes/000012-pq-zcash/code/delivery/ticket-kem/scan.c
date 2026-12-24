// gcc -O3 -march=native -fno-math-errno -fno-trapping-math scan.c -lm;  ./a.out ADDRESSES RECORDS   (-DM and -DL set the rank and the number of levels)
// the lattice part of a payee's scan, per record and address: all pads, Chase decoding, and the headers at four points
// keys, headers, dither and U are random; pads and values are checked against integer arithmetic
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#ifndef M
#define M 22
#define L 5
#endif
#include "keccak.h"
#include "challenge.h"
#include "fft.h"
#define G (1<<(L-1))
#define NZ (M+12*(L-1)+6)
#define NK (M+(2*G-1)*6)
#define NW (2*M+(2*G-2)*24)
static double now(){struct timespec t;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t);return t.tv_sec*1e6+t.tv_nsec/1e3;}
// Toggling position i costs c[i] in squared distance.
static void chase(int*k,const float*w,int sy){int dir[64];float c[64];int s=sy;
 for(int i=0;i<64;i++){float r=rintf(w[i]);k[i]=(int)r;dir[i]=w[i]>=r?1:-1;c[i]=1-2*fabsf(w[i]-r);s^=-(k[i]&1)&(i|64);}
 uint32_t m1=~0u,m2=~0u;for(int i=0;i<64;i++){uint32_t x=((uint32_t)(c[i]*(1<<24))<<6)|i;m1=x<m1?x:m1;}for(int i=0;i<64;i++){uint32_t x=((uint32_t)(c[i]*(1<<24))<<6)|i;x|=-(x==m1);m2=x<m2?x:m2;}
 int a=m1&63,b=m2&63;float best=1e7;u bm=0;
 for(int m=0;m<4;m++){u f=((u)(m&1)<<a)|((u)(m>>1)<<b);int t=s^(-(m&1)&(a|64))^(-(m>>1)&(b|64));f^=(u)(t>>6)<<(t&63);float v=(t&&!(t>>6))?1e8f:0;
  for(int i=0;i<64;i++)v+=(f>>i&1)*c[i];bm=v<best?f:bm;best=v<best?v:best;}
 for(int i=0;i<64;i++)k[i]+=dir[i]&-(int)(bm>>i&1);}
// noise within the bounds of Lemma 3, by a margin of 1/100: one large position, or four moderate ones
static int chase_test(void){int bad=0;for(int n=0;n<100000;n++){int k[64],o[64],s=0;float w[64];double big=drand48()*.99,rest=fmin((1.99-big)/3,big);
  for(int i=0;i<64;i++){k[i]=lrand48()%16;s^=-(k[i]&1)&(i|64);w[i]=k[i]+(2*drand48()-1)*rest;}int t=lrand48()%64;w[t]=k[t]+(n&1?big:-big);chase(o,w,s);bad+=memcmp(o,k,sizeof k)!=0;}return bad;}
static int32_t(*k0)[256],z0[NZ][256];
// the pad of group j, without its constant term, in units of 2^-26
static void exact(int64_t*o,int j){memset(o,0,2048);for(int i=0;i<M;i++)school(o,k0[i],z0[i]);for(int i=0;i<6;i++)school(o,k0[M+6*(j-1)+i],z0[NZ-6+i]);
 for(int lv=L-2;j>1;j>>=1,lv--)for(int i=0;i<6;i++)school(o,k0[M+6*(j/2-1)+i],z0[M+12*lv+6*(j&1)+i]);}
int main(int c,char**v){int D=c<3?0:atoi(v[1]),R=c<3?0:atoi(v[2]);if(D<1||R<1)return fputs("usage: scan ADDRESSES RECORDS\n",stderr),2;keccak_init();fft_init();
 P*K=aligned_alloc(64,sizeof(P)*NK*D),*Z=aligned_alloc(64,sizeof(P)*NZ);float*C=malloc(1024L*G*D);uint32_t*W=aligned_alloc(64,1024L*NW*D);k0=malloc(1024*NK);
 for(int d=D-1;d>=0;d--)for(int j=0;j<NK;j++){for(int i=0;i<256;i++){long x=lrand48();k0[j][i]=j<M&&i%4?0:(x&1)-(x>>1&1);}load(K+(long)d*NK+j,k0[j],1);}
 for(long i=0;i<256L*G*D;i++)C[i]=drand48();for(long i=0;i<256L*NW*D;i++)W[i]=lrand48()&0x1ffffff|1; // a header's coefficients plus 2^24
 double t0=0,t1=0,t2=0,t3=0,err=0;u acc=0;int wrong=0;uint8_t seed[33]={0},dg[32];
 for(int r=0;r<R;r++){for(int i=0;i<NZ*256;i++)z0[i/256][i%256]=(lrand48()&(1<<26)-1)-(1<<25);seed[0]=r;challenge(seed,dg);
  static uint32_t lo[4][256],hi[4][256];u off[4];for(int q=0;q<4;q++){u s=0;for(int i=0;i<256;i++)lo[q][i]=pw[q][i]&0x1fffff,hi[q][i]=pw[q][i]>>21,s+=pw[q][i];off[q]=ell[q]-mul(s,1<<24,ell[q]);}
  double a=now();for(int i=0;i<NZ;i++)load(Z+i,z0[i],0x1p-26);t0+=now()-a;
  for(int d=0;d<D;d++){P*k=K+(long)d*NK;static P n[2*G];static float w[G][4][64];a=now();memset(n+1,0,sizeof(P));mac(n+1,k,Z,M);
   for(int j=1,lv=0;j<G;j++){if(j>=(2<<lv))lv++;for(int t=0;t<2;t++){n[2*j+t]=n[j];mac(n+2*j+t,k+M+6*(j-1),Z+M+12*lv+6*t,6);}}
   for(int j=G;j<2*G;j++){mac(n+j,k+M+6*(j-1),Z+NZ-6,6);ifft(n+j);
    for(int i=0;i<256;i++){double x=((double*)(n+j))[i];w[j-G][i&3][i>>2]=16*(x-floor(x)+C[256*(G*d+j-G)+i]);}}
   double b=now();t1+=b-a;
   for(int j=0;j<G;j++)for(int s=0;s<4;s++){int o[64];chase(o,w[j][s],r&127);acc+=o[j&63];}a=now();t2+=a-b;
   uint32_t*h=W+256L*NW*d;static u val[NW][4];for(int j=0;j<NW;j++,h+=256)for(int q=0;q<4;q++){u x=0,y=0;for(int i=0;i<256;i++){x+=(u)h[i]*lo[q][i];y+=(u)h[i]*hi[q][i];}val[j][q]=((y%ell[q]<<21)+x+off[q])%ell[q];}t3+=now()-a;
   if(d==0&&r<3){for(int j=G;j<2*G;j++){int64_t e[256];exact(e,j);for(int i=0;i<256;i++)err=fmax(err,fabs(((double*)(n+j))[i]-e[i]*0x1p-26));}
    for(int j=0;j<NW;j++)for(int q=0;q<4;q++){__int128 s=0;for(int i=0;i<256;i++)s+=(__int128)((int64_t)W[256*j+i]-(1<<24))*pw[q][i];wrong+=(s-val[j][q])%ell[q]!=0;}}acc+=val[r%NW][0];}}
 printf("slots %d: pad error 2^%.0f, wrong values %d, wrong decodings %d, %.1f MB an address; per record: transforms %.0f us; per record and address: pads %.0f us, decoding %.0f us, headers %.0f us; a slot %.1f us (%d)\n",
  4*G,log2(err),wrong,chase_test(),(2048.*NK+1024.*(NW+G))/1e6,t0/R,t1/R/D,t2/R/D,t3/R/D,(t0+t1+t2+t3)/R/D/(4*G),(int)(acc&1));}
