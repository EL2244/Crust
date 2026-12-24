// gcc -O3 -march=native -fno-math-errno -fno-trapping-math validate.c -lm;  ./a.out [work]   (-DM, -DL and -DLQ set the rank, the number of levels and the bits of the ticket modulus)
// a validator's work on one full record with recomputed packing (checks 1 to 3 of Section C.6), and the aggregator's proof of work
// SHAKE256 is every hash; matrices, tickets and commitments are random; products are checked against integer arithmetic
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#ifndef M
#define M 22
#define L 5
#define LQ 21
#endif
#include "keccak.h"
#include "challenge.h"
#include "fft.h"
#define N (2<<L)
#define NW (2*M+24*(L-1))
#define LU (L<7?13:14)
#define TK (8*M*LQ)
static double now(){struct timespec t;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t);return t.tv_sec*1e6+t.tv_nsec/1e3;}
static uint8_t tk[N*TK+8],cp[32+N*1632],zb[4*TK+768*(12*(L-1)+6)+8],val[L][N/4][2*M*21+8],buf[1<<13],dg[2*N][32];
static int32_t D0[L][6][2*M][256],t[N][M*64],x[2*M][256],node[2][N/4][6*256];static P D[L][6][2*M],X[2*M];static double err;static int wrong;
static inline uint32_t bits(const uint8_t*b,long i,int n){u v;memcpy(&v,b+(i*n>>3),8);return v>>(i*n&7)&((1u<<n)-1);}
static inline void dig(int32_t*lo,int32_t*hi,int32_t a){*lo=(a+64&127)-64;*hi=((a-*lo>>7)+64&127)-64;}
static void put21(uint8_t*o,const u*v){U a=v[0]|(U)v[1]<<42|(U)v[2]<<84;u b=v[2]>>44|v[3]>>2;a|=(U)v[3]<<126;memcpy(o,&a,16);memcpy(o+16,&b,5);}
// digits x of one group at level j: their values at the four points, and the node above them
static void group(int j,int n,int32_t*out,uint8_t*v,int check){
 for(int e=0;e<n;e++){u r[4];for(int q=0;q<4;q++){int64_t s=0;for(int i=0;i<256;i++)s+=x[e][i]*(int64_t)pw[q][i];r[q]=(u)(s+(int64_t)(ell[q]<<15))%ell[q];}put21(v+21*e,r);load(X+e,x[e],1);}
 for(int r=0;r<6;r++){P o={0};mac(&o,D[j][r],X,n);ifft(&o);for(int i=0;i<256;i++)out[256*r+i]=(int64_t)rint(((double*)&o)[i])&0xffffff;
  if(check){int64_t s[256]={0};for(int e=0;e<n;e++)school(s,D0[j][r][e],x[e]);for(int i=0;i<256;i++){err=fmax(err,fabs(((double*)&o)[i]-s[i]));wrong+=(s[i]&0xffffff)!=out[256*r+i];}}}}
static double part[3];
static void record(int check){double a=now(),b;uint8_t seed[48]={0},vp[32];const uint8_t*zj=zb+4*TK;
 shake(cp,32,tk,N*TK);shake(zb,sizeof zb-8,cp,32);shake(seed,32,cp,sizeof cp);shake(seed,32,seed,40);challenge(seed,vp);b=now();part[0]+=b-a;
 for(int i=0;i<N;i++)for(int k=0;k<M*64;k++)t[i][k]=bits(tk+i*TK,k,LQ);
 for(int n=0;n<N/4;n++){for(int e=0;e<M;e++)for(int i=0;i<256;i++)dig(x[e]+i,x[M+e]+i,(t[4*n+i%4][64*e+i/4]+bits(zb,256*e+i,LQ)&(1<<LQ)-1)>>LQ-14);group(0,2*M,node[0][n],val[0][n],check&&!n);}
 for(int j=1;j<L;j++)for(int n=0;n<N/4>>j;n++){for(int s=0;s<2;s++)for(int e=0;e<6;e++)for(int i=0;i<256;i++)dig(x[12*s+e]+i,x[12*s+6+e]+i,(node[j-1&1][2*n+s][256*e+i]+bits(zj,256*(12*(j-1)+6*s+e)+i,24)&0xffffff)>>10);
  group(j,24,node[j&1][n],val[j][n],check&&!n);}
 static uint16_t top[1536];for(int i=0;i<1536;i++)top[i]=(node[L-1&1][0][i]+bits(zj,256*12*(L-1)+i,24)&0xffffff)>>24-LU;
 static u phi[N][4];for(int i=0;i<N;i++)for(int q=0;q<4;q++){u lo=0,hi=0;for(int k=0;k<M*64;k++){lo+=(g[q][k]&0x1fffff)*(uint32_t)t[i][k];hi+=(g[q][k]>>21)*(uint32_t)t[i][k];}phi[i][q]=((hi%ell[q]<<21)+lo)%ell[q];}
 a=now();part[1]+=a-b;
 for(int i=0;i<N;i++){uint8_t*o=buf;memcpy(o,cp+32+1632*i,1632);memcpy(o+=1632,cp,32);o+=32;for(int j=0;j<L;j++){int n=21*(j?24:2*M);memcpy(o,val[j][i>>2+j],n);o+=n;}
  put21(o,phi[i]);memcpy(o+21,vp,32);o[53]=i;shake(dg[N+i],32,buf,o+54-buf);}
 for(int i=N-1;i;i--)shake(dg[i],32,dg[2*i],64);
 memcpy(buf,top,192*LU);memcpy(buf+192*LU,dg[1],32);shake(tk,32,buf,96+192*LU);part[2]+=now()-a;}
int main(int c,char**v){keccak_init();fft_init();for(int j=0;j<L;j++)for(int r=0;r<6;r++)for(int e=0;e<2*M;e++){for(int i=0;i<256;i++)D0[j][r][e][i]=(lrand48()&0xffffff)-(1<<23);load(&D[j][r][e],D0[j][r][e],1);}
 for(long i=0;i<N*TK;i++)tk[i]=lrand48();for(long i=0;i<sizeof cp;i++)cp[i]=lrand48();
 for(int i=0;i<3;i++)record(1);int R=12800/N;memset(part,0,sizeof part);for(int i=0;i<R;i++)record(0);
 printf("slots %d vector %s: wrong products %d, rounding error 2^%.0f; a slot: salt, dither and challenge %.1f us, packing and values %.1f us, digests %.1f us, in all %.1f us\n",
  N,keccak_ok()?"ok":"wrong",wrong,log2(err),part[0]/R/N,part[1]/R/N,part[2]/R/N,(part[0]+part[1]+part[2])/R/N);
 if(c!=2)return 0; // with one argument, also time the proof of work, at one permutation for each nonce: 2^22 nonces, scaled to 2^24
 u z=0;double a=now();for(u n=0;n<1<<22;n++){u s[25]={1,2,3,4,n,0x1f};s[16]=1ULL<<63;perm(s);z+=(s[0]&0xffff)==0;}double b=now();
 for(u n=0;n<1<<22;n+=8){u8x s[25]={0};for(int i=0;i<4;i++)s[i]+=i+1;s[4]=(u8x){0,1,2,3,4,5,6,7}+n;s[5]+=0x1f;s[16]+=1ULL<<63;perm8(s);for(int i=0;i<8;i++)z-=(s[0][i]&0xffff)==0;}
 printf("proof of work: 2^24 hashes in %.1f s one at a time, %.1f s eight at a time%s\n",(b-a)*4e-6,(now()-b)*4e-6,z?" (the two disagree)":"");}
