// gcc -O3 -march=native sumcheck_bench.c
#include <immintrin.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef __m512i V; typedef struct{V a,b,c;}F; // 8 elements, SoA
static inline void mul(V x,V y,V*e,V*o){*e=_mm512_clmulepi64_epi128(x,y,0);*o=_mm512_clmulepi64_epi128(x,y,0x11);}
static inline V red(V e,V o){V lo=_mm512_unpacklo_epi64(e,o),hi=_mm512_unpackhi_epi64(e,o);
 V t=_mm512_ternarylogic_epi64(_mm512_srli_epi64(hi,63),_mm512_srli_epi64(hi,61),_mm512_srli_epi64(hi,60),0x96);hi=_mm512_xor_si512(hi,t);
 return _mm512_ternarylogic_epi64(_mm512_ternarylogic_epi64(lo,hi,_mm512_slli_epi64(hi,1),0x96),_mm512_slli_epi64(hi,3),_mm512_slli_epi64(hi,4),0x96);}
#define X _mm512_xor_si512
#define X3(a,b,c) _mm512_ternarylogic_epi64(a,b,c,0x96)
static inline F fm(F x,F y){V e0,o0,e1,o1,e2,o2,e3,o3,e4,o4,e5,o5;mul(x.a,y.a,&e0,&o0);mul(x.b,y.b,&e1,&o1);mul(x.c,y.c,&e2,&o2);
 mul(X(x.a,x.b),X(y.a,y.b),&e3,&o3);mul(X(x.a,x.c),X(y.a,y.c),&e4,&o4);mul(X(x.b,x.c),X(y.b,y.c),&e5,&o5);
 V d3e=X3(e5,e1,e2),d3o=X3(o5,o1,o2);F r;r.a=red(X(e0,d3e),X(o0,d3o));r.b=red(X3(e3,e0,e5),X3(o3,o0,o5));r.c=red(X3(e4,e0,e1),X3(o4,o0,o1));return r;}

static inline F fx(F a,F b){F r={X(a.a,b.a),X(a.b,b.b),X(a.c,b.c)};return r;}
static long long TB[16][3][512];
static inline F ga(int t,V i){F r={_mm512_i64gather_epi64(i,TB[t][0],8),_mm512_i64gather_epi64(i,TB[t][1],8),_mm512_i64gather_epi64(i,TB[t][2],8)};return r;}
static inline F pe(int t,V i){F r={_mm512_permutexvar_epi64(i,_mm512_loadu_si512(TB[t][0])),_mm512_permutexvar_epi64(i,_mm512_loadu_si512(TB[t][1])),_mm512_permutexvar_epi64(i,_mm512_loadu_si512(TB[t][2]))};return r;}
#define K3(a,d,b,e,p0,p1,p2) F p0=fm(a,b),p2=fm(d,e),p1=fx(fx(fm(fx(a,d),fx(b,e)),p0),p2)
static double now(){struct timespec a;clock_gettime(CLOCK_MONOTONIC,&a);return a.tv_sec*1e3+a.tv_nsec/1e6;}
// synthetic two-layer sumcheck: 3 * 2^17 places, 4 groups of 3 factors, eq weight; cost only, random data
int main(){int n=(3<<17)/8;V*ix=aligned_alloc(64,64L*n);F*g=aligned_alloc(64,sizeof(F)*n*4L),*t=aligned_alloc(64,sizeof(F)*n*6L),*w=aligned_alloc(64,sizeof(F)*n);
 unsigned long s=88172645463325252UL;for(long i=0;i<8L*n;i++){s^=s<<13;s^=s>>7;s^=s<<17;((unsigned long*)ix)[i]=s;}for(long i=0;i<16*3*512;i++){s^=s<<13;s^=s>>7;s^=s<<17;((unsigned long*)TB)[i]=s;}
 V m9=_mm512_set1_epi64(511),m3=_mm512_set1_epi64(7);F r=ga(0,m3);
 for(int rep=0;rep<4;rep++){double t0=now();F h[6];for(int i=0;i<6;i++)h[i]=r;
  for(int c=0;c<4;c++)for(int i=0;i<n;i++)g[(long)c*n+i]=ga(c,_mm512_and_si512(_mm512_srli_epi64(ix[i],9*c),m9));
  w[0]=r;for(int i=1;i<n/2;i++)w[i]=fm(w[i/2],r);
  for(int m=n/2;m>=3;m/=2){for(int i=0;i<m;i++){F a[4],d[4];for(int c=0;c<4;c++){a[c]=g[(long)c*n+i];d[c]=fx(a[c],g[(long)c*n+i+m]);}
    F u=fm(a[0],w[i]),v=fm(d[0],w[i]);K3(u,v,a[1],d[1],p0,p1,p2);K3(a[2],d[2],a[3],d[3],q0,q1,q2);
    h[0]=fx(h[0],fm(p0,q0));h[1]=fx(h[1],fm(p1,q1));h[2]=fx(h[2],fm(p2,q2));h[3]=fx(h[3],fm(fx(p0,p1),fx(q0,q1)));h[4]=fx(h[4],fm(fx(p0,p2),fx(q0,q2)));h[5]=fx(h[5],fm(fx(p1,p2),fx(q1,q2)));}
   for(int c=0;c<4;c++)for(int i=0;i<m;i++){F a=g[(long)c*n+i];g[(long)c*n+i]=fx(a,fm(r,fx(a,g[(long)c*n+i+m])));}
   for(int i=0;i<m/2;i++)w[i]=fx(w[i],w[i+m/2]);}
  double t1=now();w[0]=r;for(int i=1;i<n/2;i++)w[i]=fm(w[i/2],r);int H=n/2;
  for(int m=n/2;m>=3;m/=2){for(int c=0;c<4;c++)for(int i=0;i<m;i++){F a[3],d[3];for(int e=0;e<3;e++){if(m==H){a[e]=pe(4+3*c+e,_mm512_srli_epi64(ix[i],9*c+3*e));d[e]=fx(a[e],pe(4+3*c+e,_mm512_srli_epi64(ix[i+m],9*c+3*e)));}else{F*p=t+(long)(3*c+e)*H;a[e]=p[i];d[e]=fx(a[e],p[i+m]);}}
    F u=fm(a[0],w[i]),v=fm(d[0],w[i]);K3(u,v,a[1],d[1],p0,p1,p2);
    h[0]=fx(h[0],fm(p0,a[2]));h[1]=fx(h[1],fm(p1,d[2]));h[2]=fx(h[2],fm(p2,a[2]));h[3]=fx(h[3],fm(p2,d[2]));}
   for(int q=0;q<12;q++){F*p=t+(long)q*H;if(m==H)for(int i=0;i<m;i++){F a=pe(4+q,_mm512_srli_epi64(ix[i],3*q)),b=pe(3,_mm512_srli_epi64(ix[i+m],3*q));p[i]=fx(a,b);}else for(int i=0;i<m;i++)p[i]=fx(p[i],fm(r,fx(p[i],p[i+m])));}
   for(int i=0;i<m/2;i++)w[i]=fx(w[i],w[i+m/2]);}
  double t2=now();F z=g[0];for(int i=0;i<6;i++)z=fx(z,h[i]);z=fx(z,t[1]);printf("top %.1f bottom %.1f sum %.1f ms %lx\n",t1-t0,t2-t1,t2-t0,(long)_mm512_reduce_add_epi64(X3(z.a,z.b,z.c))&15);}}
