// Decoding of Reed-Solomon words over K from errors and erasures, in the polynomial basis of Lin, Chung and Han on the points omega_y.
#include "params.h"
#include "decode.h"
#define BF _mm512_broadcast_i32x4
static F HI[4096]; AI F om(u32 x){return fx(WF[x&65535],HI[x>>16]);}
static void init(){static int d; if(d++)return; f_init(); for(int i=1;i<4096;i++)HI[i]=fx(HI[i&(i-1)],CB[16+__builtin_ctz(i)]);}
AI void bf(F*a,long h,F t,int inv){if(h<4)for(int i=0;i<h;i++){if(inv)a[i+h]=fx(a[i+h],a[i]); a[i]=fx(a[i],fm(t,a[i+h])); if(!inv)a[i+h]=fx(a[i+h],a[i]);}
 else for(long i=0;i<h;i+=4){V x=VL(a+i),y=VL(a+i+h); if(inv)y=vx(y,x); x=vx(x,vm(y,BF(t))); if(!inv)y=vx(y,x); VS(a+i,x);VS(a+i+h,y);}}
void rs_fft(F*a,int m,u32 b){init(); if(!m)return; long h=1L<<(m-1); bf(a,h,om(b>>(m-1)),0); rs_fft(a,m-1,b); rs_fft(a+h,m-1,b+h);}
static void ift(F*a,int m,u32 b){if(!m)return; long h=1L<<(m-1); ift(a,m-1,b); ift(a+h,m-1,b+h); bf(a,h,om(b>>(m-1)),1);}
// values on the first 2^s points of the coset at b
static void sub(F*a,int m,u32 b,int s){for(;m>s;m--){long h=1L<<(m-1); F t=om(b>>(m-1)); for(long i=0;i<h;i++)a[i]=fx(a[i],fm(t,a[i+h]));} rs_fft(a,s,b);}
// p = the product of x+omega_y over the erased y in the block at b; returns their number. A full block is s_m(x)+s_m(omega_b), and is not stored
static long loc(const u8*ok,F*p,F*w,int m,u32 b){long n=1L<<m,h=n/2; if(!m){p[0]=F1; return !ok[b];} long x=loc(ok,p,w,m-1,b),y=loc(ok,p+h,w,m-1,b+h); if(x+y==n)return n;
 memset(w,0,16*n); if(y==h)w[0]=om((b+h)>>(m-1)),w[h]=F1; else memcpy(w,p+h,16*(y+1)); memset(p+h,0,16*h); if(x==h)memset(p,0,16*h),p[0]=om(b>>(m-1)),p[h]=F1;
 if(!x)memcpy(p,w,16*n); else if(y){rs_fft(p,m,0);rs_fft(w,m,0); for(long i=0;i<n;i++)p[i]=fm(p[i],w[i]); ift(p,m,0);} return x+y;}
// to and from monomials: s_b is the sum of x^(2^j) over the j whose bits lie in b
static void mono(F*a,int m,int to){if(!m)return; long h=1L<<(m-1); int b=m-1; if(to)mono(a,b,1),mono(a+h,b,1);
 for(long e=0;e<h;e++){long d=to?e:h-1-e; for(int j=0;j<b;j++)if((j&b)==j)a[d+(1L<<j)]=fx(a[d+(1L<<j)],a[h+d]);} if(!to)mono(a,b,0),mono(a+h,b,0);}
// Berlekamp-Massey; c gets the monic polynomial whose roots are the error points
static int bm(const F*s,int n,F*c){F*C=calloc(3*n+3,16),*B=C+n+1,*T=B+n+1,b=F1; int L=0,m=1; C[0]=B[0]=F1; for(int i=0;i<n;i++,m++){F d=s[i]; for(int j=1;j<=L;j++)d=fx(d,fm(C[j],s[i-j])); if(fz(d))continue;
  F q=fm(d,finv(b)); memcpy(T,C,16*(n+1)); for(int j=0;j+m<=n;j++)C[j+m]=fx(C[j+m],fm(q,B[j])); if(2*L<=i){L=i+1-L; memcpy(B,T,16*(n+1)); b=d; m=0;}} for(int j=0;j<=L;j++)c[j]=C[L-j]; free(C); return L;}
long rs_decode(long N,long k,u8*ok,int R,F**w,int emax){init(); int K=1,s=0; while(1L<<K<N)K++; while(1L<<s<k)s++; long n=1L<<K,ne=0; F*p=malloc(16*n),*q=malloc(16*n),*g=malloc(16*n); u8*o=calloc(n,1); memcpy(o,ok,N);
 for(int pass=0;;pass++){long z=loc(o,p,q,K,0),red=n-z-k; if(red<0){ne=-1;break;} memcpy(q,p,16*n); rs_fft(p,K,0); sub(q,K,n,s); finvn(q,1<<s);
  F r=uf((u128)nanos()<<64|0x9e3779b97f4a7c15ULL); for(long y=0;y<n;y++){F x=F0; if(o[y])for(int i=0;i<R;i++)x=fx(fm(x,r),w[i][y]); g[y]=fm(x,p[y]);} ift(g,K,0); long bad=0; for(long i=n-red;i<n;i++)bad+=!fz(g[i]);
  if(bad){long T=2L*emax<red?2L*emax:red; int m=1; while(1L<<m<2*T&&m<K)m++; if(T>1L<<(m-1))T=1L<<(m-1); if(pass){ne=-1;break;} F*a=g+n-(1L<<m),*sy=malloc(16*T+16); mono(a,m,1); for(long j=0;j<T;j++)sy[j]=g[n-1-j];
   memset(g,0,16*n); int L=bm(sy,T,g); free(sy); mono(g,m,0); rs_fft(g,K,0); for(long y=0;y<N;y++)if(o[y]&&fz(g[y]))o[y]=0,ne++; if(ne!=L||2*L>T){ne=-1;break;} continue;}
  for(int i=0;i<R;i++){for(long y=0;y<n;y++)g[y]=o[y]?fm(w[i][y],p[y]):F0; ift(g,K,0); sub(g,K,n,s); for(long y=0;y<1L<<s;y++)g[y]=fm(g[y],q[y]); ift(g,s,n); memcpy(w[i],g,16*k);} break;}
 free(p);free(q);free(g);free(o); return ne;}
