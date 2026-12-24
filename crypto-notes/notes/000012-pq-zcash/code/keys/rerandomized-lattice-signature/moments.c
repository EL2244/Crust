// gcc -O2 -fopenmp moments.c -o moments
// exact counts N_p = #{(u_1..u_p) in mu_1024^p : sum = 0 mod q}, p=2,4,6,8 ; m_p = N_p / 2^p
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static const u64 q=12439554041857ULL;
static inline u64 mul(u64 a,u64 b){return (u128)a*b%q;}
static u64 pw(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
static inline u64 cls(u64 y){for(int i=0;i<10;i++)y=mul(y,y);return y;}
static void rs(u64*a,u64*b,size_t n){for(int s=0;s<48;s+=16){static size_t c[65537];for(int i=0;i<65537;i++)c[i]=0;for(size_t i=0;i<n;i++)c[((a[i]>>s)&65535)+1]++;for(int i=0;i<65536;i++)c[i+1]+=c[i];for(size_t i=0;i<n;i++)b[c[(a[i]>>s)&65535]++]=a[i];u64*t=a;a=b;b=t;}}
static void pr(const char*s,u128 x){char o[50];int i=49;o[i]=0;do{o[--i]='0'+x%10;x/=10;}while(x);printf("%s %s\n",s,o+i);}
// entries: class<<3 | weight ; after 3 passes the result is in b
static u128 fin(u64*a,u64*b,size_t n){rs(a,b,n);u128 S=0;size_t i=0;while(i<n){u64 k=b[i]>>3,w=0;while(i<n&&(b[i]>>3)==k)w+=b[i++]&7; if(k==0)S+=(u128)(1024*w)*(1024*w); else S+=(u128)1024*w*w;}return S;}
int main(){u64 z=0;for(u64 a=2;;a++){z=pw(a,(q-1)/1024);if(pw(z,512)==q-1)break;}
 static u64 U[1024];U[0]=1;for(int i=1;i<1024;i++)U[i]=mul(U[i-1],z);
 size_t N=(size_t)1024*1025*1026/6;u64*a=malloc(N*8),*b=malloc(N*8);size_t n=0;
 a[n++]=cls(1)<<3|1;pr("N2",fin(a,b,n));
 n=0;for(int i=0;i<1024;i++)a[n++]=cls((1+U[i])%q)<<3|1;pr("N4",fin(a,b,n));
 n=0;for(int i=0;i<1024;i++)for(int j=0;j<1024;j++)a[n++]=cls((1+U[i]+U[j])%q)<<3|1;pr("N6",fin(a,b,n));
 static size_t off[1025];off[0]=0;for(int i=0;i<1024;i++)off[i+1]=off[i]+(size_t)(i+1)*(i+2)/2;
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<1024;i++){size_t p=off[i];for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){int w=(i==j&&j==k)?1:(i==j||j==k)?3:6;a[p++]=cls((1+U[i]+U[j]+U[k])%q)<<3|w;}}
 pr("N8",fin(a,b,off[1024]));}
