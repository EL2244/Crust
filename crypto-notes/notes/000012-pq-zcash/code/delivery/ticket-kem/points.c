// gcc -O3 -march=native points.c
// exact count of primes p = 1 mod 512 in [2^41, 2^42): segmented sieve over m, p = 2^41 + 512 m + 1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u;static u pw(u a,u e,u n){u r=1;for(a%=n;e;e>>=1,a=a*a%n)if(e&1)r=r*a%n;return r;}
int main(){int M=1<<21,n=0;char*c=calloc(M+1,1);uint32_t*P=malloc(4*160000),*o=malloc(4*160000);
for(u i=3;i<=M;i+=2)if(!c[i]){P[n]=i;o[n++]=(i-((1ULL<<41)+1)%i)%i*pw(512,i-2,i)%i;for(u j=i*i;j<=M;j+=2*i)c[j]=1;}
uint32_t S=1<<20;char*s=malloc(S);u t=0;for(int g=0;g<4096;g++){memset(s,1,S);for(int i=0;i<n;i++){uint32_t j=o[i],p=P[i];for(;j<S;j+=p)s[j]=0;o[i]=j-S;}for(uint32_t j=0;j<S;j++)t+=s[j];if(!g)printf("first segment %lu\n",t);}
printf("primes %lu points %lu\n",t,256*t);}
