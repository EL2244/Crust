// h = TurboSHAKE256 (64 bytes out); nP, nG count permutations and oracle calls.
#pragma once
#include <cstdint>
#include <cstring>
static uint64_t nP=0,nG=0;
static void kp12(uint64_t*s){nP++;static const uint64_t RC[12]={0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
 static constexpr int R[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};uint64_t b[25],c[5];auto ro=[](uint64_t x,int n){return x<<n|x>>((64-n)&63);};
 for(int r=0;r<12;r++){
#pragma GCC unroll 5
 for(int x=0;x<5;x++)c[x]=s[x]^s[x+5]^s[x+10]^s[x+15]^s[x+20];
#pragma GCC unroll 25
 for(int i=0;i<25;i++)b[i/5+5*((2*(i%5)+3*(i/5))%5)]=ro(s[i]^c[(i+4)%5]^ro(c[(i+1)%5],1),R[i]);
#pragma GCC unroll 25
 for(int i=0;i<25;i++)s[i]=b[i]^(~b[i/5*5+(i+1)%5]&b[i/5*5+(i+2)%5]);
 s[0]^=RC[r];}}
struct TS{uint64_t s[25]={};int n=0;void in(const void*p,size_t l){auto*q=(const uint8_t*)p;while(l){if(!(n&7)&&l>=8){uint64_t w;memcpy(&w,q,8);s[n/8]^=w;n+=8;q+=8;l-=8;}else((uint8_t*)s)[n++]^=*q++,l--;if(n==136)kp12(s),n=0;}}
 void out(int D,void*o){((uint8_t*)s)[n]^=D;((uint8_t*)s)[135]^=128;kp12(s);memcpy(o,s,64);}};
