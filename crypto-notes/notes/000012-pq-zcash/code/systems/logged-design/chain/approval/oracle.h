// oracle.h: every oracle call.
// G: one-block BLAKE2b-512 calls; tape regions = h under tk (long output).
#pragma once
#include "hashes.h"
#include <cstdio>
static void b2c(const uint64_t*w,uint64_t*o){nG++;static const uint64_t IV[8]={0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179},S[10]={0xfedcba9876543210,0x357b20c16df984ae,0x491763eadf250c8b,0x8f04a562ebcd1397,0xd386cb1efa427509,0x91ef57d438b0a6c2,0xb8293670a4def15c,0xa2684f05931ce7bd,0x5a417d2c803b9ef6,0x0dc3e9bf5167482a};
 uint64_t v[16];for(int i=0;i<8;i++)v[i]=v[8+i]=IV[i];v[0]^=0x01010040;v[12]^=128;v[14]=~v[14];auto ro=[](uint64_t x,int n){return x>>n|x<<(64-n);};
 for(int r=0;r<12;r++)for(int i=0;i<8;i++){int k=i/4;uint64_t s=S[r%10]>>8*i,&a=v[i%4],&b=v[4+(i+k)%4],&c=v[8+(i+2*k)%4],&d=v[12+(i+3*k)%4];a+=b+w[s&15];d=ro(d^a,32);c+=d;b=ro(b^c,24);a+=b+w[s>>4&15];d=ro(d^a,16);c+=d;b=ro(b^c,63);}
 for(int i=0;i<8;i++)o[i]=v[i]^v[8+i]^IV[i];o[0]^=0x01010040;}
struct GO{enum{W=64};uint64_t m[16];uint8_t*last60(){return(uint8_t*)m+68;}
 GO(const char*role,const void*d,uint64_t n,int a=1){auto*p=(const uint8_t*)d;uint64_t k=n?(n-1)/80:0,r=n-80*k,t=256|a|r<<16,y[8];char b[48];snprintf(b,48,"pq logged G %-28s",role);memset(m,0,128);memcpy(m+1,b,40);memcpy(m+6,p,r);p+=r;for(uint64_t i=0;i<k;i++,p+=80,t=a)*m=t|i<<32,b2c(m,y),memcpy(m+1,y,40),memcpy(m+6,p,80);*m=t|512;}
 void one(uint32_t j,void*o){((uint32_t*)m)[1]=j;b2c(m,(uint64_t*)o);}
 void at(int off,void*out,int len=32){for(uint64_t o[8];len>0;len-=32,off+=32,out=(uint8_t*)out+32){if(off%W==0||W>32&&len<=32&&off==32)one(off/W,o);memcpy(out,(uint8_t*)o+off%W,len<32?len:32);}}}; // stream of calls j = 0, 1, ..: bytes 0-3 ground, 32-63 link, coins from 64
static void tapekey(const void*tn,const void*d,int nb,void*tk){uint8_t m[640];memcpy(m,tn,32);memcpy(m+32,d,64*nb);GO("tk",m,32+64*nb).at(0,tk);}
static void tape(const void*tk,uint32_t n,void*o,int len){uint8_t m[64]={};
 TS h;uint64_t w=31ull<<51|8ull<<40|n;h.in(tk,32);h.n=128;h.in(&w,7);h.out(0x1f,m);for(;memcpy(o,h.s,len<136?len:136),len>136;len-=136)o=(uint8_t*)o+136,kp12(h.s); // h[tp + n](tk), long output
}
