// hashes.h: BLAKE2b block, G, Keccak-p12, h, byte strings
#pragma once
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <vector>
#include <array>
#include <string>
#include <algorithm>
#include <map>
#include <set>
#include <unordered_set>
#include <unordered_map>
#include <memory>
#include <functional>
using namespace std; typedef uint64_t u64; typedef int64_t i64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8; typedef string B;
static const u64 IV[8]={0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179};
static constexpr u8 SG[12][16]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},{14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3},{11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4},{7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8},{9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13},{2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9},{12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11},{13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10},{6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5},{10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0},{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},{14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3}};
#define RR(x,n) ((x)>>(n)|(x)<<(64-(n)))
static void b2(const u8*in,u8*out){u64 m[16],v[16];memcpy(m,in,128);memcpy(v,IV,64);v[0]^=0x01010040;memcpy(v+8,IV,64);v[12]^=128;v[14]=~v[14];
#define GG(a,b,c,d,x,y) v[a]+=v[b]+x;v[d]=RR(v[d]^v[a],32);v[c]+=v[d];v[b]=RR(v[b]^v[c],24);v[a]+=v[b]+y;v[d]=RR(v[d]^v[a],16);v[c]+=v[d];v[b]=RR(v[b]^v[c],63);
#define RD(r) GG(0,4,8,12,m[SG[r][0]],m[SG[r][1]])GG(1,5,9,13,m[SG[r][2]],m[SG[r][3]])GG(2,6,10,14,m[SG[r][4]],m[SG[r][5]])GG(3,7,11,15,m[SG[r][6]],m[SG[r][7]])GG(0,5,10,15,m[SG[r][8]],m[SG[r][9]])GG(1,6,11,12,m[SG[r][10]],m[SG[r][11]])GG(2,7,8,13,m[SG[r][12]],m[SG[r][13]])GG(3,4,9,14,m[SG[r][14]],m[SG[r][15]])
 RD(0)RD(1)RD(2)RD(3)RD(4)RD(5)RD(6)RD(7)RD(8)RD(9)RD(10)RD(11)
 for(int i=0;i<8;i++)v[i]^=v[i+8]^IV[i];v[0]^=0x01010040;memcpy(out,v,64);}
static inline const u8*U(const B&s){return (const u8*)s.data();}
static B le(u64 x,int n){B s(n,0);memcpy(&s[0],&x,min(n,8));return s;} static u64 LE(const void*p,int n){u64 x=0;memcpy(&x,p,n);return x;}
static B zf(B s,size_t n){s.resize(n,0);return s;} static B hex(const B&s){B o;for(u8 c:s){o+="0123456789abcdef"[c>>4];o+="0123456789abcdef"[c&15];}return o;}
static B unhex(const B&s){B o;for(size_t i=0;i+1<s.size();i+=2)o+=(char)stoi(s.substr(i,2),0,16);return o;}
// G: the last block is kept, answers by number
struct GB{u8 b[128];GB(int a,const char*role,const void*d_,size_t n){const u8*d=(const u8*)d_;size_t r=n?(n-1)%80+1:0,k=(n-r)/80;memset(b,0,128);memset(b+8,' ',40);memcpy(b+8,"pq logged G ",12);memcpy(b+20,role,strlen(role));b[0]=a;b[1]=1;b[2]=r;memcpy(b+48,d,r);d+=r;
  for(u32 i=0;i<k;i++){u8 o[64];memcpy(b+4,&i,4);b2(b,o);b[1]=b[2]=0;memcpy(b+8,o,40);memcpy(b+48,d,80);d+=80;}b[1]|=2;}
 GB(int a,const char*role,const B&s):GB(a,role,s.data(),s.size()){}
 void blk(u32 j,u8*o){memcpy(b+4,&j,4);b2(b,o);} B out(size_t n,u32 j=0){B s((n+63)&~63ull,0);for(size_t i=0;i<n;i+=64)blk(j++,(u8*)&s[i]);s.resize(n);return s;}};
static B G(const char*role,const B&d,int a=1,size_t n=32){return GB(a,role,d).out(n);}
static u64 RC[24];static const int RO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
static inline u64 rl(u64 x,int n){return x<<n|x>>(-n&63);}
static void kp(u64*a){for(int r=12;r<24;r++){u64 c[5],d[5],b[25];
#pragma GCC unroll 5
 for(int x=0;x<5;x++)c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
#pragma GCC unroll 5
 for(int x=0;x<5;x++)d[x]=c[(x+4)%5]^rl(c[(x+1)%5],1);
#pragma GCC unroll 25
 for(int i=0;i<25;i++)b[i/5+5*((2*(i%5)+3*(i/5))%5)]=rl(a[i]^d[i%5],RO[i]);
#pragma GCC unroll 25
 for(int i=0;i<25;i++)a[i]=b[i]^(~b[i-i%5+(i+1)%5]&b[i-i%5+(i+2)%5]);
 a[0]^=RC[r];}}
static void hr(int t,u64 w,const void*d_,size_t n,u8*o){const u8*d=(const u8*)d_;u64 s[25]={},x[17];for(;n>128;){size_t k=min<size_t>(n,136);x[16]=0;memcpy(x,d,k);for(int i=0;i<17;i++)s[i]^=x[i];kp(s);d+=k;n-=k;}
 memset(x,0,128);memcpy(x,d,n);for(int i=0;i<16;i++)s[i]^=x[i];s[16]^=w|(u64)t<<51|0x9full<<56;kp(s);memcpy(o,s,64);}
static B H(int t,u64 w,const B&d,size_t n=64){B o(64,0);hr(t,w,d.data(),d.size(),(u8*)&o[0]);o.resize(n);return o;}
static B H2(int t,u64 w,const B&a,const B&b,size_t n=64){return H(t,w,zf(a,64)+b,n);}
static inline u64 sub(int k){return (u64)k<<40;}
static void finit(){u8 s=1;for(int r=0;r<24;r++){RC[r]=0;for(int j=0;j<7;j++){if(s&1)RC[r]|=1ull<<((1<<j)-1);s=s&128?(s<<1)^0x71:s<<1;}}}
struct Ref{const char*r;};
#define NO(c) throw Ref{c}
static B rdf(const B&n,bool must=1){FILE*f=fopen(n.c_str(),"rb");if(!f){if(must){fprintf(stderr,"no file %s\n",n.c_str());exit(2);}return "";}fseek(f,0,SEEK_END);B s(ftell(f),0);rewind(f);if(fread(&s[0],1,s.size(),f)!=s.size())exit(2);fclose(f);return s;}
