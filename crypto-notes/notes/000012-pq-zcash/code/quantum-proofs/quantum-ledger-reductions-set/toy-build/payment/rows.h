// rows.h: Keccak on bit lanes, table builder, fill program
#include "circuit.h"
#include <immintrin.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <map>
#include <string>
#include <functional>
#include <algorithm>
#include <sys/mman.h>
u64 (*RW)[26][64]; Circ CI; int DELF=-1;
namespace circ{
typedef __m512i V; typedef unsigned __int128 u128;
#define AI static inline __attribute__((always_inline))
#define UN _Pragma("GCC unroll 32")
#define DIE(...) {printf(__VA_ARGS__);puts("");exit(1);}
static const u64 RC[24]={0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
static constexpr int RHO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define PIx(x,y) ((y)+5*((2*(x)+3*(y))%5))
AI u64 rol(u64 a,int r){r&=63; return r?a<<r|a>>(64-r):a;} AI V rol(V a,int r){return _mm512_rolv_epi64(a,_mm512_set1_epi64(r&63));}
AI V bc(u64 x){return _mm512_set1_epi64(x);}
template<class T> AI void lin(const T*A,T*B){T C[5]; UN for(int x=0;x<5;x++)C[x]=A[x]^A[x+5]^A[x+10]^A[x+15]^A[x+20]; UN for(int x=0;x<5;x++){T D=C[(x+4)%5]^rol(C[(x+1)%5],1); UN for(int y=0;y<5;y++)B[PIx(x,y)]=rol(A[x+5*y]^D,RHO[x+5*y]);}}
template<class T> AI void chi(const T*B,T*A){UN for(int i=0;i<25;i++)A[i]=B[i]^(~B[i/5*5+(i+1)%5]&B[i/5*5+(i+2)%5]);}
template<class T> AI void chv(const T*y,T*X){T c[25]; chi(y,c); UN for(int i=0;i<25;i++)X[i]=y[i]^(~y[i/5*5+(i+1)%5]&c[i/5*5+(i+2)%5]);}
template<class T> AI void linv(const T*B,T*A){T P[5],C[5]; UN for(int x=0;x<5;x++)UN for(int y=0;y<5;y++)A[x+5*y]=rol(B[PIx(x,y)],64-RHO[x+5*y]);
 UN for(int x=0;x<5;x++)P[x]=A[x]^A[x+5]^A[x+10]^A[x+15]^A[x+20]; UN for(int x=0;x<5;x++)C[x]=P[x]^P[(x+2)%5]^P[(x+3)%5];
 UN for(int i=0;i<6;i++){T D[5]; UN for(int x=0;x<5;x++)D[x]=C[x]^C[(x+80-(1<<i))%5]^rol(C[(x+(1<<i))%5],1<<i); UN for(int x=0;x<5;x++)C[x]=D[x];} UN for(int l=0;l<25;l++)A[l]^=C[l%5]^P[l%5];}
AI void rd8(V*A){V C[5],B[25];
#define X3(a,b,c) _mm512_ternarylogic_epi64(a,b,c,0x96)
 UN for(int x=0;x<5;x++)C[x]=X3(X3(A[x],A[x+5],A[x+10]),A[x+15],A[x+20]); UN for(int x=0;x<5;x++){V D=_mm512_rol_epi64(C[(x+1)%5],1); UN for(int y=0;y<5;y++)B[PIx(x,y)]=_mm512_rol_epi64(X3(A[x+5*y],D,C[(x+4)%5]),RHO[x+5*y]);}
 UN for(int i=0;i<25;i++)A[i]=_mm512_ternarylogic_epi64(B[i],B[i/5*5+(i+1)%5],B[i/5*5+(i+2)%5],0xd2);}
static void half(u64*A,int h,int a,int i,u64 sp=0){for(int r=0;r<12;r++){u64 B[25]; lin(A,B); chi(B,A); if(r%3==0){auto&g=RW[GR(h,i,r/3)]; UN for(int l=0;l<25;l++)g[l][a]=A[l]; g[25][a]=r?0:sp;} A[0]^=RC[rcix(h,i,0,r)];}}
static __attribute__((noinline)) void half8(V*S,int h,int a,int i,V sp,__mmask8 m){V A[25]; UN for(int l=0;l<25;l++)A[l]=S[l]; const u64*rc=RC+rcix(h,i,0,0); for(int s=0;s<4;s++){rd8(A); auto&g=RW[GR(h,i,s)]; if(m==255){UN for(int l=0;l<25;l++)_mm512_stream_si512((V*)&g[l][a],A[l]); _mm512_stream_si512((V*)&g[25][a],sp);}else{UN for(int l=0;l<25;l++)_mm512_mask_store_epi64(&g[l][a],m,A[l]); _mm512_mask_store_epi64(&g[25][a],m,sp);} sp=bc(0); A[0]^=bc(rc[3*s]); rd8(A); A[0]^=bc(rc[3*s+1]); rd8(A); A[0]^=bc(rc[3*s+2]);} UN for(int l=0;l<25;l++)S[l]=A[l];}
static __attribute__((noinline)) void kf8(V*S){V A[25]; UN for(int l=0;l<25;l++)A[l]=S[l]; for(int r=0;r<24;r++){rd8(A); A[0]^=bc(RC[r]);} S[0]=A[0];S[1]=A[1];}
static void hh(const u64*in,u64 pad,u64*o){u64 A[25]={},B[25]; memcpy(A,in,128); A[16]=pad; for(int r=12;r<24;r++){lin(A,B);chi(B,A);A[0]^=RC[r];} memcpy(o,A,64);}
struct Cell{int h,a,i,s;}; AI u64&LN(Cell c,int l){return RW[GR(c.h,c.i,c.s)][l][c.a];}
AI u64 msk(int n){return n>=64?~0ULL:(1ULL<<n)-1;}
AI u64 getb(const u64*r,int p,int n){int o=p&63; u64 x=r[64*(p>>6)]>>o; if(o+n>64)x|=r[64*(p>>6)+64]<<(64-o); return x&msk(n);} // row, stride 64
AI void xorb(u64*d,int st,int p,int n,u64 x){int o=p&63; d[st*(p>>6)]^=x<<o; if(o+n>64)d[st*(p>>6)+st]^=x>>(64-o);}
AI u64 pxor(u64 x){x^=x<<1;x^=x<<2;x^=x<<4;x^=x<<8;x^=x<<16;x^=x<<32; return x;}
static u64 tm(u64 a,u64 b,int l=3){if(!l){u64 r=0; for(;b;b>>=1,a=a<<1^(a>>7)*0x11b)if(b&1)r^=a; return r;} int h=4<<l; u64 a0=a&msk(h),a1=a>>h,b0=b&msk(h),b1=b>>h,t=tm(a1,b1,l-1); return (tm(a0,b0,l-1)^t)|(tm(a0,b1,l-1)^tm(a1,b0,l-1)^tm(t,l>1?1ULL<<h/2:0x21,l-1))<<h;} // low 8 bytes of the tower
static u64 MT[16][64]; AI u64 mmul(int k,u64 x){u64 r=0; for(int j=0;j<64;j++)r^=MT[k][j]&-(x>>j&1); return r;}
static const u64*mufile(){static u64 m[16]; FILE*f=fopen(getenv("MU")?getenv("MU"):"mu.bin","rb"); if(RT==2&&(!f||fread(m,8,16,f)!=16))DIE("mu") return m;} // tests of rows
static void app(const Pat&P,const u64*r,u64*d,int st){for(auto&p:P){if(p.mode>=pMUL){xorb(d,st,p.dst,64,mmul(p.mode-pMUL,getb(r,p.src,64))); continue;} u64 c=0,b=p.mode==pBC?-getb(r,p.src,1):0; for(int j=0;j<p.len;j+=64){int n=std::min(64,p.len-j); u64 x=b; if(p.mode!=pBC){x=getb(r,p.src+j,n); if(p.mode==pPRE){u64 y=pxor(x)^c; x^=y; c=-(y>>(n-1)&1);}} xorb(d,st,p.dst+j,n,x&msk(n));}}}
// ---- builder
static int fam(const char*n){for(size_t i=0;i<CI.fam.size();i++)if(!strcmp(CI.fam[i],n))return i; CI.fam.push_back(n); return CI.fam.size()-1;}
static int pid_(std::vector<Pat>&v,const Pat&p){static std::map<std::string,int> m[2]; auto&q=m[&v==&CI.xp]; std::string k((const char*)p.data(),p.size()*sizeof(Piece)); auto it=q.find(k); if(it!=q.end())return it->second; v.push_back(p); return q[k]=v.size()-1;}
static Piece CP(int s,int d,int n){return{(u16)s,(u16)d,(u16)n,pCOPY};} static Piece BC(int s,int d,int n){return{(u16)s,(u16)d,(u16)n,pBC};} static Piece PRE(int s,int d,int n){return{(u16)s,(u16)d,(u16)n,pPRE};} static Piece LL(int s,int d,int n){return CP(64*s,64*d,64*n);}
static void Tm(int cl,int i,int s,int y,int to,int pl,int sh,const char*f){CI.T.push_back({(u8)cl,(u8)i,(u8)s,(u8)y,(u8)to,(u8)pl,(u8)sh,(u16)fam(f)});}
static void Lo(int cl,int i,int s,int to,int pl,Pat p,const char*f){CI.L.push_back({(u8)cl,(u8)i,(u8)s,(u8)to,(u8)pl,(u16)pid_(CI.lp,p),(u16)fam(f)});}
static void Ko(int cl,int to,int pl,int u,u64 w,const char*f,int n=1){LocC c={(u8)cl,(u8)to,(u8)pl,(u16)fam(f)}; for(int k=0;k<n;k++)c.w[u+k]=w; CI.C.push_back(c);}
static u8 CALL[8][32]; // 1 first or only half, 2 second half
static void inner(int cl,int i){for(int s=0;s<3;s++)for(int g=0;g<4;g++)for(int k=0;k<2;k++)Tm(cl,i,s+k,(k?yX:yLF)+g,i,g<3?3*s+g:9,g<3?0:s,"junction"); CALL[cl][i]=1;}
static void call24(int cl,int i){inner(cl,i);inner(cl,i+1); CALL[cl][i+1]=2; for(int g=0;g<4;g++)for(int k=0;k<2;k++)Tm(cl,i+k,k?0:3,(k?yX:yLF)+g,i+1,g<3?10+g:9,g<3?0:3,"halves");}
static void entry(int cl,int i,const char*a,const char*b,const char*c){if(a)Tm(cl,i,0,yIa,i,10,0,a); if(b)Tm(cl,i,0,yIb,i,11,0,b); Tm(cl,i,0,yIc,i,12,0,c); Tm(cl,i,0,yI24,i,9,3,c);}
static void out8(int cl,int i,int to,int pl,const char*f,int n=3){for(int k=0;k<n;k++)Tm(cl,i,3,yOa+k,to,pl,0,f);}
static void androw(int cl,int i,int s,const char*f){Tm(cl,i,s,yAN,i,s,0,f); Lo(cl,i,s,i,s,{LL(16,0,8)},f);}
static const Stm*S_; static const Wit*W_; static Ports*P_; static u64 PUB[64][2]; static std::vector<std::function<void()>> PG,PG2; static std::vector<u32> e0,e1,r0,r1,o0,o1; static u32 neq;
static u128 ev(u32 e,int skip,int noport){u64 d[3]={}; for(u32 k=e0[e]+skip;k<e1[e];k++){End&x=CI.E[k]; if(!x.byp||S_->p)app(CI.xp[x.pat],&RW[GR(x.h,x.i,x.s)][0][x.a],d,1);} for(u32 k=r0[e];k<r1[e];k++){Rhs&x=CI.R[k]; const u64*w=x.kind==rCONST?x.w:x.kind==rPUB?PUB[x.idx]:(u64*)P_+2*x.idx; if(x.kind!=rPORT||!(noport&1))d[0]^=w[0],d[1]^=w[1];} if(!(noport&2))for(u32 k=o0[e];k<o1[e];k++){Om&x=CI.O[k]; for(int a=0;a<16;a++)d[x.q/4]^=(RW[GR(x.h,x.i,x.s)][25][a]>>16&1)<<(16*(x.q&3)+a);} return d[0]|(u128)d[1]<<64;}
static std::vector<std::pair<Cell,Pat>> FREE; static std::vector<const char*> FRN; // declared witness bits
static void wfree(Cell c,int p,int n,const char*nm){FREE.push_back({c,{CP(p,0,n)}}); FRN.push_back(nm);}
struct Q{u32 e; struct It{Cell c;int byp;Pat p;}; std::vector<It> it; u128 k_=0; std::vector<Rhs> r; size_t nt=0;
 Q(const char*f,int e_=-1){e=e_<0?neq++:e_; if(e>=e0.size()){e0.resize(e+1);e1.resize(e+1);r0.resize(e+1);r1.resize(e+1);o0.resize(e+1);o1.resize(e+1);CI.efam.resize(e+1,0xffff);} if(CI.efam[e]!=0xffff)DIE("equation twice") CI.efam[e]=fam(f);}
 Q&a(Cell c,Piece p,int byp=0){if(p.dst+p.len>128)DIE("wide %s",CI.fam[CI.efam[e]]) for(size_t j=nt;j<it.size();j++)if(!memcmp(&it[j].c,&c,sizeof c)&&it[j].byp==byp){it[j].p.push_back(p);return*this;} it.push_back({c,byp,{p}}); return*this;}
 Q&w(Cell c,int l,int n=2,int d=0){return a(c,LL(l,d,n));} Q&is(){nt=it.size(); return*this;} // items before is() are the target
 Q&k(u64 lo,u64 hi=0){k_^=lo|(u128)hi<<64; return*this;} Q&pub(int i){r.push_back({e,rPUB,(u16)i}); return*this;} Q&port(int i){r.push_back({e,rPORT,(u16)i}); return*this;}
 void end(){e0[e]=CI.E.size(); for(auto&x:it)CI.E.push_back({e,(u8)x.c.h,(u8)x.c.a,(u8)x.c.i,(u8)x.c.s,(u16)pid_(CI.xp,x.p),(u8)x.byp}); e1[e]=CI.E.size(); if(k_)r.push_back({e,rCONST,0,{(u64)k_,(u64)(k_>>64)}}); r0[e]=CI.R.size(); for(auto&x:r)CI.R.push_back(x); r1[e]=CI.R.size();}
 void def(){end(); u32 x=e; int n=nt; if(!n)DIE("no target") PG.push_back([x,n]{u128 v=ev(x,n,0); for(int j=0;j<n;j++){End&t=CI.E[e0[x]+j]; u64*r=&RW[GR(t.h,t.i,t.s)][0][t.a]; for(auto&p:CI.xp[t.pat])for(int o=0;o<p.len;o+=64){int m=std::min(64,p.len-o); xorb(r,64,p.src+o,m,getb(r,p.src+o,m)^((u64)(v>>(p.dst+o))&msk(m)));}}});}
 void omega(){end(); u32 x=e; o0[e]=CI.O.size(); for(int q=0;q<8;q++){int w=CI.O.size(); CI.O.push_back({e,u8(w/64),u8(w&31),u8(w>>4&2),u8(q)});} o1[e]=CI.O.size(); PG2.push_back([x]{u128 v=ev(x,0,2); for(u32 k=o0[x];k<o1[x];k++){Om&o=CI.O[k]; for(int a=0;a<16;a++)RW[GR(o.h,o.i,o.s)][25][a]|=(u64)(v>>(16*o.q+a)&1)<<16;}});} // two lanes of the word
 void dport(int i){port(i); end(); u32 x=e; PG.push_back([x,i]{u128 v=ev(x,0,1); memcpy((u64*)P_+2*i,&v,16);});}};
#if RT==1
enum{uPID=0,uPB=2,uA=4,uID=6,uCM=8,uRT=16,uE=20,uE1,uFEE,uL,uVP,uVN,uHM,NPUB=uHM+5}; enum{tY0=0,tY1=8,tB=16,tNU=20,tWR=22,tCT=26,tTG=1094};
#else
enum{uPID=0,uPB=2,uRT=4,uE=8,uE1,uFEE,uL,uVP,uVN,uHM,NPUB=uHM+5}; enum{tY0=0,tY1=8,tB=16,tO=30,tNU=66,tWR=68,tCT=72};
#endif
constexpr int HB=12,BO=8*OM; constexpr u64 TOP=0x80ULL<<56;
}
