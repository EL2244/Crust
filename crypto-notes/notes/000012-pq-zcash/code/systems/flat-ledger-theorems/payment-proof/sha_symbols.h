// sha_symbols.h: symbols of the SHA-256 rows as templates over a lane type L (64 entries = two 32-bit words), and their filler
// L needs: x(a,b) xor; mu(a,b,m) product, exact on the bits of m (elsewhere anything, masked later); ck(a,c) a xor constant bits; mk(a,m) mask;
// ro(a,n,m) rotate both halves right by n, then mask; pr(a,ha,b,hb) low = half ha of a, high = half hb of b; pm(a,t) table t; bc(a,z); D2 = depth-2 form
#pragma once
#include <stdint.h>
namespace sh{ typedef uint64_t u64; typedef uint32_t u32;
enum{yRL0,yRL1,yRZ,yRI,yRO,yPL0,yPL1,yPZ,yPO,yPF,ySW0,ySW1,yWI,yWO,yWA,ySM,yZa,yZb,yZc,yZd,yCK1,yZe,yZf,yZg,yCK2,yYF,yYX,NS};
enum{gR=1,gP=2,gW=4,gM=8,gK1=16,gK2=32,gY=64};
static constexpr int GRP[NS]={gR,gR,gR,gR,gR,gP,gP,gP,gP,gP,gW,gW,gW,gW,gW,gM,gK1,gK1,gK1,gK1,gK1,gK2,gK2,gK2,gK2,gY,gY}; // RI, RO, PO: states as (a|b),(c|e),(f|g),(h|d); WI, WO: words 0-15, 24-39; WA: WI less bytes 22-37
static constexpr u32 KK[64]={0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static constexpr u32 IV[8]={0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
constexpr u64 D(u32 a){return a|(u64)a<<32;} constexpr u64 ALL=~0ULL,LO=0xffffffff,HI=LO<<32,M0=D(0x49249249),M1=D(0x92492492),M2=D(0x24924924),B0_=D(1),B31=D(1u<<31),C2=M0&~B0_,CK=M1&~B31&~D(2),XT=0x78000000F8000000ULL;
constexpr u64 WAM[3]={~(0xffffULL<<32),0,0xffffULL<<32};
// tables: 0, 1 spread the nine free bits (27-31, 59-62) to places 4,7,..,28 of the low, high half; 2, 3 gather them back. src(t,z) = source bit or -1
constexpr int xb(int m){return m<5?27+m:54+m;}
constexpr int src(int t,int z){if(t<2){int y=z-32*t; return y>=4&&y<=28&&y%3==1?xb((y-4)/3):-1;} int m=z>=27&&z<32?z-27:z>=59&&z<63?z-54:-1; return m<0?-1:32*(t-2)+4+3*m;}
#define SI template<class L> static inline __attribute__((always_inline))
#define SU _Pragma("GCC unroll 32")
SI L x3(const L&a,const L&b,const L&c){return L::x(L::x(a,b),c);}
SI L up(const L&a,u64 m){return L::ro(a,31,m);}
SI L mj(const L&a,const L&b,const L&c,u64 m){return L::x(a,L::mu(L::x(a,b),L::x(a,c),m));}
SI L cy(const L&a,const L&b,const L&c){return up(mj(a,b,c,~B31),~B0_);}
SI L z3(const L&a,const L&b,const L&c){return L::ck(L::x(x3(a,b,c),cy(a,b,c)),ALL);}
SI L z4(const L&x,const L&y,const L&q,const L&s){L n=L::ck(s,ALL); return z3(x3(x,y,n),cy(x,y,n),q);}
SI L sg(const L&a,int i,int j,int k,int sh){return x3(L::ro(a,i,ALL),L::ro(a,j,ALL),L::ro(a,k,sh?D(0xffffffffu>>k):ALL));}
SI L bl(const L&a,const L&b,u64 m){return L::x(L::mk(a,~m),L::mk(b,m));}
// three carry steps from c (carries at the places of m); p = a+b; returns the first two steps, s3 = the third
SI L c3(const L&p,const L&b,const L&c,u64 m,L&s3){u64 m1=m<<1&~B31,m2=m1<<1&~B31; L s1=up(L::x(b,L::mu(p,L::x(b,c),m)),m<<1),s2=up(L::x(b,L::mu(p,L::x(b,s1),m1)),m1<<1);
 if constexpr(L::D2){L b1=up(b,m2); s3=up(x3(b,L::mu(p,L::x(b,b1),m2),L::mu(L::mu(p,up(p,m2),m2),L::x(b1,up(s1,m2)),m2)),m2<<1);} else s3=up(L::x(b,L::mu(p,L::x(b,s2),m2)),m2<<1);
 return L::x(s1,s2);}
SI L a2(const L&a,const L&b,u64 cin,const L&st,int r,L&k){L c=L::ck(L::ro(st,29+r,C2),cin),p=L::x(a,b),s3,t=c3(p,b,c,M0,s3); k=L::x(k,L::ro(s3,3-r,ALL)); return x3(p,c,t);}
SI L aK(const L&a,u64 kk,const L&c0,L&s3){L c=L::x(c0,up(a,(kk&B0_)<<1)),p=L::ck(a,kk),b=L::ck(L::mk(a,0),kk),t=c3(p,b,c,M1&~B31,s3); return L::x(x3(p,c,t),L::mk(s3,B31));}
SI L wp(const L*x,int i,int j){return L::pr(x[i>>1],i&1,x[j>>1],j&1);}
// o.put(y,u,lane): lane u of symbol y, u rising from 0; o.low(y,y0): y = y0 as it stands, low halves only
template<class L,class O> static inline void gR_(const L*x,O&o,int g){L A[9],E[9]; A[0]=L::pr(x[11],0,x[11],0); A[1]=L::pr(x[21],0,x[12],0); A[2]=L::pr(x[20],1,x[13],0); A[3]=L::pr(x[20],0,x[14],0);
 E[0]=L::pr(x[23],0,x[16],0); E[1]=L::pr(x[22],1,x[17],0); E[2]=L::pr(x[22],0,x[18],0); E[3]=L::pr(x[21],1,x[19],0); SU for(int j=0;j<5;j++)A[4+j]=x[10+j],E[4+j]=x[15+j];
 L cb=L::pr(x[23],1,x[19],1),ka=L::mk(x[24],D(0x3fffffff)),kb=L::mk(cb,D(0x3fffffff));
 SU for(int j=0;j<5;j++){const L&e=E[j+3],&a=A[j+3]; o.put(yRL0,j,z4(x[j],sg(e,6,11,25,0),L::x(E[j+1],L::mu(e,L::x(E[j+2],E[j+1]),ALL)),x[5+j])); o.put(yRL1,j,z4(x[5+j],sg(a,2,13,22,0),mj(a,A[j+2],A[j+1],ALL),x[10+j]));
  if(j==4&&g&gP)o.low(yPZ,yRZ); o.put(yRZ,j,a2(x[j],L::ck(E[j],ALL),B0_,j<3?x[24]:cb,j%3,j<3?ka:kb));}
 SU for(int j=1;j<4;j++)o.put(yRL0,4+j,z3(A[j],x[5+j],L::ck(x[15+j],ALL)));
 o.put(yRL1,5,z3(bl(A[4],A[0],HI),bl(x[9],x[5],HI),L::ck(bl(x[19],x[15],HI),ALL)));
 L de=a2(bl(x[15],A[4],HI),L::ck(bl(x[5],x[9],HI),LO),1,cb,2,kb); o.put(yRL1,6,ka); o.put(yRL1,7,kb);
 if(g&gR){SU for(int u=0;u<3;u++)o.put(yRI,u,x[20+u]); o.put(yRI,3,L::pr(x[23],0,de,0)); o.put(yRO,0,L::pr(x[14],1,x[13],1)); o.put(yRO,1,L::pr(x[12],1,de,1)); o.put(yRO,2,L::pr(x[18],1,x[17],1)); o.put(yRO,3,L::pr(x[16],1,x[11],1));}
 if(g&gP){o.low(yPL0,yRL0); o.low(yPL1,yRL1); constexpr int q[8]={0,1,2,4,5,6,7,3}; SU for(int u=0;u<4;u++)o.put(yPF,u,z3(u<3?x[20+u]:bl(x[23],x[24],HI),L::pr(x[q[2*u]],1,x[q[2*u+1]],1),L::ck(L::pr(x[8+q[2*u]],1,x[8+q[2*u+1]],1),ALL)));
  o.put(yPF,4,L::mk(L::x(de,L::pr(x[24],1,x[24],1)),LO)); o.put(yPO,0,L::pr(x[13],0,x[12],0)); o.put(yPO,1,L::pr(x[11],0,x[18],0)); o.put(yPO,2,L::pr(x[17],0,x[16],0)); o.put(yPO,3,L::pr(x[15],0,x[10],0));}}
template<class L,class O> static inline void gW_(const L*x,O&o){SU for(int t=16;t<28;t++){L a=sg(wp(x,t-2,t+10),17,19,10,1),b=wp(x,t-7,t+5),c=sg(wp(x,t-15,t-3),7,18,3,1),d=wp(x,t-16,t-4),n=L::ck(wp(x,t,t+12),ALL),u=x3(a,b,c); o.put(t<24?ySW0:ySW1,t&7,z3(x3(u,d,n),cy(a,b,c),cy(u,d,n)));}
 SU for(int u=0;u<8;u++)o.put(yWI,u,x[u]),o.put(yWO,u,x[12+u]),o.put(yWA,u,u<2||u>4?x[u]:L::mk(x[u],WAM[u-2]));}
template<int T,class L,class O> static inline void gK_(const L*x,O&o){L k[5],s; SU for(int j=0;j<5;j++)k[j]=L::mk(x[20+j],D(0x7ffffff)|(T||j==4?0:XT));
 if(!T){SU for(int h=0;h<2;h++){L z=aK(x[h],KK[2*h]|(u64)KK[2*h+1]<<32,L::x(L::pm(x[20+2*h],0),L::pm(x[21+2*h],1)),s); o.put(yZa,2*h,L::mk(z,LO)); o.put(yZa,2*h+1,L::mk(L::pr(z,1,z,1),LO)); k[2*h]=L::x(k[2*h],L::pm(s,2)); k[2*h+1]=L::x(k[2*h+1],L::pm(s,3));}}
 SU for(int r=0;r<3;r++){SU for(int j=0;j<5;j++){int i=(T?10:4)+10*r+j,t=24*T+i; o.put((T?yZe:yZb)+r,j,aK(wp(x,i,i+5),KK[t]|(u64)KK[t+5]<<32,L::ro(x[20+j],28+r,CK),s)); k[j]=L::x(k[j],L::ro(s,4-r,CK>>(4-r)));}}
 SU for(int j=0;j<5;j++)o.put(T?yCK2:yCK1,j,k[j]);}
template<class L,class O> static inline void gM_(const L*x,O&o){constexpr u64 m=0xffffULL<<32; L s=L::bc(x[25],63),l=bl(x[4],x[2],m); o.put(ySM,0,L::x(x[3],L::mu(s,L::x(x[3],x[5]),ALL))); o.put(ySM,1,L::x(l,L::mu(s,L::x(l,bl(x[6],x[4],m)),ALL)));}
template<class L,class O> static inline void gY_(const L*x,O&o){SU for(int u=0;u<8;u++){o.put(yYF,u,z3(x[u],x[16+(u&1)],L::ck(x[8+u],ALL))); o.put(yYX,u,L::x(x[18+(u&1)],L::mu(L::bc(x[20],u>>1),L::x(x[8+u],x[18+(u&1)]),ALL)));}}
template<class L,class O> static inline void syms(const L*x,O&o,int g){if(g&(gR|gP))gR_(x,o,g); if(g&gW)gW_(x,o); if(g&gM)gM_(x,o); if(g&gK1)gK_<0>(x,o); if(g&gK2)gK_<1>(x,o); if(g&gY)gY_(x,o);}
// bits
struct LB{u64 v; static constexpr int D2=0; static LB x(LB a,LB b){return{a.v^b.v};} static LB mu(LB a,LB b,u64){return{a.v&b.v};} static LB ck(LB a,u64 c){return{a.v^c};} static LB mk(LB a,u64 m){return{a.v&m};}
 static LB ro(LB a,int n,u64 m){u32 l=a.v,h=a.v>>32; l=l>>n|l<<(32-n); h=h>>n|h<<(32-n); return{(l|(u64)h<<32)&m};} static LB pr(LB a,int i,LB b,int j){return{(a.v>>32*i&LO)|b.v>>32*j<<32};}
 static LB pm(LB a,int t){u64 r=0; for(int z=0;z<64;z++)if(src(t,z)>=0)r|=(a.v>>src(t,z)&1)<<z; return{r};} static LB bc(LB a,int z){return{-(a.v>>z&1)};}};
template<class L> struct OU{L y[NS][8]; int n[NS]; void put(int s,int u,const L&a){y[s][u]=a; n[s]=u+1;} void low(int s,int t){for(int u=0;u<n[t];u++)put(s,u,L::mk(y[t][u],LO));}}; // unpacked
// 64 scalars: T needs T::zero(), T::one(), ^, *
template<class T,int d2> struct LW{T v[64]; static constexpr int D2=d2; typedef LW W;
#define FZ(e) {W r; for(int z=0;z<64;z++)r.v[z]=e; return r;}
 __attribute__((noinline)) static W x(const W&a,const W&b)FZ(a.v[z]^b.v[z]) __attribute__((noinline)) static W mu(const W&a,const W&b,u64 m)FZ(m>>z&1?a.v[z]*b.v[z]:T::zero()) __attribute__((noinline)) static W ck(const W&a,u64 c)FZ(c>>z&1?a.v[z]^T::one():a.v[z]) __attribute__((noinline)) static W mk(const W&a,u64 m)FZ(m>>z&1?a.v[z]:T::zero())
 __attribute__((noinline)) static W ro(const W&a,int n,u64 m)FZ(m>>z&1?a.v[(z&32)|((z+n)&31)]:T::zero()) __attribute__((noinline)) static W pr(const W&a,int i,const W&b,int j)FZ(z<32?a.v[32*i+z]:b.v[32*j+z-32]) __attribute__((noinline)) static W pm(const W&a,int t)FZ(src(t,z)>=0?a.v[src(t,z)]:T::zero()) __attribute__((noinline)) static W bc(const W&a,int k)FZ(a.v[k])};
// filler on U = u32 or a vector of u32: h[0] = P, h[1..6] = R, h[7] = S1, h[8] = S2, 50 words each; P's child is left 0. FX(id, word): test hook
#ifndef FX
#define FX(i,w) (w)
#endif
template<class U> static inline U rr(U a,int n){return a>>n|a<<(32-n);}
template<class U> static inline void fillc(const U*cv,const U*w,U(*h)[50],U*fin,U*out){U W[64],Z[64],z=cv[0]^cv[0]; for(int i=0;i<9;i++)for(int l=33;l<50;l++)h[i][l]=z;
 for(int t=0;t<64;t++){if(t==40)for(int k=24;k<40;k++)h[8][k-24]=W[k]=FX(512+k,W[k]); W[t]=t<16?w[t]:FX(t,(rr(W[t-2],17)^rr(W[t-2],19)^W[t-2]>>10)+W[t-7]+(rr(W[t-15],7)^rr(W[t-15],18)^W[t-15]>>3)+W[t-16]); h[7+t/40][t<40?t:t-24]=W[t];}
 for(int t=0;t<64;t++){U x=h[t<34?7:8][t<34?t:t-24]; Z[t]=x+KK[t]+FX(576+t,z); U c=(Z[t]^x^KK[t])&(u32)CK; Z[t]=FX(64+t,Z[t]); if(t<4)for(int m=0;m<9;m++)h[7][40+2*t+m/5]|=(c>>(4+3*m)&1)<<(27+m%5); else{int q=(t-4)/10,j=(t-4)%10; h[7+q/3][40+2*(j%5)+j/5]|=c>>(4-q%3);}}
 U a=cv[0],b=cv[1],c=cv[2],d=FX(448,cv[3]),e=cv[4],f=cv[5],g=cv[6],k=cv[7];
 for(int q=0,t=0;q<7;q++){U*o=h[q]; if(q)a=FX(384+8*q,a),b=FX(385+8*q,b),c=FX(386+8*q,c),d=FX(387+8*q,d),e=FX(388+8*q,e),f=FX(389+8*q,f),g=FX(390+8*q,g),k=FX(391+8*q,k); o[40]=a;o[41]=b;o[42]=c;o[43]=e;o[44]=f;o[45]=g;o[46]=k;
  for(int j=0;j<(q?10:5);j++){int i=j%5,s=j/5,u=q||j<4?t:1000; U X=k+Z[t]+FX(128+u,z),T=FX(192+u,X+(rr(e,6)^rr(e,11)^rr(e,25))+(g^(e&(f^g)))),na=FX(256+u,T+(rr(a,2)^rr(a,13)^rr(a,22))+(a^((a^b)&(a^c)))),ne=d+T+FX(320+u,z);
   o[2*i+s]=X;o[10+2*i+s]=T;o[20+2*i+s]=na; if(j<9)o[30+2*i+s]=ne; o[i<3?48+s:s?39:47]|=((Z[t]^X^~k)&(u32)C2)>>(3-i%3); if(!j)o[47]|=((d^ne^~T)&(u32)C2)>>1; if(j==9)o[39]|=((d^ne^T)&(u32)C2)>>1;
   if(q||j<4)k=g,g=f,f=e,e=ne,d=c,c=b,b=a,a=na,t++;}}
 U s[8]={a,b,c,d,e,f,g,k}; for(int j=0;j<8;j++)h[0][2*j+1]=fin[j]=FX(456+j,s[j]),h[0][17+2*j]=out[j]=FX(464+j,fin[j]+cv[j]); h[0][49]=cv[3];}
}
