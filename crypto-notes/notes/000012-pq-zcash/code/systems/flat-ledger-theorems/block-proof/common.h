// common.h: Check and Tie on a record, computed outside any circuit: ring, hash by the record format, values at the points. kp is TurboSHAKE's permutation, the last 12 rounds of Keccak-f.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "words.h"
typedef GF_ F; typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
extern "C"{u16 pw_b16(u16,u16),pw_bi(u16); F pw_mul(F,F); void pw_big_slow(const Rec*,F*,u16*);}
struct FE{F v={0,0};}; static FE operator^(const FE&a,const FE&b){return {a.v^b.v};} static FE&operator^=(FE&a,const FE&b){a.v^=b.v;return a;} static FE operator*(const FE&a,const FE&b){return {pw_mul(a.v,b.v)};} static void fx(FE&){}
#include "ring_symbols.h"
#define R(i,n) for(long i=0;i<(long)(n);i++)
#define PAD(t,w) ((u64)(w)|(u64)(t)<<51|0x9FULL<<56)
static void kp(u64*a){u8 s=1; R(r,24){u64 x=0,b[25],c[5]; R(j,7)x^=(u64)(s&1)<<(1<<j)-1,s=s<<1^(s>>7)*113; if(r<12)continue; R(i,5)c[i]=a[i]^a[i+5]^a[i+10]^a[i+15]^a[i+20]; R(i,25){u64 z=a[i]^c[(i+4)%5]^c[(i+1)%5]<<1^c[(i+1)%5]>>63; int k=Sym<FE>::rho(i); b[Sym<FE>::pi(i)]=k?z<<k|z>>64-k:z;} R(i,25)a[i]=b[i]^~b[i/5*5+(i+1)%5]&b[i/5*5+(i+2)%5]; *a^=x;}}
struct Sp{u64 A[25]={}; int n=0; void add(const void*p,long b){R(i,b/8){if(n==17)kp(A),n=0; u64 x; memcpy(&x,(u8*)p+8*i,8); A[n++]^=x;}} void end(u64 pad,void*o){if(n==17)kp(A); A[16]^=pad; kp(A); memcpy(o,A,64);}};
static void name(const u8*y,u8*o){Sp s; s.add(y,64); u8 t[64]; s.end(PAD(12,0),t); t[0]|=1; t[31]&=127; memcpy(o,t,32);}
static void col(const Rec*r,const u8*B,int q,u16(*c)[64]){const u8*p=B+B_C(r->beta,q); memset(c,0,128); memcpy(c,p,C0); memcpy(c+1,p+C0,128*r->beta);}
static void digests(const Rec*r,const u8*B,u8(*d)[64]){u8 top[TQ][64]; int M=r->M3; R(q,TQ){u16 c[32][64]; col(r,B,q,c); Sp s; u64 z=0; R(k,r->beta+1){s.add(c[k],128); if(k<r->beta)s.add(&z,8);} s.end(PAD(27,0),top[q]); R(l,9){const u8*y=B+B_C(r->beta,q)+C0+128*r->beta+64*l; Sp t; int b=r->x[q]%SWD>>l&1; t.add(b?y:top[q],64); t.add(b?top[q]:y,64); t.end(PAD(28,l+1),top[q]);}}
 long o[7]={0,B_G,B_P2,B_P3,B_V(M),B_Z(M),B_N(M)}; R(i,6){Sp s; if(i)s.add(d[i-1],64); s.add(B+o[i],o[i+1]-o[i]); if(!i)s.add(top,64*TQ); u32 n; memcpy(&n,B+o[6]+4*i,4); s.end(PAD(29,n|(u64)(i+1)<<32),d[i]);}}
static u16 g16(const u8*B,int M,int p,long j){const u8*a=p==SD?B+B_Z(M)+2*j:p<4?B+B_G+8*j+2*p:SD>7?B+B_GB+8*j+2*(p-4):p<6?B+B_GB+4*j+2*(p-4):B+B_GC+2*j; return p<SD&&j>=KK||j>=KZ?0:a[0]|a[1]<<8;}
static void vals(const Rec*r,const u8*B,u16(*o)[TQ]){static __thread u16 a[128][512],t[512]; R(p,SD+1){R(c,4)R(j,16384)a[32*c+j/512][j%512]=g16(B,r->M3,p,j); for(int i=4;i>=0;i--)R(q,128)if(~q>>i&1){u16 w=pw_wb[q>>i]; R(j,512)a[q|1<<i][j]^=a[q][j]^=pw_b16(w,a[q|1<<i][j]);} R(q,TQ){memcpy(t,a[r->x[q]>>9],1024); for(int i=8;i>=0;i--)R(j,1<<i)t[j]^=pw_b16(pw_wb[r->x[q]>>i],t[j+(1<<i)]); o[p][q]=t[0];}}}
static F kw(const u8*B,long o,long i){return pw_phi(B+o+16*i);} static F kd(const u8*B,long o,const F*w,long n){F s={0,0}; R(i,n)s^=pw_mul(w[i],kw(B,o,i)); return s;}
static F gate(const Rec*r,const u8*B,const F*P){static __thread FE v[K0],S[23*64]; Sym<FE>y; R(u,8)y.g[u].v=pw_img[u]; int M=r->M3; R(i,K0)v[i].v=kw(B,B_V(M),i); y.run(v,(FE*)(P+PRC),S); R(z,64)S[768+z]=S[768+z]*v[63],S[832+z]=S[832+z]*v[62],S[896+z]=v[62]*v[63]; F s=kd(B,B_V(M),P+PAL,K0)^kd(B,B_V(M)+16*K0,P+PS_(M),dlt(M)); R(i,23*64)s^=pw_mul(S[i].v,P[PW_+i]); return s;}
static F rdz(const Rec*r,const u8*B,const F*P){int M=r->M3; F s=kd(B,B_V(M),P+PT_,K0)^kd(B,B_V(M)+16*K0,P+PU_(M),dlt(M)); R(i,1792)if(B[B_Z(M)+16*i+14]&1)s^=P[PT_+i]; return s;}
static long stride(int b){return sizeof(Rec)+blen(b)+15&-16;} static int nz(F a){return !!(a[0]|a[1]);}
// bits: 0 digests, 1 first sum, 2 links of rounds, 3 gate test, 4 read-out of z, 5 g fits, 6 z fits, 7 Tie, 8 shape
static int check(const Rec*r,const u8*B,int slow=0){int e=0,M=r->M3; if(r->beta<1||r->beta>31||M!=m3(r->beta)||r->p>>1)return 256; R(q,TQ)if(r->x[q]/SWD!=q)return 256; static __thread F P[9216],A[2048]; static __thread u16 Rr[32*RS],val[SD+1][TQ]; u8 d[6][64],t[32]; pw_pub(r,P); digests(r,B,d); R(i,6)e|=!!memcmp(d[i],r->d[i],52);
 e|=nz(kw(B,B_P1,63)^r->y0^kd(B,B_PORT,r->la,NPORT))<<1; e|=(nz(kw(B,B_P2,31)^kd(B,B_P1,P+PX1,316))|nz(kw(B,B_P3,M-1)^kd(B,B_P2,P+PX2,156)))<<2; e|=nz(kd(B,B_P3,P+PX3,n3(M))^gate(r,B,P))<<3; e|=nz(rdz(r,B,P))<<4;
 (slow?pw_big_slow:pw_big)(r,A,Rr); vals(r,B,val); R(q,TQ){u16 c[32][64]; col(r,B,q,c); R(p,SD+1){u16 s=val[p][q]^(p<SD?c[0][38+p]:0); R(k,r->beta+1)for(int j=k?0:16;j<(k?64:38);j++)s^=pw_b16(c[k][j],p<SD?r->alpha[p][k][j]:Rr[RS*k+64*q+j]); e|=!!s<<(p<SD?5:6);}}
 R(i,5){const u8*y=B+B_PORT+64*i; name(y,t); if(i==2|i==3&&!r->p){R(j,64)e|=!!y[j]<<7; R(j,32)e|=!!r->nf[1][i-2][j]<<7;}else e|=!!memcmp(t,i<4?r->nf[i/2][i%2]:r->a,32)<<7;} return e;}
