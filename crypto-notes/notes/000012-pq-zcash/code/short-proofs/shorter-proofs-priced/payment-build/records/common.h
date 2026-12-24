// common.h: ring, hash by the record format, values at the points, native Check
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "words.h"
typedef GF_ F; typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
extern "C"{u16 pw_b16(u16,u16),pw_bi(u16); F pw_mul(F,F),pw_inv(F); void pw_big_slow(const Rec*,Ent*,int);}
struct FE{F v={0,0};}; static FE operator^(const FE&a,const FE&b){return {a.v^b.v};} static FE&operator^=(FE&a,const FE&b){a.v^=b.v;return a;} static FE operator*(const FE&a,const FE&b){return {pw_mul(a.v,b.v)};} static void fx(FE&){}
#include "ring_symbols.h"
#define R(i,n) for(long i=0;i<(long)(n);i++)
#define PAD(t,w) ((u64)(w)|(u64)(t)<<51|0x9FULL<<56)
static void kp(u64*a){u8 s=1; R(r,24){u64 x=0,b[25],c[5]; R(j,7)x^=(u64)(s&1)<<(1<<j)-1,s=s<<1^(s>>7)*113; if(r<12)continue; R(i,5)c[i]=a[i]^a[i+5]^a[i+10]^a[i+15]^a[i+20]; R(i,25){u64 z=a[i]^c[(i+4)%5]^c[(i+1)%5]<<1^c[(i+1)%5]>>63; int k=Sym<FE>::rho(i); b[Sym<FE>::pi(i)]=k?z<<k|z>>64-k:z;} R(i,25)a[i]=b[i]^~b[i/5*5+(i+1)%5]&b[i/5*5+(i+2)%5]; *a^=x;}}
struct Sp{u64 A[25]={}; int n=0; void add(const void*p,long b){R(i,b/8){if(n==17)kp(A),n=0; u64 x; memcpy(&x,(u8*)p+8*i,8); A[n++]^=x;}} void end(u64 pad,void*o){if(n==17)kp(A); A[16]^=pad; kp(A); memcpy(o,A,64);}};
static void name(const u8*y,u8*o){Sp s; s.add(y,64); u8 t[64]; s.end(PAD(12,0),t); t[0]=(t[0]|1)^t[0]>>1&1; memcpy(o,t,32);}
static void tieall(Rec*r,const u8*B){R(i,r->p?4:2)name(B+B_PORT+64*i,r->nf[i/2][i%2]); name(B+B_B,r->a);}
static void col(const Rec*r,const u8*B,int q,u16(*c)[64]){const u8*p=B+B_C(r->beta,q); memset(c,0,128); memcpy(c,p,C0); memcpy(c+1,p+C0,128*RP*r->beta);}
static void path(const Rec*r,const u8*B,int q,u8*top){u16 c[32][64]; col(r,B,q,c); Sp s; u64 z=0; int n=nb(r->beta); const u8*e=B+B_C(r->beta,q)+C0+128*(n-1); if(XS)memcpy(s.A,c,2*SM),memcpy(s.A+SM/4,e,XS),s.n=17,memset(c,0,2*SM); R(k,n){s.add(c[k],128); if(k<n-1)s.add(&z,8);} s.end(PAD(27,0),top); R(l,10){const u8*y=e+XS+64*l; Sp t; int b=r->x[q]>>l&1; t.add(b?y:top,64); t.add(b?top:y,64); t.end(PAD(28,l+1),top);}}
static void digests(const Rec*r,const u8*B,u8(*d)[64]){int M=m3(r->beta);
 long o[8]={0,B_G,B_P1,B_P2,B_P3,B_V(M),B_Z(M),B_N(M)}; R(i,7){Sp s; if(i)s.add(d[i-1],64); s.add(B+o[i],o[i+1]-o[i]); if(!i)s.add(B+B_S(r->beta),4096); u32 n; memcpy(&n,B+o[7]+4*i,4); s.end(PAD(29,n|(u64)(i+1)<<32),d[i]);}}
static void vals(const Rec*r,const u8*B,u16*o){static __thread u16 a[64][1024]; const u8*z=B+B_Z(m3(r->beta)); memset(a,0,sizeof a); R(c,4)memcpy(a[16*c],z,2*KZ); for(int i=3;i>=0;i--)R(q,64)if(~q>>i&1){u16 w=pw_wb[q>>i]; R(j,1024)a[q|1<<i][j]^=a[q][j]^=pw_b16(w,a[q|1<<i][j]);} R(q,TQ){u16*p=a[r->x[q]>>10]; for(int i=9;i>=0;i--)R(j,1<<i)p[j]^=pw_b16(pw_wb[r->x[q]>>i],p[j+(1<<i)]); o[q]=*p;}}
static F kw(const u8*B,long o,long i){return pw_phi(B+o+16*i);} static F kd(const u8*B,long o,const F*w,long n){F s={0,0}; R(i,n)s^=pw_mul(w[i],kw(B,o,i)); return s;}
static int vent(int i){return i>=K0-KD?i-K0+KD+TH+1:i>TH&&i<=TH+KD?i+K0-KD-TH-1:i;} // the last KD entries of a row sit in the unread entries above TH
static F sum3(const u8*B,int M){F s[128]; pw_sum3(M,s); return kd(B,B_P3,s,n3(M)<128?n3(M):128);}
static F gate(const Rec*r,const u8*B,const F*P){static __thread FE v[K0],S[23*64]; Sym<FE>y; R(u,8)y.g[u].v=pw_img[u]; int M=m3(r->beta); R(i,K0)v[i].v=kw(B,B_V(M),vent(i)); y.run(v,(FE*)(P+PRC),S); R(z,64)S[768+z]=S[768+z]*v[63],S[832+z]=S[832+z]*v[62],S[896+z]=v[62]*v[63]; F s=kd(B,B_V(M)+16*K0,P+PS_(M),dlt(M)); R(i,K0)s^=pw_mul(v[i].v,P[PAL+i]); R(i,23*64)s^=pw_mul(S[i].v,P[PW_+i]); if(NSY>24)R(z,64)s^=pw_mul((v[62]*v[63]^y.g[1]*v[62]^y.g[2]*v[63]).v,P[PW_+1536+z]); return s;}
static F rdz(const Rec*r,const u8*B,const F*P){int M=m3(r->beta); F s=kd(B,B_V(M),P+PT_,K0)^kd(B,B_V(M)+16*K0,P+PU_(M),dlt(M)); R(i,1792)if(B[B_Z(M)+2*MU*(i+1)-2]&1)s^=P[PT_+i]; return s;}
static long stride(int b){return sizeof(Rec)+blen(b)+15&-16;} static int nz(F a){return !!(a[0]|a[1]);}
static F omega(const Rec*r,const u8*B,const Ent*T,int q){F y[1024]={},s; R(i,MD)y[i]=kw(B,B_G,i); for(int i=9;i>=0;i--){F w=pw_phib(pw_wb[r->x[q]>>i]); R(j,1<<i)y[j]^=pw_mul(w,y[j+(1<<i)]);} s=pw_mul(*y,r->be[q]); u16 c[32][64]; col(r,B,q,c); R(k,nb(r->beta))R(a,8)if(groups(k)>>a&1)s^=pw_mul(T[64*k+q].W[a],pw_phi(c[k]+8*a)); return s;}
static u16 ztest(const Rec*r,const u8*B,const Ent*T,int q,u16 z){u16 c[32][64],w; col(r,B,q,c); memcpy(&w,B+B_W(r->beta)+16*q,2); z^=pw_b16(w,T[q].R[SM]); R(k,nb(r->beta))for(int j=k?0:SM;j<64;j++)z^=pw_b16(c[k][j],T[64*k+q].R[j]); return z;}
// 1 iff byte i of the body is fixed to 0 and not sent
static int dropped(int be,long i){int M=m3(be); if(i>=B_V(M)+16*(K0-KD)&&i<B_V(M)+16*K0||i>=B_Z(M)+2*KY&&i<B_N(M)||i>=B_W(be)+16*TQ)return 1; if(i<B_C(be,0)||i>=B_S(be))return 0; i=(i-B_C(be,0))%(B_C(be,1)-B_C(be,0)); if(i>=C0)i+=128-C0; return i<128*nb(be)&&idle(i/128)>>i%128/2&1;}
// the receiver's part of the body, in place, from a body that ends in the unopened subroots
static void restore(const Rec*r,u8*B){static __thread Ent T[2048]; u8 t[64][64],*s=B+B_S(r->beta); int n=0,q=0; R(i,64)if(q<TQ&&r->x[q]>>10==i)path(r,B,q++,t[i]); else memcpy(t[i],s+64*n++,64); memcpy(s,t,4096); memset(s+4096,0,1024); pw_big(r,T); R(q,TQ)pw_unphi(omega(r,B,T,q),s+4096+16*q);}
// tests: changes a body so that it meets the four tests, the columns' tests and the record's digests, for a record whose coins are free
static void put(u8*B,long o,long i,F x){pw_unphi(kw(B,o,i)^x,B+o+16*i);}
static void seal(Rec*r,u8*B){u8 d[7][64]; R(q,TQ)path(r,B,q,B+B_S(r->beta)+64*(r->x[q]>>10)); digests(r,B,d); R(i,7)memcpy(r->d[i],d[i],C_WD);}
static void fit(Rec*r,u8*B){static __thread F P[9216]; static __thread Ent T[2048]; u16 val[TQ]; int be=r->beta,M=m3(be); pw_pub(r,P);
 put(B,B_V(M),0,rdz(r,B,P)); put(B,B_P3,0,kd(B,B_P3,P+PX3,n3(M))^gate(r,B,P)); put(B,B_P2,0,sum3(B,M)^kd(B,B_P2,P+PX2,156)); put(B,B_P1,63,kw(B,B_P1,63)^r->y0^kd(B,B_PORT,r->la,NPORT)); put(B,B_P1,0,kw(B,B_P2,31)^kd(B,B_P1,P+PX1,316));
 pw_big(r,T); vals(r,B,val); R(q,TQ){u8*w=B+B_W(be)+16*q; u16 c[8],x,l=0; pw_unphi(omega(r,B,T,q),w); while(pw_unphi(pw_mul(r->be[q]^F{1,0},pw_img[16*l]),c),!*c)l++; u8*u=B+B_C(be,q)+2*(SM+l); memcpy(&x,u,2); x^=pw_b16(ztest(r,B,T,q,val[q]),pw_bi(pw_b16(*c,T[q].R[SM]))); memcpy(u,&x,2); pw_unphi(omega(r,B,T,q),w);} seal(r,B);}
// bits: 0 digests and paths, 1-4 the four tests, 5 omega, 6 z fits, 7 Tie, 8 shape, 9 dropped bytes
static int check(const Rec*r,const u8*B,int slow=0){int e=0,M=m3(r->beta); if(r->beta<1||nb(r->beta)>32||r->p>>1)return 256; R(q,TQ)if(r->x[q]>>10<q||r->x[q]>>10>=q+NSEL||q&&r->x[q]>>10<=r->x[q-1]>>10)return 256; static __thread F P[9216]; static __thread Ent T[2048]; u16 val[TQ]; u8 d[7][64],t[64]; pw_pub(r,P); digests(r,B,d); R(i,7)e|=!!memcmp(d[i],r->d[i],C_WD); R(q,TQ)path(r,B,q,t),e|=!!memcmp(t,B+B_S(r->beta)+64*(r->x[q]>>10),64); R(i,blen(r->beta))if(B[i]&&dropped(r->beta,i))e|=512;
 e|=nz(kw(B,B_P1,63)^r->y0^kd(B,B_PORT,r->la,NPORT))<<1; e|=(nz(kw(B,B_P2,31)^kd(B,B_P1,P+PX1,316))|nz(sum3(B,M)^kd(B,B_P2,P+PX2,156)))<<2; e|=nz(kd(B,B_P3,P+PX3,n3(M))^gate(r,B,P))<<3; e|=nz(rdz(r,B,P))<<4;
 if(slow)pw_big_slow(r,T,1); else pw_big(r,T); vals(r,B,val); R(q,TQ)e|=nz(omega(r,B,T,q)^kw(B,B_W(r->beta),q))<<5|!!ztest(r,B,T,q,val[q])<<6;
 R(i,5){const u8*y=B+B_PORT+64*i; name(y,t); if(i==2|i==3&&!r->p){R(j,64)e|=!!y[j]<<7; R(j,32)e|=!!r->nf[1][i-2][j]<<7;}else e|=!!memcmp(t,i<4?r->nf[i/2][i%2]:r->a,32)<<7;} return e;}
