// Pinned Ligero commitment: setup, encoder, tree. Include fields.h first (fields2() is called by pl_setup)
#define PZE _mm512_setzero_si512()
typedef uint16_t u16;
static int pl_n,pl_kd,pl_t,pl_NC,pl_s,pl_rho,pl_g,pl_mu,pl_lm,pl_k,pl_tl,pl_NZ,pl_K1,pl_K2,pl_H,pl_T=1<<30,pl_gz=8,pl_cheat,pl_nodes,pl_sp;// pl_sp: symbols s..s+sp-1 of the last cell are caller rows (om then has 8NC entries, 0 elsewhere in that cell)
#define PNR (8*pl_NC-(pl_sp?0:8))
#define PSS (pl_s+pl_sp)
#define PMK (((1ULL<<16*c)-1)|(((1ULL<<pl_sp)-1)*0x101ULL<<pl_s)<<16*c)
static Z*pl_C,*pl_E,*pl_N,*pl_Zc;static u64(*pl_TW)[4];static u16*pl_oc,*pl_gv,*pl_g2;static u128*pl_YP,*pl_a,*pl_b;static u8 pl_GI[16][16];static u64 pl_tm[12],pl_t0;static uint32_t pl_seed[8],pl_iv[8];
#define PLAP(i) {u64 t_=__rdtsc();pl_tm[i]+=t_-pl_t0;pl_t0=t_;}
static inline u128 pl_mul(u128 a,u128 b){__m128i x=_mm_loadu_si128((__m128i*)&a),y=_mm_loadu_si128((__m128i*)&b),p=_mm_set1_epi64x(0x87),l=_mm_clmulepi64_si128(x,y,0),h=_mm_clmulepi64_si128(x,y,17),m=_mm_clmulepi64_si128(x,y,1)^_mm_clmulepi64_si128(x,y,16);
 m^=_mm_clmulepi64_si128(h,p,1)^_mm_bslli_si128(h,8);l^=_mm_clmulepi64_si128(m,p,1)^_mm_bslli_si128(m,8);u128 r;_mm_storeu_si128((__m128i*)&r,l);return r;}
static u16 pl_X(int j,int m){u16 r=1;for(int i=0;j>>i;i++)if(j>>i&1)r=f16(r,pl_oc[m>>i]);return r;}
static void*pl_al(long n){void*p=aligned_alloc(1<<21,(n+(1<<21))>>21<<21);madvise(p,n,MADV_HUGEPAGE);memset(p,0,n);return p;}
static u64 pl_DM[256][16];static long pl_SE,pl_to;static int pl_tq,pl_nt=1;
#define PSC 8464
#define PW 12
#define PJ(j) (pl_pj?(j)&~255|((j)&15)<<4|(j)>>4&15:(j))
static int pl_pj;
#define PC(j,q) pl_C[(long)(q)*PSC+PJ(j)]
#define PE(x,q) pl_E[(q)*pl_SE+(x)]
static void pl_setup(int n,int kd,int t,int NC,int s,int rho,int g,int mu){static int d;if(!d){d=1;if(!EX[0])fields2();pl_TW=pl_al(32<<16);pl_oc=pl_al(2<<16);u16 cb[16];for(int i=0;i<11;i++)cb[i]=oc[1<<i];for(int i=11;i<16;i++){int c=256;while((f16(c,c)^c)!=cb[i-1])c++;cb[i]=c;}
  for(int m=0;m<65536;m++){u16 x=0;for(int i=0;i<16;i++)if(m>>i&1)x^=cb[i];pl_oc[m]=x;u8 a=x,b=x>>8;pl_TW[m][0]=MT[a];pl_TW[m][1]=MT[a^b];pl_TW[m][2]=MT[gm(b,NU)];pl_TW[m][3]=MT[b];}for(int c=0;c<256;c++)for(int b=0;b<16;b++)pl_DM[c][b]=MT[pl_X(b,c)];}
 pl_n=n;pl_kd=kd;pl_t=t;pl_NC=NC;pl_s=s;pl_rho=rho;pl_g=g;pl_mu=mu;pl_lm=mu?__builtin_ctz(mu):0;pl_k=(kd+t+16)&~15;pl_tl=pl_k-kd;pl_NZ=(NC+3)/4;pl_K1=pl_k+rho-1;pl_K2=pl_k+8*mu-1;pl_H=mu?pl_k/mu:pl_k;
 pl_pj=pl_K1<=1280&&n<=32768;pl_nt=n*pl_NZ>20000;pl_SE=n+272;pl_tq=n/16;pl_to=0;while(pl_tq%2==0)pl_to+=16*pl_tq,pl_tq/=2;pl_C=pl_al(64L*pl_NZ*PSC);pl_E=pl_al(64L*pl_NZ*pl_SE);pl_N=pl_al(64L*n);pl_Zc=pl_al(64L*pl_NZ*s*(rho+32)+2048);pl_gv=pl_al(2*8*8192);pl_g2=pl_al(2*8192);pl_YP=pl_al(16*8192);pl_a=pl_al(16*8192*2);pl_b=pl_al(16*8192*2);
 if(mu){for(int x=0;x<8192;x++){u16 y=1;for(int a=0;a<8;a++)((u8*)(pl_YP+x))[a]=y,((u8*)(pl_YP+x))[8+a]=y>>8,y=f16(y,pl_oc[x>>pl_lm]);}
  uint32_t M[16];for(int j=0;j<mu;j++){M[j]=1u<<16+j;for(int l=0;l<mu;l++){u16 v=0;for(int e=0;e<mu;e++)v^=f16(pl_X(j,e),pl_X(l,e));if(v>1)abort();M[j]|=v<<l;}}
  for(int c=0;c<mu;c++){int p=c;while(!(M[p]>>c&1))p++;uint32_t x=M[p];M[p]=M[c];M[c]=x;for(int r=0;r<mu;r++)if(r!=c&&M[r]>>c&1)M[r]^=x;}for(int j=0;j<mu;j++)for(int l=0;l<mu;l++)pl_GI[j][l]=M[j]>>16+l&1;}}
static __attribute__((noinline)) void pl_xof(const uint32_t*st,Z*out,int nz,int dom){Z cv[8],m[16];for(int i=0;i<8;i++)cv[i]=_mm512_set1_epi32(st[i]);for(int i=0;i<16;i++)m[i]=PZE;for(int c=0;c*16<nz;c++,out+=16){
 Z v0=cv[0],v1=cv[1],v2=cv[2],v3=cv[3],v4=cv[4],v5=cv[5],v6=cv[6],v7=cv[7],v8=_mm512_set1_epi32(IV[0]),v9=_mm512_set1_epi32(IV[1]),va=_mm512_set1_epi32(IV[2]),vb=_mm512_set1_epi32(IV[3]),vc=AD(_mm512_set1_epi32(c*16),_mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)),vd=_mm512_set1_epi32(dom|0x40000000),ve=PZE,vf=_mm512_set1_epi32(27);
 for(int r=0;r<7;r++){RD(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)}
 out[0]=X(v0,v8);out[1]=X(v1,v9);out[2]=X(v2,va);out[3]=X(v3,vb);out[4]=X(v4,vc);out[5]=X(v5,vd);out[6]=X(v6,ve);out[7]=X(v7,vf);out[8]=X(v8,cv[0]);out[9]=X(v9,cv[1]);out[10]=X(va,cv[2]);out[11]=X(vb,cv[3]);out[12]=X(vc,cv[4]);out[13]=X(vd,cv[5]);out[14]=X(ve,cv[6]);out[15]=X(vf,cv[7]);}}
#define PBF(a,b,m,big) {if(big)a=X3(a,AF(b,B128(pl_TW[m])),AF(_mm512_shuffle_epi32(b,0x4e),B128(pl_TW[m]+2)));else a=X(a,AF(b,B64(pl_TW[m][0])));b=X(a,b);}
INL void pl_f(Z*x,int base,const int nb){_Pragma("unroll")for(int l=3;l>=0;l--){_Pragma("unroll")for(int i=0;i<16;i++)if(!(i>>l&1)){int m=(base>>l)+((i>>l+1)<<1);PBF(x[i],x[i+(1<<l)],m,l<nb)}}}
// 16 values s[i*st] (+ nb-1 further blocks at bs with matrices dm), 4 layers, out o[i*so]
#define PK(n) static __attribute__((noinline)) void pl_p##n(const Z*s,long st,int nb,long bs,const u64*dm,Z*o,long so,int base){Z x[16];_Pragma("unroll")for(int i=0;i<16;i++)x[i]=s[i*st];int b=1;for(;b+1<nb;b+=2){Z p=B64(dm[b]),q=B64(dm[b+1]);const Z*u=s+b*bs,*v=u+bs;_Pragma("unroll")for(int i=0;i<16;i++)x[i]=X3(x[i],AF(u[i*st],p),AF(v[i*st],q));}if(b<nb){Z p=B64(dm[b]);const Z*u=s+b*bs;_Pragma("unroll")for(int i=0;i<16;i++)x[i]=X(x[i],AF(u[i*st],p));}pl_f(x,base,n);_Pragma("unroll")for(int i=0;i<16;i++)o[i*so]=x[i];}
PK(0)PK(1)PK(2)PK(3)PK(4)
INL void pl_p(const Z*s,long st,int nb,long bs,const u64*dm,Z*o,long so,int b){(b<256?pl_p0:b<512?pl_p1:b<1024?pl_p2:b<2048?pl_p3:pl_p4)(s,st,nb,bs,dm,o,so,b);}
#define PU(n,m) static __attribute__((noinline)) void pl_u##n##m(const Z*s,const u64*dm,Z*o,int base){for(int c=0;c<16;c++,s+=16,o++){Z x[16],y[16];_Pragma("unroll")for(int i=0;i<16;i++){x[i]=s[i];Z u=m>1?s[256+i]:PZE;if(m>3)u=X(u,AF(s[768+i],B64(dm[2])));if(m==2)x[i]=X(x[i],AF(u,B64(dm[1])));if(m>2)x[i]=X3(x[i],AF(u,B64(dm[1])),AF(s[512+i],B64(dm[2])));if(m>4)x[i]=X(x[i],AF(s[1024+i],B64(dm[4])));y[i]=X(x[i],u);}asm volatile(""::"r"(y):"memory");pl_f(x,base,n);_Pragma("unroll")for(int i=0;i<16;i++)o[17*i]=x[i],x[i]=y[i];pl_f(x,base+16,n);_Pragma("unroll")for(int i=0;i<16;i++)o[272+17*i]=x[i];asm volatile("":::"memory");}}
#define PV(n) PU(n,1)PU(n,2)PU(n,3)PU(n,4)PU(n,5)
PV(0)PV(1)PV(2)PV(3)
#define PY(n) {pl_u##n##1,pl_u##n##2,pl_u##n##3,pl_u##n##4,pl_u##n##5}
static void(*pl_u[4][5])(const Z*,const u64*,Z*,int)={PY(0),PY(1),PY(2),PY(3)};
// T has stride 17 per 16 points; layers >=4 of the 256-block at a of one zmm row with k coefficients -> T[256]; E = scratch row for k>1280
INL void pl_top(const Z*C,Z*E,Z*T,int a,int k){if(!pl_pj){if(a%4096==0)for(int i=0;i<256;i++)pl_p0(C+i,256,(k+4095-i)/4096,4096,pl_DM[a>>12],E+i,257,a>>8);for(int i=0;i<16;i++)pl_p(E+(a>>8&15)*257+i,16,1,0,0,T+(a>>8&1)*272+i,17,a>>4);}
 else if(a%512==0)pl_u[a<4096?0:a<8192?1:a<16384?2:3][(k-1)/256](C,pl_DM[a>>8],T,a>>4);}
#define PH(n) static __attribute__((noinline)) void pl_h##n(const Z*s,Z*o,Z*w,int base,int nt){Z x[16];_Pragma("unroll")for(int i=0;i<16;i++)x[i]=s[i];pl_f(x,base,n);if(nt){_Pragma("unroll")for(int i=0;i<16;i++)_mm512_stream_si512(o+i,x[i]);}else{_Pragma("unroll")for(int i=0;i<16;i++)o[i]=x[i];}trd(x,w);}
PH(0)PH(1)PH(2)PH(3)PH(4)
static void pl_tree(uint32_t*st){Z key[8];for(int i=0;i<8;i++)key[i]=_mm512_set1_epi32(pl_iv[i]);Z*p=pl_N;int q;for(q=pl_n/16;q%2==0;q/=2){for(int i=0;i<q/2;i++)b3(key,p+16*i,i,0x10000+q,p+8*q+8*i);p+=8*q;}hash(st,p,8*q,0x31);}
#include "commit.h"
