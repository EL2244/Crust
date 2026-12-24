#include "hash.h"
#include "field.h"
#include "params.h"
void fs_q(u8*,const void*,int,void*,int),fs_kept(u8*,const void*,int,void*,int),fs_long(u8*,const void*,int,int,void*,int);
#define U8 _Pragma("unroll")for(int i=0;i<8;i++)
#define ZR _mm512_setzero_si512()
#define NS 101
#define AS 15
static Z cel[1200],wt[1200],A[192][AS],S[2][64][AS],C[64][NS],W[64][49],B[56][33],rnd[1700],TV[64][4],TR_[2],dg[2][8][400],ut[420],rho[24],yy[48];static u8 AL buf[1<<16],salt[32];static int NZ,kg,Dg;int lc_cheat;u128 lc_ev[192];static __mmask64 mz_[2];
static Z*pM,*pT,*pS,*pL; // masks rows, test masks, seeds, salts inside rnd
INL void ctr(const Z*rk,Z c,Z*o,int n){for(int i=0;i<n;i+=5){Z y[5];_Pragma("unroll")for(int j=0;j<5;j++)y[j]=X3(c,rk[0],_mm512_set4_epi32(0,0,0,4*(i+j)));_Pragma("unroll")for(int r=1;r<14;r++){_Pragma("unroll")for(int j=0;j<5;j++)y[j]=_mm512_aesenc_epi128(y[j],rk[r]);}_Pragma("unroll")for(int j=0;j<5;j++)o[i+j]=_mm512_aesenclast_epi128(y[j],rk[14]);}}
INL Z cb(int id){return _mm512_mask_mov_epi32(B128(salt),0x3333,_mm512_setr_epi32(0,id,0,0,1,id,0,0,2,id,0,0,3,id,0,0));} // block = ctr32|id32|salt[8..16)
void lc_rand(const void*sd,int f){Z s[2]={B128(sd),B128((u8*)sd+16)},rk[15];memcpy(salt,(u8*)sd+32,32);sched(s,rk);int n=((R-3)*(kd-1)-f+3)/4,a=3*kg,b=(D-64)*hs/4,c=ng*2*sl;ctr(rk,cb(65535),rnd,n+a+b+32+c);memcpy((u128*)cel+8+f,rnd,64*n);pM=rnd+n;pT=pM+a;pS=pT+b;pL=pS+32;}
#define BS(a,b,m) {a=X(a,AF(b,m));b=X(a,b);}
#define BF(a,b,m,big) {if(big)a=X3(a,AF(b,B128(TW[m])),AF(_mm512_shuffle_epi32(b,0x4e),B128(TW[m]+2)));else a=X(a,AF(b,B64(TW[m][0])));b=X(a,b);}
INL void f8(Z*x,int base,const int nbig){_Pragma("unroll")for(int l=2;l>=0;l--){U8 if(!(i>>l&1))BF(x[i],x[i+(1<<l)],(base>>l)+((i>>l+1)<<1),l<nbig)}}
INL void i8(Z*x,int base){_Pragma("unroll")for(int l=0;l<3;l++){U8 if(!(i>>l&1)){Z*a=x+i,*b=a+(1<<l);*b=X(*a,*b);*a=X(*a,AF(*b,B64(TW[(base>>l)+((i>>l+1)<<1)][0])));}}}
ND(2)ND(3)ND(4)ND(5)static int nbk;static u64 l20;static Z CM[2][32],PA,PB_,PC,PD;
INL Z tag(int p,int st){return _mm512_add_epi64(B64(*(u64*)salt<<16|p),_mm512_setr_epi64(0,st,2*st,3*st,4*st,5*st,6*st,7*st));}
INL Z ldr(const u128*p,int i,int g,Z d){p+=8+(kd-1)*i+4*g;if(g<i/4)return _mm512_loadu_si512(p);if(g>i/4)return _mm512_loadu_si512(p-1);int k=2*(i%4);return _mm512_mask_loadu_epi64(_mm512_mask_loadu_epi64(d,(1<<k)-1,p),252<<k&255,p-1);}
#define UL _mm512_unpacklo_epi64
#define UH _mm512_unpackhi_epi64
#define P2 _mm512_permutex2var_epi8
static __attribute__((noinline)) void cv(const Z*a,const Z*M,Z*o){Z t[16];U8 t[2*i]=P2(a[2*i],PA,a[2*i+1]),t[2*i+1]=P2(a[2*i],PB_,a[2*i+1]);asm volatile(""::"r"(t):"memory");const u64*y=(u64*)t;Z c[16];
 U8{Z u=B64(y[16*i]),v=B64(y[16*i+1]);c[2*i]=X(AF(u,M[0]),AF(v,M[2]));c[2*i+1]=X(AF(u,M[1]),AF(v,M[3]));}
 _Pragma("nounroll")for(int k=2;k<16;k+=2){Z m0=M[2*k],m1=M[2*k+1],m2=M[2*k+2],m3=M[2*k+3];U8{Z u=B64(y[16*i+k]),v=B64(y[16*i+k+1]);c[2*i]=X3(c[2*i],AF(u,m0),AF(v,m2));c[2*i+1]=X3(c[2*i+1],AF(u,m1),AF(v,m3));}}
 U8 o[2*i]=P2(c[2*i],PC,c[2*i+1]),o[2*i+1]=P2(c[2*i],PD,c[2*i+1]);}
typedef struct{Z a,b,c,d,e,f;}W6;
#define MAC(s,l,h,m,r) {Z r0=(r)[0],r1=(r)[1];s.a=X(s.a,CL(l,r0,0));s.b=X(s.b,CL(l,r0,1));s.c=X(s.c,CL(m,r1,0));s.d=X(s.d,CL(m,r1,1));s.e=X(s.e,CL(h,r0,16));s.f=X(s.f,CL(h,r0,17));}
#define MC2(s,x,r,y,q) {Z l=(x)[0],h=(x)[1],L=(y)[0],H=(y)[1],m=X(l,h),M=X(L,H),r0=(r)[0],r1=(r)[1],q0=(q)[0],q1=(q)[1];s.a=X3(s.a,CL(l,r0,0),CL(L,q0,0));s.b=X3(s.b,CL(l,r0,1),CL(L,q0,1));s.c=X3(s.c,CL(m,r1,0),CL(M,q1,0));s.d=X3(s.d,CL(m,r1,1),CL(M,q1,1));s.e=X3(s.e,CL(h,r0,16),CL(H,q0,16));s.f=X3(s.f,CL(h,r0,17),CL(H,q0,17));}
INL void fin(W6 s,Z*o){o[0]=red(s.a,X3(s.c,s.a,s.e),s.e);o[1]=red(s.b,X3(s.d,s.b,s.f),s.f);}
// Hankel test out_i=sum_b rho[i+b]W_b: blocks of 8 rows W_b, nine products for outputs 0-3; mk selects those that further outputs need
static void test(){static Z q[3][9][8][2];u128*p=(u128*)rho;int n8=(R+7)/8,mk=hs==4?0:hs==5?27:hs==6?63:hs==7?255:511;
#define ST(d,v) {Z t_=bk(v);d[0]=t_;d[1]=sw(t_);}
 for(int b=0;b<n8;b++)for(int h=0;h<3;h++){u128 t[7];for(int i=0;i<7;i++)t[i]=p[8*b+4+i]^(h?p[8*b+8*h-8+i]:0);for(int k=0;k<3;k++){u128 u[3];for(int i=0;i<3;i++)u[i]=t[2+i]^(k?t[4*k-4+i]:0);ST(q[h][3*k][b],u[1])ST(q[h][3*k+1][b],u[0]^u[1])ST(q[h][3*k+2][b],u[1]^u[2])}}
 for(int g=0;g<Dg;g+=2){Z o[2][9][2];
#define V_(b,i,j) W[8*(b)+(i)][g+j]
#define E1(b,j,h,p,r,s,t) (r<0?V_(b,h+p,j):s<0?X(V_(b,h+p,j),V_(b,h+r,j)):X3(X(V_(b,h+p,j),V_(b,h+r,j)),V_(b,h+s,j),V_(b,h+t,j)))
#define KK(k,p,r,s_,t_) {W6 s={0},t={0};for(int b=0;b<n8;b++){Z l=E1(b,0,0,p,r,s_,t_),h=E1(b,1,0,p,r,s_,t_),L=E1(b,0,4,p,r,s_,t_),H=E1(b,1,4,p,r,s_,t_),m=X(l,h),M=X(L,H),x=X(l,L),y=X(h,H),z=X(m,M),*p0=q[0][k][b],*p1=q[1][k][b],*p2=q[2][k][b],r0=p0[0],r1=p0[1],u0=p1[0],u1=p1[1];\
   if(mk>>k&1){Z v0=p2[0],v1=p2[1],c;c=CL(x,r0,0);s.a=X3(s.a,c,CL(l,u0,0));t.a=X3(t.a,c,CL(L,v0,0));c=CL(x,r0,1);s.b=X3(s.b,c,CL(l,u0,1));t.b=X3(t.b,c,CL(L,v0,1));c=CL(z,r1,0);s.c=X3(s.c,c,CL(m,u1,0));t.c=X3(t.c,c,CL(M,v1,0));\
    c=CL(z,r1,1);s.d=X3(s.d,c,CL(m,u1,1));t.d=X3(t.d,c,CL(M,v1,1));c=CL(y,r0,16);s.e=X3(s.e,c,CL(h,u0,16));t.e=X3(t.e,c,CL(H,v0,16));c=CL(y,r0,17);s.f=X3(s.f,c,CL(h,u0,17));t.f=X3(t.f,c,CL(H,v0,17));}\
   else{s.a=X3(s.a,CL(x,r0,0),CL(l,u0,0));s.b=X3(s.b,CL(x,r0,1),CL(l,u0,1));s.c=X3(s.c,CL(z,r1,0),CL(m,u1,0));s.d=X3(s.d,CL(z,r1,1),CL(m,u1,1));s.e=X3(s.e,CL(y,r0,16),CL(h,u0,16));s.f=X3(s.f,CL(y,r0,17),CL(h,u0,17));}}fin(s,o[0][k]);if(mk>>k&1)fin(t,o[1][k]);}
  KK(0,0,1,2,3)KK(1,0,2,-1,0)KK(2,1,3,-1,0)KK(3,0,1,-1,0)KK(4,0,-1,0,0)KK(5,1,-1,0,0)KK(6,2,3,-1,0)KK(7,2,-1,0,0)KK(8,3,-1,0,0)
  for(int j=0;j<4;j++){Z*c=o[j/2][0]+j%2,*u=ut+j/2*4*Dg+g+j%2,a=X(c[0],c[2]),b=X(c[0],c[4]);u[0]=X3(a,c[6],c[8]);u[Dg]=X3(b,c[6],c[10]);u[2*Dg]=X3(a,c[12],c[14]);u[3*Dg]=X3(b,c[12],c[16]);}}
 for(int g=0;g<hs*Dg;g+=16)cv(ut+g,CM[1],ut+g);for(int s=0;s<hs;s++)for(int j=0;j<D;j++)((__m128i*)ut)[s*D+j]^=((__m128i*)A[j])[R+s];
 if(hb){u8*o=(u8*)(ut+hf*Dg);for(int j=0;j<D;j++){u64 t[2];memcpy(t,o+16*j,16);memcpy(o+hb*j,t,8);memcpy(o+hb*j+hb/2,t+1,8);}}}
static void hashn(Z(*s)[AS],int p,const Z*sa,Z*o){Z w[128];memcpy(w,sa,128*sl);for(int z=0;z<NZ;z++){Z x[8];U8 x[i]=s[i][z];trq(x,w+2*sl+8*z);}memcpy(w+NW,C[0]+NW,64*(20*nbk-NW));spgp(w,nbk,tag(p,1),l20,o);}
static void tree(u8*root){u64 t[512];int c=4;memcpy(t,salt,32);for(int k=0;k<2;k++){int n=k?8:ng,l=0;for(;l<nl[k];l++){int a=ar[k][l];n/=a;for(int q=0;q<n;q++)(a<3?nd2:a<4?nd3:a<5?nd4:nd5)(dg[k][l]+4*a*q,dg[k][l+1]+4*q);}for(int i=0;i<32*n;i++)t[c++]=((u64*)(dg[k][l]+i/32*4+i%4))[i/4%8];}spg1(t,c,66,root);}
void lc_commit(u8*st,const void*pre,int pl,void*coins,int n){
 for(int g=0;g<16;g++){Z s[2],rk[15],r1[15],a=pS[2*g],b=pS[2*g+1];s[0]=_mm512_shuffle_i64x2(a,b,0x88);s[1]=_mm512_shuffle_i64x2(a,b,0xdd);sched(s,rk);for(int i=0;i<4;i++){for(int r=0;r<15;r++)r1[r]=B128((u128*)(rk+r)+i);ctr(r1,cb(4*g+i),S[0][4*g+i],(NW+7)/8);}}
 for(int b=0;b<8;b++){Z sa[8],x[8];U8 x[i]=_mm512_loadu_si512((u128*)S[0][8*b+i]+R+hs);trq(x,sa);U8{Z*l=S[0][8*b+i]+NZ-1;*l=_mm512_maskz_mov_epi8(mz_[0],*l);}hashn(S[0]+8*b,8*b,sa,dg[1][0]+4*b);for(int z=0;z<NZ;z++){U8 x[i]=S[0][8*b+i][z];i8(x,8*b);U8 A[8*b+i][z]=x[i];}}
 for(int j=0;j<8;j++)for(int z=0;z<NZ;z++){Z x[8];U8 x[i]=A[8*i+j][z];i8(x,0);U8 A[8*i+j][z]=x[i];}
 for(int z=0;4*z<R;z++)for(int j=0;j<D;j+=16){Z a[16],o[16];if(j<64){for(int i=0;i<16;i++)a[i]=A[j+i][z];cv(a,CM[0],o);for(int g=0;g<16;g+=4)tr4(o+g);for(int i=0;i<4&&4*z+i<R;i++)for(int g=0;g<2;g++)W[4*z+i][j/4+2*g]=UL(o[8*g+i],o[8*g+4+i]),W[4*z+i][j/4+2*g+1]=UH(o[8*g+i],o[8*g+4+i]);}
  else{for(int i=0;i<4;i++){int b=4*z+i;for(int g=0;g<4;g++){int c=(j-mu)/4+g;a[4*g+i]=b>=R||c>=kg?ZR:b<2?pM[b*kg+c]:b==R-1?pM[2*kg+c]:ldr(cel,b-2,c,ZR);}for(int g=0;g<2;g++)W[b][j/4+2*g]=UL(a[8*g+i],a[8*g+4+i]),W[b][j/4+2*g+1]=UH(a[8*g+i],a[8*g+4+i]);}
   for(int g=0;g<16;g+=4)tr4(a+g);cv(a,CM[1],o);for(int i=0;i<16;i++)A[j+i][z]=o[i];}}
 for(int j=64;j<D;j++){memcpy((u128*)A[j]+R,(u128*)pT+hs*(j-64),128);A[j][NZ-1]=_mm512_maskz_mov_epi8(mz_[0],A[j][NZ-1]);}
 {Z u=TR_[0],v=TR_[1];
#define PS1(N) for(int j=0;j<4;j++){const u64*a=(u64*)A[j];Z*c=C[j]+2*sl;for(int w=0;w<2*(R+hs);w++){Z x[16];U_(16)x[i]=i<N?X3(B64(a[32*AS*i+w]),AF(B64(a[32*AS*(i+16)+w]),u),AF(B64(a[32*AS*(i+32)+w]),v)):X(B64(a[32*AS*i+w]),AF(B64(a[32*AS*(i+16)+w]),u));\
  _Pragma("unroll")for(int l=3;l>=0;l--){U_(16)if(!(i>>l&1))BS(x[i],x[i+(1<<l)],TV[(8>>l)+(i>>l+1)][0])}U_(16)c[4*NS*i+w]=x[i];}}
  PS1(12)}
 for(int b=0;b<16;b++){Z*c=C[4*b],m[3][4];U_(4)m[0][i]=TV[16+b][i],m[1][i]=TV[32+2*b][i],m[2][i]=TV[33+2*b][i];for(int w=2*sl;w<NW;w+=2){Z x[4],y[4];U_(4)x[i]=c[NS*i+w],y[i]=c[NS*i+w+1];
#define BB(i,k,m) x[i]=X3(x[i],AF(x[k],m[0]),AF(y[k],m[2]));y[i]=X3(y[i],AF(y[k],m[1]),AF(x[k],m[3]));x[k]=X(x[k],x[i]);y[k]=X(y[k],y[i]);
   BB(0,2,m[0])BB(1,3,m[0])BB(0,1,m[1])BB(2,3,m[2])U_(4)c[NS*i+w]=x[i],c[NS*i+w+1]=y[i];}
  // test hook: a negative lc_cheat, set only by test.c, commits to columns that are off the code
  for(int i=0;i<4;i++){memcpy(c+NS*i,pL+2*sl*(4*b+i),128*sl);if(4*b+i<-lc_cheat)((u8*)(c+NS*i+9))[8*(b&3)+8]^=1;spgp(c+NS*i,nbk,tag(64+4*b+i,64),l20,dg[0][0]+4*(4*b+i));}}
 for(int e=1;e<=xc;e++){int l=8+e;Z u=B64(TW[l][0]),v=B64(TW[l/2][0]),x[8];for(int j=0;j<8;j++)for(int z=0;z<NZ;z++){U8 x[i]=X3(A[8*i+j][z],AF(A[64+8*i+j][z],u),AF(A[128+8*i+j][z],v));f8(x,8*l,0);U8 S[e][8*i+j][z]=x[i];}
  for(int b=0;b<8;b++){for(int z=0;z<NZ;z++){U8 x[i]=S[e][8*b+i][z];f8(x,64*l+8*b,2);U8 S[e][8*b+i][z]=x[i];}hashn(S[e]+8*b,64*l+8*b,pL+2*sl*(56+8*e+b),dg[0][0]+4*(56+8*e+b));}}
 u8 t[1200];memcpy(t,pre,pl);parw(t+pl);memcpy(buf,salt,32);tree(buf+32);memcpy(t+pl+32,buf+32,32);
#ifdef ZKT
 memset(t+pl+32,0,64);
#endif
 memset(rho,0,sizeof rho);fs_q(st,t,pl+64,rho,R+hs-1);test();hlong(ut,D*hB/16,30,buf+64);fs_kept(st,buf+64,32,coins,n);int k=kd+E_;for(int s=0;s<hf;s++)memcpy(buf+oU+16*k*s,(u128*)ut+s*D+D-k,16*k);memcpy(buf+oU+16*k*hf,(u8*)ut+16*D*hf+hb*(D-k),hb*k);}
#include "open.h"
