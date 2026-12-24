/* BLAKE3 compression, GF(2^8), GF(2^128) = GF(2^8)[z]/(z^16+z^3+z+BC), and the AES relation.
   Sets: -DA256 (AES-256 key), default (AES-128 key), -DNDW=4 (AES-128 key, 16-byte nodes). */
#include <stdint.h>
typedef uint8_t u8;typedef uint32_t u32;
#ifndef TAU
#define TAU 15
#endif
#define BC 6
#ifdef A256
#define KB 32
#define NC 476 /* 473 used; places 441..443 (witness bytes 473..475) are zero, unsent, unconstrained */
#define PAD 3
#define KS 52
#define XR 16
#else
#define KB 16
#define NC 200
#define PAD 0
#define KS 40
#define XR 0
#endif
#define NL KB
#define LB (NC+32)
#define NG ((NC+15)/16)
#define NB ((NC+31)/16)
#define LC ((LB+32+63)/64)
#ifndef NDW
#define NDW 8
#endif
static void cp(void*d,const void*s,int n){u8*a=d;const u8*b=s;while(n--)*a++=*b++;}
static void zr(void*d,int n){u8*a=d;while(n--)*a++=0;}
static inline void xw(u32*d,const u32*s,int n){for(int i=0;i<n;i++)d[i]^=s[i];}
unsigned calls,emuls;
static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
#define RR(x,n) ((x)>>(n)|(x)<<(32-(n)))
#define G(a,b,c,d,x,y) a+=b+m[x];d=RR(d^a,16);c+=d;b=RR(b^c,12);a+=b+m[y];d=RR(d^a,8);c+=d;b=RR(b^c,7);
#define RN(a,b,c,d,e,f,g,h,i,j,k,l,n,o,p,q) G(v0,v4,v8,v12,a,b)G(v1,v5,v9,v13,c,d)G(v2,v6,v10,v14,e,f)G(v3,v7,v11,v15,g,h)G(v0,v5,v10,v15,i,j)G(v1,v6,v11,v12,k,l)G(v2,v7,v8,v13,n,o)G(v3,v4,v9,v14,p,q)
/* one BLAKE3 compression, 64 B out; (t0,t1) = address */
__attribute__((noinline)) static void cmp(const u32*cv,const u32*m,u32 t0,u32 t1,u32*o){calls++;
u32 v0=cv[0],v1=cv[1],v2=cv[2],v3=cv[3],v4=cv[4],v5=cv[5],v6=cv[6],v7=cv[7],v8=IV[0],v9=IV[1],v10=IV[2],v11=IV[3],v12=t0,v13=t1,v14=64,v15=0x1b;
RN(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)RN(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)RN(3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1)RN(10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6)
RN(12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4)RN(9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7)RN(11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13)
o[8]=v8^cv[0];o[9]=v9^cv[1];o[10]=v10^cv[2];o[11]=v11^cv[3];o[12]=v12^cv[4];o[13]=v13^cv[5];o[14]=v14^cv[6];o[15]=v15^cv[7];
o[0]=v0^v8;o[1]=v1^v9;o[2]=v2^v10;o[3]=v3^v11;o[4]=v4^v12;o[5]=v5^v13;o[6]=v6^v14;o[7]=v7^v15;}
typedef struct{u32 st[16];u32 n;}ch;
static void absorb(ch*c,const void*p,int n){u32 b[16];const u8*q=p;while(n>0){int k=n<64?n:64;if(k<64)zr(b,64);cp(b,q,k);cmp(c->st,b,c->n++,1,c->st);q+=k;n-=k;}}
static void xof(const u32*key,u32 dom,void*out,int nb){u32 z[16];zr(z,64);for(int i=0;i<nb;i++)cmp(key,z,i,dom,(u32*)out+16*i);}
static u32 grind(ch*c,u32 mask,u32 dom,u32*o,int fixed,u32 ctr){u32 b[16];zr(b,64);if(fixed){b[0]=ctr;cmp(c->st,b,0,dom,o);return (o[8]&mask)!=0;}
 for(b[0]=ctr;;b[0]++){cmp(c->st,b,0,dom,o);if(!(o[8]&mask))return b[0];}}
static inline u8 xt(u8 a){return a<<1^(0x1b&-(a>>7));}
static inline u32 xt4(u32 a){return (a&0x7f7f7f7f)<<1^((a>>7&0x01010101)*0x1b);}
static u8 gm(u8 a,u8 b){u8 r=0;for(int i=0;i<8;i++){r^=a&-(b>>i&1);a=xt(a);}return r;}
static u8 ginv(u8 a){u8 r=1;for(int i=0;i<7;i++){a=gm(a,a);r=gm(r,a);}return r;}
typedef union{u32 w[4];u8 b[16];}E;
static inline void mz(E*a){u8 h=a->b[15];a->w[3]=a->w[3]<<8|a->w[2]>>24;a->w[2]=a->w[2]<<8|a->w[1]>>24;a->w[1]=a->w[1]<<8|a->w[0]>>24;a->w[0]=a->w[0]<<8^gm(h,BC)^(u32)h<<8^(u32)h<<24;}
static E sm(E a,u8 s){E r={{0,0,0,0}};for(int i=0;i<8;i++){u32 k=-(u32)(s>>i&1);for(int j=0;j<4;j++){r.w[j]^=a.w[j]&k;a.w[j]=xt4(a.w[j]);}}return r;}
static E em(E a,E b){emuls++;E t[8],r={{0,0,0,0}};t[0]=a;for(int i=1;i<8;i++)for(int j=0;j<4;j++)t[i].w[j]=xt4(t[i-1].w[j]);
 for(int p=15;p>=0;p--){mz(&r);u32 s=b.b[p];for(int i=0;i<8;i++){u32 k=-(s>>i&1);r.w[0]^=t[i].w[0]&k;r.w[1]^=t[i].w[1]&k;r.w[2]^=t[i].w[2]&k;r.w[3]^=t[i].w[3]&k;}}return r;}
static inline E ea(E a,E b){xw(a.w,b.w,4);return a;}
static inline u8 rl(u8 a,int n){return a<<n|a>>(8-n);}
static inline u8 Lf(u8 a){return a^rl(a,1)^rl(a,2)^rl(a,3)^rl(a,4);}
static inline u8 Li(u8 a){return rl(a,1)^rl(a,3)^rl(a,6);}
#define SR(i) (((i)+4*((i)&3))&15)
/* F2-affine map: U -> s[NC] and the t of the last round. cst: add constants. y given: compute the witness and the ciphertext y */
#ifndef A256
static int lin(u8*U,int cst,u8*s,u8*tl,const u8*pid,u8*y){u8 rk[16],c=cst?0x63:0,rc=cst,o[16];int bad=0;cp(rk,U,16);
 for(int i=0;i<16;i++)s[40+i]=rk[i]^(pid?pid[i]:0);
 for(int r=0;r<10;r++){for(int i=0;i<4;i++){u8 x=rk[12+((i+1)&3)];s[4*r+i]=x;if(y){U[16+4*r+i]=ginv(x);bad|=!x;}}
  for(int i=0;i<4;i++)rk[i]^=Lf(U[16+4*r+i])^c;rk[0]^=rc;rc=xt(rc);for(int i=4;i<16;i++)rk[i]^=rk[i-4];
  u8*t=r<9?U+56+16*r:tl;if(y)for(int i=0;i<16;i++){t[i]=ginv(s[40+16*r+i]);bad|=!t[i];}
  if(r==9){for(int i=0;i<16;i++)if(y)y[i]=Lf(t[SR(i)])^c^rk[i];else t[SR(i)]=Li(rk[i]^c);break;}
  for(int i=0;i<16;i++)o[i]=Lf(t[SR(i)])^c;
  for(int k=0;k<16;k+=4){u8 a=o[k]^o[k+1]^o[k+2]^o[k+3];for(int i=0;i<4;i++)s[56+16*r+k+i]=o[k+i]^a^xt(o[k+i]^o[k+((i+1)&3)])^rk[k+i];}}
 return bad;}

static void kap(u8*ka,const u8*pid,const u8*y){cp(ka,pid,16);for(int i=0;i<16;i++)ka[16+SR(i)]=Li(y[i]);}
#define KROW(i) ((i)<16?40+(i):168+(i))
#define KOTH(i) ((i)<16?NC+KROW(i):KROW(i))
#else
/* AES-256 on the fixed blocks 0 and 1 (pid, if given, is added to both: test vector only) */
static int lin(u8*U,int cst,u8*s,u8*tl,const u8*pid,u8*y){u8 k[240],c=cst?0x63:0,rc=cst,o[16];int bad=0,n=0;cp(k,U,32);
 for(int w=8;w<60;w++){u8*p=k+4*w;if(w&3){for(int i=0;i<4;i++)p[i]=p[i-32]^p[i-4];continue;}
  for(int i=0;i<4;i++,n++){u8 x=p[((i+!(w&4))&3)-4];s[n]=x;if(y){U[32+n]=ginv(x);bad|=!x;}p[i]=p[i-32]^Lf(U[32+n])^c;}
  if(!(w&4)){p[0]^=rc;rc=xt(rc);}}
 s[441]=s[442]=s[443]=0;if(y)U[473]=U[474]=U[475]=0;
 for(int b=0;b<2;b++){u8 q[16],tt[16];for(int i=0;i<16;i++)q[i]=k[i]^(pid?pid[i]:0);q[15]^=cst&b;
  for(int r=0;r<14;r++){u8*rk=k+16*r+16,*t=tt;
   if(r==13){t=tl+16*b;for(int i=0;i<16;i++){s[444+16*b+i]=q[i];if(y){t[i]=ginv(q[i]);bad|=!q[i];}}
    for(int i=0;i<16;i++)if(y)y[16*b+i]=Lf(t[SR(i)])^c^rk[i];else t[SR(i)]=Li(rk[i]^c);break;}
   for(int i=0;i<16;i++)if(!b||r>1||(r?i<4:i==15)){s[n]=q[i];if(y){U[32+n]=ginv(q[i]);bad|=!q[i];}t[i]=U[32+n++];}else t[i]=U[84+16*r+i];
   for(int i=0;i<16;i++)o[i]=Lf(t[SR(i)])^c;
   for(int j=0;j<16;j+=4){u8 a=o[j]^o[j+1]^o[j+2]^o[j+3];for(int i=0;i<4;i++)q[j+i]=o[j+i]^a^xt(o[j+i]^o[j+((i+1)&3)])^rk[j+i];}}}
 return bad;}
static void kap(u8*ka,const u8*pid,const u8*y){for(int i=0;i<32;i++)ka[(i&16)+SR(i&15)]=Li(y[i]);}
#define KROW(i) (444+(i))
#define KOTH(i) KROW(i)
#endif
#define USED(r) ((r)<NC&&!(PAD&&(r)>440&&(r)<444))
/* test hooks; the defaults give the scheme */
#ifndef M1
#define M1 127 /* grinding mask of the first counter */
#endif
#ifndef M2
#define M2 511 /* grinding mask of the second counter */
#endif
#ifndef SKX
#define SKX(j,x) 0 /* 1: skip the addition of leaf x in lane j */
#endif
#ifndef SKH
#define SKH(j,lv) 0 /* 1: skip the left subtree call at level lv in lane j */
#endif
#ifndef IV0
#define IV0(p) (p) /* source of iv0 */
#endif
#ifndef HASHC
#define HASHC 1 /* 0: the corrections stay out of the transcript */
#endif
#ifndef C2BITS
#define C2BITS 16 /* width of the second counter */
#endif
#ifndef CHECKFS
#define CHECKFS 1 /* 0: the verifier takes the last challenge as given */
#endif
#ifndef TAP1
#define TAP1(o)  /* reads the first challenge */
#endif
#ifndef TAP2
#define TAP2(P)  /* reads the lane values */
#endif
#ifndef TAP3
#define TAP3()  /* reads the transcript before the last challenge */
#endif
