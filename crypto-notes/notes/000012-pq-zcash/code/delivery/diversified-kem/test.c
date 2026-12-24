// round trips, noise, laws, negative tests; -DMUT=n removes one rule and must flip a test
#define HOOK
#include "kem.c"
#include "most.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static u64 ct;static void R(void*o,int n){ct++;O(tT,o,n,&ct,8);}
static __attribute__((noinline)) int paint(int p){volatile u8 b[200000];int s=0;for(int i=0;i<199000;i++)if(p)b[i]=0;else s+=b[i]!=0;return s>64;} // bytes left on the stack after a call
static void cx(u8*w,const u8*d){O(tT,w,32,d,16);}
#ifdef __SSE2__
static unsigned in;static void look(u8*w,const u8*d){in=_mm_getcsr();}static int mode(const Key*k,const u8*c){u8 o[80];_mm_setcsr(0x1f80);dk_open(o,k,c,c,look);return in!=0x1fbf||_mm_getcsr()!=0x1f80;} // MXCSR inside and after a call
#else
#define mode(k,c) 0
#endif
// the steps after the forward transforms, on residues near the bounds of tables.py, against arithmetic with %
static int big(int b,int w,int p){int x=0,m=0;for(int t=0;t<64;t++){u32 q;R(&q,4);int y=q%(2*b+1)-b,z=(y*w-(i16)(y*(i16)(w*PV[p]))*PR[p])>>16;if(z>m)m=z,x=y;}return x;} // a value whose product with w is large
static int residues(void){static i16 A[16*M] AL,S[4*M] AL,Y[4*M] AL,Z[4*M] AL;static i64 z[4*M];static u32 o[M] AL;int bad=0;
 for(int i=0;i<4*M;i++){int p=i&3;if(i%16<4)S[i]=MOST[1][p]-i/16,A[4*i-3*p]=big(MOST[0][p],S[i],p);else S[i]=S[i-4];}for(int i=0;i<16*M;i++)A[i]=A[i/64*64+i%4];
 mulAs(Y,A,S);mulrA(Z,A,S);for(int i=0;i<4*M;i++)bad+=(Y[i]*65536ll-4ll*A[i/16*64+i%4]*S[i])%PR[i&3]||Y[i]!=Z[i]||abs(Y[i])>MOST[2][i&3];
 for(int i=0;i<4*M;i++){int f=i/16,p=i&3;z[i]=Y[i]=f&1?-Y[i-16]:big(MOST[2][p],2*GW[128+f/2][p],p);}
 inv4(o,Y);for(int h=16;h<4*M;h*=2)for(int i=0;i<4*M;i++)if(!(i&h)){int p=i&3,k=2*M/h+i/(2*h);i64 x=z[i],y=z[i+h];z[i]=(x+y)*(k>1?65536:GW[0][p])%PR[p];z[i+h]=(x-y)*GW[k][p]%PR[p];}
 for(int i=0;i<4*M;i++){i64 y=Y[i];for(int j=0;j<8;j++)y=y*65536%PR[i&3];bad+=(y-z[i])%PR[i&3]!=0;}
 return bad;}
int main(int n,char**av){dk_init();int T=n>1?atoi(av[1]):20000,ok=0,f[18]={0},nf=0,z0=0;double ss=0,mx=0;static Key k,k2;static Mat x;u8 dk[32],d[16],a[1584],a2[1584],b[1584],mu[32],ad[32],c[LC],c2[LC],y[LC],P[144],Q[144],P2[144];
 for(int t=0;t<T;t++){if(t%20==0){R(dk,32);dk_key(&k,dk);R(dk,32);dk_key(&k2,dk);}R(d,16);dk_addr(a,&k,d);R(mu,32);mu[30]&=127;mu[31]=0;R(ad,32);dk_enc(c,P,a,mu,ad);cx(y,d);dk_seal(c,P2,a,mu,ad,y);ok+=dk_open(Q,&k,c,ad,cx)&&!memcmp(Q,d,16)&&!memcmp(Q+16,mu,32)&&!memcmp(Q+48,P2,32);
  u8 w[N+64];encode(w,mu);for(int i=0;i<N;i++){double z=.25-(w[i]?-HL_[i]:HL_[i])/4194304.;ss+=z*z;if(z>mx)mx=z;}
  if(t%10)continue;nf++;u32 q;R(&q,4);
#define D(i,K,C,A) {f[i]+=dk_open(Q,K,C,A,cx);if(!f[i])for(int j=0;j<80;j++)z0|=Q[j];}
  memcpy(y,c,LC);y[11*(q%128)]^=1;D(0,&k,y,ad)memcpy(y,c,LC);y[LU+5*(q%32)]^=1;D(1,&k,y,ad)memcpy(y,c,LC);y[LU+LV+q%16]^=1<<(q>>8&7);D(2,&k,y,ad)
  ad[q%32]^=1;D(3,&k,c,ad)ad[q%32]^=1;D(4,&k2,c,ad)
  R(d,16);dk_addr(a2,&k,d);memcpy(y,c,LC);for(int i=0;i<16;i++)y[LU+LV+i]^=a[i]^a2[i];D(5,&k,y,ad) // index moved to another address of this key
  static i32 r0[M];dk_enc(y,P2,a,mu,ad);memcpy(r0,HR_,sizeof r0);memcpy(b,a2,48);memcpy(b+48,a+48,LB);dk_enc(y,P2,b,mu,ad);f[15]+=!memcmp(r0,HR_,sizeof r0);D(6,&k,y,ad) // another address's name, this key
  memcpy(b,a,1584);b[48+3*(q%512)]^=1;dk_enc(y,P2,b,mu,ad);D(7,&k,y,ad)f[14]+=!memcmp(y,c,LU); // key changed in a low bit
  memcpy(b,a,1584);R(b+16,32);dk_enc(y,P2,b,mu,ad);D(8,&k,y,ad) // guessed sg
  memcpy(y,c,LC);memset(y,0,LU);D(9,&k,y,ad)R(y,LC);paint(1);D(10,&k,y,ad)f[16]+=paint(0);paint(1);dk_key(&k2,dk);f[16]+=paint(0);paint(1);dk_addr(b,&k,d);f[16]+=paint(0);paint(1);dk_enc(y,P2,a,mu,ad);f[16]+=paint(0);f[17]+=mode(&k,c);
  mu[31]=1;f[11]+=dk_enc(y,P2,a,mu,ad);mu[31]=0;mu[30]|=128;f[11]+=dk_enc(y,P2,a,mu,ad);mu[30]&=127;
  dk_addr(b,&k2,a);f[12]+=!memcmp(b+16,a+16,32); // two wallets, one index: same name?
  {u32 p[M],r[M];unp(p,a+48,12,M);unp(r,a2+48,12,M);int s=0;for(int i=0;i<M;i++)s+=((p[i]-r[i]+8)&4095)<16;f[13]+=s>100;}} // two addresses of one key close?
 printf("MUT %d ok %d/%d noise sd/q %.5f max %.3f nonzero-on-reject %d; of %d: u %d v %d x %d ad %d foreign %d moved %d other-name %d key %d sg %d u=0 %d random %d seed %d samename %d close %d same-u %d same-r %d stack %d mode %d\n",MUT,ok,T,sqrt(ss/T/N),mx,z0,nf,f[0],f[1],f[2],f[3],f[4],f[5],f[6],f[7],f[8],f[9],f[10],f[11],f[12],f[13],f[14],f[15],f[16],f[17]);
 int fail=ok<T||z0;for(int i=0;i<18;i++)fail|=f[i]>0; // a mutant must fail
 if(MUT)return fail;static u32 w[5216] AL,e[1280] AL;static i32 s[M] AL;double m1=0,m2=0,m4=0,n2=0,n4=0;static long h[4096];
 for(int t=0;t<T;t++){ct++;O8(tE,w,sizeof w-128,&ct,8);wide(e,w,1024);nar(s,w);for(int i=0;i<M;i++){double z=(i32)e[i];m1+=z;m2+=z*z;m4+=z*z*z*z;n2+=s[i]*s[i];n4+=s[i]*s[i]*s[i]*s[i];h[e[i]&4095]++;}}
 double c0=T*1024.,x2=0;for(int i=0;i<4096;i++)x2+=pow(h[i]-c0/4096,2)/(c0/4096);printf("wide mean/sd %.5f var/Ve %.5f kurt %.4f chi2(4095) of e mod 4096 %.0f; narrow var %.4f kurt %.4f\n",m1/c0/185727,m2/c0/34494482432.,m4*c0/m2/m2,x2,n2/c0,n4*c0/n2/n2);
 // the three products against schoolbook: A = +-2^31 patterns with the longest narrow factors, then monomials whose transforms multiply to one value at all roots
 int bad=0;for(int t=0;t<600;t++){static u32 A[4*M] AL,o[3][M] AL,z[3][M];static i16 S[4*M] AL,Y[4*M] AL;R(A,sizeof A);R(s,sizeof s);u32 e=A[0]&255,g=A[1];
  for(int i=0;i<4*M;i++)A[i]=t>=200?(i/16==e)*g:t%4==0?1u<<31:t%4==1?(1u<<31)-(A[i]&1):t%4==2?(1u<<31)-1-(A[i]&0xffff):A[i];
  for(int i=0;i<M;i++){int b=i%64==t%64?68:31;s[i]=t>=200?(i/4==(-e&255))*68:t%8<4||s[i]<0?-b:b;}
  fwd16(x.A,A);fwdn(S,s);for(int i=0;i<4*M;i++)bad+=abs(S[i])>MOST[1][i&3];mulAs(Y,x.A,S);inv4(o[0],Y);mulrA(Y,x.A,S);inv4(o[1],Y);fwd4(Y,A);dot(o[2],Y,S);memset(z,0,sizeof z);
  for(int l=0;l<M;l++)if(s[l])for(int i=0;i<N;i++){int k=(i-l/4)&255,m=l%4;u32 y=l/4>i?-s[l]:s[l];for(int j=0;j<4;j++)z[0][4*i+j]+=A[16*k+4*j+m]*y,z[1][4*i+j]+=A[16*k+4*m+j]*y;z[2][i]+=A[4*k+m]*y;}
  for(int i=0;i<M;i++)bad+=(z[0][i]!=o[0][i])+(z[1][i]!=o[1][i])+(i<N&&z[2][i]!=o[2][i]);}
 printf("extreme products: wrong %d of %d",bad,600*(2*M+N));int far=residues();printf("; extreme residues: wrong %d\n",far);return fail||bad||far;}
