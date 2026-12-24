// Signing on a Cortex-M4 (-DD, -DS, -DL as in lib.rs). -DPR=0|1 (set C | P), -DKL= level of the kept nodes, -DTWO two passes. Built by run.py; test keys only.
typedef unsigned u32;typedef unsigned long long u64;typedef unsigned short u16;typedef unsigned char u8;
#include "build/consts.h"
#ifndef C0
#define C0 0
#endif
static u32 IN[27]; // private copy of mode, seed, message, fresh randomness
#define MARK(x) (*(volatile u32*)0x40000000=x)
#define CNT(x) (*(volatile u32*)0x40000004=x)
#define NI static __attribute__((noinline))
#define IL static inline __attribute__((always_inline))
#define FO(i,n) for(u32 i=0;i<(n);i++)
enum{P=0x7f000001,N1=(147+S)/S,N=N1<<PR,D1=N+L,DQ=4*S-PR,MU=(DQ+N-1)/N,NU=(DQ+MU-1)/MU,DL=MU*NU-DQ,EK=D==5?3:2,ET=EK*D,NR=S+D*(MU+2),NV=NR+ET,NG=PR?NR:MU+3,H=10,ID=D<<19|PR<<18|S<<13|L<<7|EK<<4|H,TG=(1<<28)+16*ID,XW=15/D*D,
 S1=8*NV+56,S2=D*(DQ+17+(PR?5*S+2:3*S+1)),S3=ET*NG,SC=S1>S2&S1>S3?S1:S2>S3?S2:S3};
void p2_24(u32*,u32*);
IL u32 ad(u32 a,u32 b){u32 c=a+b-P;return c+(P&(int)c>>31);} IL u32 sb(u32 a,u32 b){u32 c=a-b;return c+(P&(int)c>>31);}
IL u32 r1(u64 t){return sb(t>>32,(u64)((u32)t*PI)*P>>32);} IL u32 mm(u32 a,u32 b){return r1((u64)a*b);}
IL u32 r4(u64 t){return sb(ad(t>>32,0),(u64)((u32)t*PI)*P>>32);} // up to four products
NI void cp(u32*o,const u32*a,u32 n){while(n--)*o++=*a++;} NI void zr(u32*o,u32 n){while(n--){*o++=0;__asm__ volatile("");}}
NI void va(u32*o,const u32*a,u32 n){FO(i,n)o[i]=ad(o[i],a[i]);} NI void vs(u32*o,const u32*a,u32 n){FO(i,n)o[i]=sb(o[i],a[i]);}
NI void vm(u32*o,const u32*a,u32 k,u32 n){FO(i,n)o[i]=ad(o[i],mm(a[i],k));} NI void sc(u32*o,u32 k,u32 n){FO(i,n)o[i]=mm(o[i],k);}
#define X(i,j) (u64)a[i]*b[j]
#if D==8
NI void km(u32*o,const u32*a,const u32*b){u32 e[15],t[8];FO(i,7)e[i]=ad(ad(b[i+1],b[i+1]),b[i+1]);cp(e+7,b,8);for(b=e;b<e+8;b++)t[b-e]=ad(r4(X(0,7)+X(1,6)+X(2,5)+X(3,4)),r4(X(4,3)+X(5,2)+X(6,1)+X(7,0)));cp(o,t,8);} // X^8 = 3
#else
NI void km(u32*o,const u32*a,const u32*b){u32 c0=r1(X(0,0)),c1=r4(X(0,1)+X(1,0)),c2=r4(X(0,2)+X(1,1)+X(2,0)),c3=r4(X(0,3)+X(1,2)+X(2,1)+X(3,0)),c4=ad(r4(X(0,4)+X(1,3)+X(2,2)+X(3,1)),r1(X(4,0))),
 c5=r4(X(1,4)+X(2,3)+X(3,2)+X(4,1)),c6=r4(X(2,4)+X(3,3)+X(4,2)),c7=r4(X(3,4)+X(4,3)),c8=r1(X(4,4));c5=sb(c5,c8);o[0]=ad(c0,c5);o[1]=ad(c1,c6);o[2]=ad(sb(c2,c5),c7);o[3]=ad(sb(c3,c6),c8);o[4]=sb(c4,c7);}
#endif
NI void ka(u32*o,const u32*a,const u32*b){u32 t[D];km(t,a,b);va(o,t,D);}
static u32 CF[D1][NV],KN[1<<H-KL][9],W[SC],st[24],pos,s0[9],hh[9],key[10],ivy[16],cv[8],lb[6],ll,lf,pb[16],pn,pt,sk[KL][9],*op,bad;static u16 ix[L+1];
// BLAKE3
static const u32 IV[4]={0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a};
#define RR(x,n) (x=x>>n|x<<32-n)
#define G(a,b,c,d,i) a+=b+m[q[i]];d^=a;RR(d,16);c+=d;b^=c;RR(b,12);a+=b+m[q[i+1]];d^=a;RR(d,8);c+=d;b^=c;RR(b,7);
NI void b3(u32*o,const u32*h,const u32*m,u32 t,u32 n,u32 f){u32 a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],g=h[5],i=h[6],j=h[7],k=IV[0],l=IV[1],r=IV[2],s=IV[3],u=0;
 _Pragma("nounroll")for(const u8*q=SG;q<SG+112;q+=16){G(a,e,k,t,0)G(b,g,l,u,2)G(c,i,r,n,4)G(d,j,s,f,6)G(a,g,r,f,8)G(b,i,s,t,10)G(c,j,k,u,12)G(d,e,l,n,14)}
 o[8]=k^h[0];o[9]=l^h[1];o[10]=r^h[2];o[11]=s^h[3];o[12]=t^h[4];o[13]=u^h[5];o[14]=n^h[6];o[15]=f^h[7];o[0]=a^k;o[1]=b^l;o[2]=c^r;o[3]=d^s;o[4]=e^t;o[5]=g^u;o[6]=i^n;o[7]=j^f;}
NI void blk(u32 t){cp(pb,lb,6);zr(pb+6,10);b3(pb,cv,pb,t,ll,lf);} NI void tape(u32*o,u32 t){blk(t);FO(i,9)o[i]=pb[i]&0x3fffffff;}
NI void el(u32*o,u32 n){while(n){if(pn==16)blk(pt++),pn=0;u32 x=pb[pn++]&0x7fffffff;if(x<P)*o++=x,n--;}}
// output: at once, or (TWO) 256 B at a time once its running digest equals that of pass 1
#ifdef TWO
static u32 ob[64],on,oc,oh[8],tg[D==5?56:72][2],ps;
NI void fl(void){u32 t[16];zr(ob+on,64-on);FO(i,4)b3(t,oh,ob+16*i,oc,64,0),cp(oh,t,8);if(!ps)cp(tg[oc],oh,2);else if(!(bad|=tg[oc][0]^oh[0]|tg[oc][1]^oh[1]))cp(op,ob,on),op+=on;oc++;on=0;}
NI void em(const u32*a,u32 n){while(n--){ob[on++]=*a++;if(on==64)fl();}}
#else
NI void em(const u32*a,u32 n){cp(op,a,n);op+=n;}
#endif
// sponge
NI void ab(const u32*a,u32 n){while(n--){st[pos++]=*a++;if(pos==15)p2_24(st,st),pos=0;}} NI void fin(void){if(pos)zr(st+pos,15-pos),p2_24(st,st),pos=0;}
NI void si(u32 t,const u32*a,u32 n){zr(st+15,9);st[15]=t;pos=0;ab(a,n);} NI void hs(u32 t){si(TG+t,hh,9);fin();} NI void he(void){fin();cp(hh,st,9);}
NI void nd(u32*o,const u32*l,const u32*r){cp(st,l,9);cp(st+9,r,9);zr(st+18,6);p2_24(st,st);cp(o,st,9);}
// width 16: k interleaved states; dir 1 the layer, 3 its transpose
NI void lin(u32*x,u32 k,u32 full,u32 dir){FO(c,k){u32*y=x+c,u[16],s=0;if(full){FO(i,16){if(i%4==0)s=ad(ad(y[k*i],y[k*i+k]),ad(y[k*i+2*k],y[k*i+3*k]));u32 z=y[k*(i&12|i+dir&3)];u[i]=ad(ad(s,y[k*i]),ad(z,z));}
   FO(i,4){s=ad(ad(u[i],u[i+4]),ad(u[i+8],u[i+12]));FO(j,4)y[k*(i+4*j)]=ad(u[i+4*j],s);}}else{FO(i,16)s=ad(s,y[k*i]);FO(i,16)y[k*i]=ad(s,mm(y[k*i],DG[i]));}}}
IL u32*cl(u32 c){return CF[PR?c:c<N?L+c:c-N];}
NI void keyg(void){u32 x[16],j=148;cp(cv,IN+1,8);zr(lb,6);lb[0]=0x67697300;lb[1]=ID;ll=8;lf=27;pt=0;pn=16;el(x,16);cp(ivy,x,8);zr(CF[0],D1*NV);lin(x,1,1,1);
 FO(r,28){u32 n=r<4|r>23?16:1;j-=n;FO(i,n){u32 u=ad(x[i],RC[j+i]),*c=cl((j+i)/S<<PR)+(j+i)%S;*c=u;x[i]=mm(mm(u,u),mm(u,R3));if(PR)c[NV]=x[i];}lin(x,1,n>1,1);}
 cp(ivy+8,x,8);si(TG,ivy,16);fin();FO(i,9)key[i]=st[i]&(i<8?0x1fffffff:0xffffff);}
NI void dif(u32*y,u32 n,u32 z,u32 k){for(u32 j=1;j<n;j++)for(u32 i=n;--i>=j;)vs(y+z*i,y+z*i-z,k);}
NI void itp(u32*y,u32 n,u32 z,u32 k){dif(y,n,z,k);FO(i,n)sc(y+z*i,IF[i],k);for(u32 i=n-1;--i;)for(u32 t=i,m=mm(P-i,R2);t<n-1;t++)vm(y+z*t,y+z*t+z,m,k);}
// rows lo..lo+n of column c
NI u32*col(u32*o,u32 c,u32 lo,u32 n){if(!PR)return cl(c)+lo;u32 x=mm(c,R2);FO(i,n){u32 a=0;for(u32 t=D1;t--;)a=ad(mm(a,x),CF[t][lo+i]);o[i]=a;}return o;}
NI void mq(u32*q,u32 put){u32 t[D];pt=(1<<H)+1;pn=16;FO(c,N)el(put?cl(c)+S:t,D);FO(i,DQ)el(t,D),va(q+D*i+D,t,D),vm(q,t,SM[i],D);}
// build = BLAKE3 of the flash image, read at each pass (chunk values stacked in W + 48)
static const u32 I8[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};extern const u32 etx[];
NI void img(u32*o){const u32*p=(u32*)0x08000000;u32*k=W+48;for(u32 c=0;p<etx;c++){cp(k,I8,8);for(u32 b=0;b<16&&p<etx;b++,p+=16)b3(pb,k,p,c,64,!b|(b==15|p+16==etx)<<1),cp(k,pb,8);
  for(u32 t=c+1;p<etx?~t&1:k>W+48;t/=2)k-=8,b3(pb,I8,k,0,64,p==etx&k==W+48?12:4),cp(k,pb,8);k+=8;}cp(o,pb,8);}
NI void coins(void){u32*m=W;m[0]=0x67697301;m[1]=ID;img(m+2);IN[18]=0;cp(m+10,key,10);cp(m+20,IN+9,18);b3(pb,IN+1,m,0,64,17);b3(m,pb,m+16,0,64,16);cp(cv,m,8);cp(lb,m+32,6);ll=24;lf=26;
 zr(W,D*DQ+D);mq(W,1);FO(c,NU){u32 o=c+1==NU?D*DL:0,*u=cl(c)+S+D;cp(u+o,W+D*c*MU,D*MU+(c+1==NU?D-o:0));if(c+1<NU)el(u+D*MU,D);if(c)vs(u+o,u-NV+D*MU,D);}
 FO(c,L)el(cl(N+c),NR);FO(t,D1)el(CF[t]+NR,ET);if(PR)itp(CF[0],D1,NV,NR);}
#define BF(a,b) t=a,a=ad(t,b),b=sb(t,b)
NI void coset(u32 b){u32*pw=W+8*NV,x=SH;FO(i,H-3)if(b>>i&1)x=mm(x,FA[i+3]);pw[0]=R1;FO(t,55)pw[t+1]=t+1<D1?mm(pw[t],x):0;
 FO(r,8){u32*c=CF[r],*q=pw+r,*o=W+NV*r,q0=q[0],q1=q[8],q2=q[16],q3=q[24],q4=q[32],q5=q[40],q6=q[48];_Pragma("nounroll")FO(v,NV)o[v]=ad(r4((u64)c[v]*q0+(u64)c[v+8*NV]*q1+(u64)c[v+16*NV]*q2+(u64)c[v+24*NV]*q3),r4((u64)c[v+32*NV]*q4+(u64)c[v+40*NV]*q5+(u64)c[v+48*NV]*q6));}
 _Pragma("nounroll")FO(v,NV){u32*o=W+v,t,a=o[0],b=o[NV],c=o[2*NV],d=o[3*NV],e=o[4*NV],f=o[5*NV],g=o[6*NV],h=o[7*NV];BF(a,e);BF(b,f);BF(c,g);BF(d,h);f=mm(f,W8);g=mm(g,W4);h=mm(h,W83);
  BF(a,c);BF(b,d);BF(e,g);BF(f,h);d=mm(d,W4);h=mm(h,W4);BF(a,b);BF(c,d);BF(e,f);BF(g,h);o[0]=a;o[NV]=b;o[2*NV]=c;o[3*NV]=d;o[4*NV]=e;o[5*NV]=f;o[6*NV]=g;o[7*NV]=h;}}
NI u32 has(u32 z,u32 p){FO(i,L)if(ix[i]>>z==p)return 1;return 0;}
NI void sub(u32 b,u32 o){u32 c[9];for(u32 j=b<<KL;j>>KL==b;j++){u32*v=W+j%8*NV;if(j%8==0)coset(j/8);tape(st,j+1);
  if(o&&has(0,j))em(st,9),em(v,S),em(v+S+2*D,NV-S-2*D);else{st[9]=j;cp(st+15,s0,9);cp(st+10,v,5);for(u32 t=5;p2_24(st,st),t<NV;t+=15){u32 n=NV-t<15?NV-t:15;cp(st,v+t,n);zr(st+n,15-n);}cp(c,st,9);}
  for(u32 z=0,p=j;;z++,p/=2){if(z==KL){if(!o)cp(KN[b],c,9);break;}if(o&&!has(z,p)&&has(z,p^1))em(c,9);if(~p&1){cp(sk[z],c,9);break;}if(!o||!has(z+1,p/2))nd(c,sk[z],c);}}}
NI void row(u32 i,u32*A,u32*q){u32*B=A+D*S,*x=B+D*S,*y=x+D*S+D,*g=PR?y+D*S+D:B,t[D],u[S+D];FO(k,1+PR){u32*c=col(u,(i<<PR)+k,0,S+D),*z=k?y:x;zr(z,D*S);FO(j,S)z[D*j]=c[j];cp(z+D*S,c+S,D);dif(z,S+1,D,D);}
 sc(x,R2,D*S+D);sc(A,1,D*S);if(PR)vs(B,g,D*S),dif(B,S,D,D);sc(g,1,D*S);dif(A,S,D,D);dif(g,S,D,D); // x, B - G in Montgomery form
 FO(e,DQ+1){km(t,x,x);km(t,t,g);vs(t,A,D);km(t,t,x);if(PR)ka(t,B,y),va(B,B+D,D*S-D),va(y,y+D,D*S);vs(q+D*e,t,D);va(A,A+D,D*S-D);va(g,g+D,D*S-D);va(x,x+D,D*S);}}
NI void piop(void){u32*q=W,*la=q+D*DQ+D,*A=la+16*D,g[D],w[D],pg[D],T[D],iw[8*D],j=0;hs(7);cp(g,st,D);sc(g,R2,D);cp(w,g,D);zr(W,D*DQ+17*D);zr(T,D);if(PR){cp(pg,g,D);FO(i,148)km(pg,pg,g);}
 FO(i,8)cp(la+D*i,w,D),vm(T,w,ivy[8+i],D),km(w,w,g);
 FO(r,29){u32 n=r>27?N1*S-148:r<4|r>23?16:1;if(r<28)lin(la,D,n>1,3);else zr(la,16*D);if(r==27)FO(i,8)cp(iw+D*i,w,D),vm(T,w,sb(0,ivy[i]),D),km(w,w,g);
  FO(i,n){u32*l=la+D*i,*a=A+j%S*D;cp(a+D*S,l,D);if(r<27)cp(l,w,D),km(w,w,g);if(r==27){zr(l,D);FO(k,8)vm(l,iw+D*k,MI[8*i+k],D);}cp(a,l,D);if(r<28)vm(T,l,P-RC[j],D);if(PR)cp(a+D*(4*S+2),pg,D),km(pg,pg,g);if(++j%S==0)row(j/S-1,A,q);}}
 itp(q,DQ+1,D,D);vm(q,T,IS,D);mq(q,0);hs(4);ab(q,D*DQ+D);he();em(q+D,D*DQ);em(hh,9);}
NI void sign(void){u32 t[10],*l1=W,*pe=W+D*S+D,*u=pe+3*D,z[D];keyg();MARK(1);coins();tape(t,0);em(ivy,16);em(t,9);si(TG+1,t,9);fin();cp(s0,st+15,9);MARK(2);
 FO(b,1<<H-KL)sub(b,0);FO(b,1<<H-KL){u32 z=0;cp(hh,KN[b],9);for(;b>>z&1;z++)nd(hh,W+9*z,hh);cp(W+9*z,hh,9);}MARK(3);
 si(TG+2,key,10);ab(IN+9,10);ab(t,9);fin();ab(hh,9);he();hs(6);FO(i,S3/XW){if(i)p2_24(st,st);cp(W+XW*i,st,XW);}sc(W,R2,S3);zr(z,D);
 hs(3);FO(c,D1)FO(g,EK){cp(t,CF[c]+NR+D*g,D);if(!PR)cp(z,CF[c],S);FO(i,NG)if(PR)vm(t,W+D*(g*NG+i),CF[c][i],D);else ka(t,W+D*(g*NG+i),i?CF[c]+S+D*i-D:z);ab(t,D);if(c>=L)em(t,D);}he();MARK(4);
 piop();MARK(5);hs(8);*t=0;FO(i,D-1)*t|=st[i+1];bad|=!*t;if(bad)return;cp(pe+D,st,D);sc(pe+D,R2,D);km(pe+2*D,pe+D,pe+D);
 FO(k,S+1){u32*l=l1+D*k;zr(l,D);l[0]=mm(IF[k],IF[S-k]);if(S-k&1)l[0]=P-l[0];FO(i,S+1)if(i!=k)cp(t,pe+D,D),t[0]=sb(t[0],mm(i,R2)),km(l,l,t);}
 hs(5);FO(k,4)FO(c,k>1?L:k?NU:N){u32*x=col(u,c+k/2*N,k&1?S+D:0,k&1?D*MU+D:S+D);if(k&1){cp(t,x,D);FO(i,MU)ka(t,pe+D*i+D,x+D*i+D);}else{km(t,l1+D*S,x+S);FO(i,S)vm(t,l1+D*i,x[i],D);}ab(t,D);em(t,D);}he();MARK(6);
 for(*t=C0;;++*t){u32 o=0;si(TG+9,hh,9);ab(t,1);fin();FO(i,9)o|=st[i]>>30;if(o)continue;FO(i,L){ix[i]=st[i/3]>>i%3*H&1023;FO(j,i)o|=ix[i]==ix[j];}if(!o)break;}CNT(*t);em(t,1);em((u32*)ix,13);MARK(7);
 FO(b,1<<H-KL)if(has(KL,b))sub(b,1);for(u32 z=KL;z<H;z++)FO(p,1<<H-z){if(!has(z,p)&&has(z,p^1))em(KN[p],9);if(p&1&&!has(z+1,p/2))nd(KN[p/2],KN[p-1],KN[p]);}MARK(8);}
void _start(void){op=(u32*)0x50000000;MARK(0);cp(IN,(u32*)0x50030000,27);if(!*IN)keyg(),cp(op,key,9),op+=9;else{sign();
#ifdef TWO
 fl();ps=1;oc=0;zr(oh,8);if(*IN==2)IN[26]^=1;sign();fl();
#endif
 }CNT(bad);CNT(4*(op-(u32*)0x50000000));MARK(99);}
