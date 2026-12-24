// prover
#include "trace.h"
#include "fold.h"
#ifndef HK
#define HK(r,p,n)
#endif
alignas(64) static K ms[320],om[320],sv[128],aK,*const of=(K*)FD_,wc[3072],*pad;static int nm,NM,TRD[8],MRD[8],nTR,nMR,rn_;static u64 lap[20];alignas(64) static u8 st[64];
#define LP_(i) {u64 t=__rdtsc();lap[i]=t-t1;t1=t;}
static int pv_init(){kinit();init2();auto rd=[](const char*s,int*d){int n=0;while(*s){d[n++]=strtol(s,(char**)&s,10);if(*s)s++;}return n;};nTR=rd("8,16,24",TRD);nMR=rd("3,16",MRD);NM=39;for(int i=0;i<nTR;i++)NM+=2*TRD[i]-2;for(int i=0;i<nMR;i++)NM+=2*MRD[i]-2;for(int i=0;i<27;i++)DM[i]=dom(i);return cPAD+NM+1;}
IN void snd(int n,K*c,int k){for(int i=nm;i<nm+n;i++)ms[i]^=pad[i];HK(rn_,ms+nm,n);fs_long(st,ms+nm,n,16+rn_++,c,k);nm+=n;}
static void lr2(int R,K*p){K r;snd(2*R-2,&r,1);pw(r,p,2*R-1);memcpy(om+nm-2*R+2,p,16*(R-1));memcpy(om+nm-R+1,p+R,16*(R-1));}
static void lr(K8*a,K8*b,int R,int n,K*p){static A3 ac[128];K o[128];int w=n*R>CW_?CW_/R:n,L=0;for(int c=0;c<n;c+=w){A3*e=ac;ka2(a+c,n,b+(R-1)*n+c,-n,R,w,e,KT,1,!c);L=e-ac;}for(int i=0;i<L;i+=4)fin4(ac+i,o+i);{const K*e=o;K h[40];kr2(e,R,h,1);memcpy(ms+nm,h,16*(R-1));memcpy(ms+nm+R-1,h+R,16*(R-1));}lr2(R,p);B3 q[18];for(int i=1;i<R;i++)q[i]=b3_(p[i]);lf(a,a,n,R,n,q);lf(b,b+(R-1)*n,-n,R,n,q);}
static void scl(int a,int b,K s,K*u){K8 t=bc(s);for(int i=a;i<b;i+=8)st8(u+i,mul8(ld8(om+i),t));}
static int prove(const Wit&w,const Pub&x,const u64*os){u64 t1=__rdtsc();pad=cell+cPAD;trace(w.in,cell);K bad=gl_load(w,x);LP_(0)
 alignas(64) static K c[160],sd[4];alignas(64) static u8 pre[1024];gl_coins(w,x,os,AKEY,sd);lc_rand(sd,cMU);LP_(1)
 lc_commit(st,pre,gl_pre(x,pre),c,21);LP_(2)K kp[18],ta[4],kk[40]={},a1[3],a2[3],a3[3];memcpy(kp,c,288);memcpy(ta+1,c+18,48);nm=0;rn_=3;head(kp);LP_(3)
 al3(ta[1],a1);al3(ta[2],a2);al3(ta[3],a3);K y6[8]={a1[0],a1[0],a1[1],a1[1],a1[2],a1[2]};K8 v6=ld8(y6);{B3 e[9];for(int o=0;o<9;o++)e[o]=b3_(mul(a2[o%3],a3[o/3]));K t[5][8];
  for(int i=0;i<5;i++){K8*T=TT[i>1][i<2?3+i:i],*S=TT[i>1][5];__mmask8 m=i==2?0:255;W8 p=wb(T[12]^mz(m,S[12]),e[8]);for(int o=0;o<8;o+=2){int k=o/3*5+o%3,l=(o+1)/3*5+(o+1)%3;wb2(p,T[k]^mz(m,S[k]),e[o],T[l]^mz(m,S[l]),e[o+1]);}st8(t[i],mul8(red(p),v6));}
  static const u8 I[9]={0,8,1,9,24,32,17,25,33};for(int i=0;i<9;i++)ms[i]=t[0][I[i]]^t[0][I[i]+2]^t[0][I[i]+4];}
 snd(9,c,3);K rg=c[0],ch=c[1],ts=c[2],ph[12],ps[3],p2[5],p3[5];phi(rg,ph);ph[5]=ph[3]^ph[4];for(int i=0;i<6;i++)ph[6+i]=mul(ph[i],ch);K8 tv[50];
 {B3 e[12];K8 f[6];static const u8 I[9]={3,4,3,4,9,10,8,9,10};for(int i=0;i<9;i++)om[i]=mul(ph[I[i]],0x1cc>>i&1?ts:ts^one);for(int i=0;i<12;i++)e[i]=b3_(ph[i]);for(int i=0;i<6;i++)f[i]=mz(15,bc(ph[2*i]))^mz(240,bc(ph[2*i+1]));K h[25];v6=mul8(v6,bc(ts)^mz(0x55,bc(one)));
  for(int k=0;k<25;k++){W8 p={};for(int i=0;i<6;i++)wb2(p,TT[0][i][k],e[i],TT[1][i][k],e[6+i]);h[k]=hs(mul8(tv[k]=red(p),v6));}for(int i=0;i<5;i++)cf5(h+5*i,1);for(int i=0;i<5;i++)cf5(h+i,5);memcpy(ms+9,h+1,384);
  snd(24,c,2);phi(c[0],p2);phi(c[1],p3);K a[16],b[16],l2[5]={one,ta[2],ta[2],ta[2],sqr(ta[2])},l3[5]={one,ta[3],ta[3],ta[3],sqr(ta[3])};pw(c[0],a,8);pw(c[1],b,8);B3 g[25];for(int k=0;k<25;k++){g[k]=b3_(mul(p2[k%5],p3[k/5]));if(k)om[8+k]=mul2(a[k%5],b[k/5],l2[k%5],l3[k/5]);}
  W8 q={};for(int i=0;i<7;i++){K8*T=i<6?TT[i/3][6+i%3]:tv;W8 p=wb(T[24],g[24]);for(int k=0;k<24;k+=2)wb2(p,T[k],g[k],T[k+1],g[k+1]);if(i<6)q=q^wm(red(p),f[i]);else tv[0]=red(p);}tv[1]=red(q);}
 K rr[4]={zero,zero,c[0],c[1]},tt[16];st8(tt,tv[0]);st8(tt+8,tv[1]);for(int s=0;s<2;s++)tt[12+s]^=tt[8+s]^tt[6+s],tt[8+s]=tt[10+s]^tt[14+s]^tt[6+s],tt[6+s]=tt[12+s];{K a[5];for(int i=0;i<5;i++)a[i]=tt[2*i]^mul(ts,tt[2*i+1]^=tt[2*i]);cf5(a,1);memcpy(ms+33,a+1,64);}
 snd(4,c,1);K r1=rr[1]=c[0],q1=sqr(r1),p1[5];om[33]=r1^ta[1];om[34]=q1^ta[1];om[35]=mul(q1,r1)^ta[1];om[36]=sqr(q1^ta[1]);K ee=mul(mul(q1^r1^one,p2[3]^one),mul(p3[3]^one,ph[3]^one));phi(r1,p1);
 alignas(64) K ec[32],es[6],ed[96];e3(rr,ec);al3(rg,a3);for(int i=0;i<12;i++)st8(ed+i/4*27+i%4*8,mul8(ld8(ec+i%4*8),bc(a3[i/4])));LP_(4)foldd(ed);
 for(int i=0;i<18;i++){if(i>6)kp[i]=mul(kp[i],ch);kk[2*i]=kp[i];if(i<17)kk[2*i+1]=mul(kp[i],XP[64]);}
 for(int i=0;i<25;i++){K*k=kk+i/5*7;K8 t=mul8(XP8[0],bc(i%5==1?k[1]^k[2]:k[i%5]));for(int z=0;z<8;z++,t=x8(t))KT[8*i+z]=t;}lt<0>(KT,U);
 {A3 f=A0;alignas(64) K h[40]={};for(int y=0;y<5;y++){for(int z=0;z<8;z++){K8*u=U+40*y+z,*b=FD_+40*y+z;mac(f,b[8],red(wm(u[0],b[16])^wm(u[32],b[0])));mac(f,b[24],red(wm(u[8],b[16])^wm(u[16],b[32])));mac(f,b[0],mul8(u[24],b[32]));}
   for(int j=0;j<2;j++){A3 e[4]={};for(int z=0;z<8;z++){K8*b=FD_+200+56*y+z;Z s=_mm512_add_epi64(Q8(0,1,2,3,4,5,6,7),BQ(8*z));
     if(j){K8 u=sh(b[8],s),v=TA[z];mac(e[0],u,b[16]^b[24]);mac(e[0],v,x3(b[8],b[24],b[48]));mac(e[1],u,b[16]^b[48]);mac(e[1],v,b[0]);mac(e[2],u,b[24]);mac(e[2],v,b[16]);}
     else{K8 u=sh(b[0],s),v=sh(b[24],s),w=TA[z]=sh(b[32],s),p=b[8]^b[48];mac(e[0],w,b[0]^b[40]);mac(e[0],v,p);mac(e[1],u,p^b[32]);mac(e[1],v,b[8]^b[32]);mac(e[2],u,x3(b[8],b[24],b[40]));mac(e[3],u^v,b[16]);}}
    for(int i=0;i<4-j;i++)h[7*y+(j?3*i:i+1+i/2)]=fin(e[i]);}}for(int i=0;i<40;i+=8)mac(f,ld8(h+i),ld8(kk+i));
  K t=ms[38]=fin(f);for(int i=0;i<5;i++)t^=mul(p1[i],tt[2*i+1]);ms[37]=t^pad[37];ms[38]^=pad[38];HK(rn_,ms+37,2);rn_++;fs_kept(st,ms+37,32,c,1+GC);nm=39;om[37]=c[0]^ts;om[38]=sqr(c[0])^ts;}
 al3(c[0],ps);for(int i=0;i<6;i++)es[i]=mul(a3[i/2],ps[i%2]);LP_(14)
 {K8 q[27],v=bc(c[0])^mz(0x55,bc(one));for(int o=0;o<27;o++){K8 t=ld8(ed+3*o);q[o]=mul8(v,K8{PQ(63,Q8(0,0,1,1,2,2,0,0),t.l),PQ(63,Q8(0,0,1,1,2,2,0,0),t.h)});}fold(q);}LP_(5)
 for(int y=0;y<5;y++){B3 k[7];U7 k[x]=b3_(kk[7*y+x]);for(int z=0;z<8;z++){K8*u=U+40*y+z,*b=FD_+40*y+z,*A=TA+48*z+3*y,*B=TV+48*z+3*y;A[0]=b[8];A[1]=b[24];A[2]=b[0];B[0]=red(wm(u[0],b[16])^wm(u[32],b[0]));B[1]=red(wm(u[8],b[16])^wm(u[16],b[32]));B[2]=mul8(u[24],b[32]);
   b=FD_+200+56*y+z;A+=15+y;B+=15+y;Z s=_mm512_add_epi64(Q8(0,1,2,3,4,5,6,7),BQ(8*z));K8 u0=b[0],u1=b[8],u2=b[16],u3=b[24],u4=b[32],h=b[40],g=b[48],p=u1^g;A[0]=sh(u0,s);A[1]=sh(u1,s);A[2]=sh(u3,s);A[3]=sh(u4,s);
   W8 e=wb(u2,k[5]),t=e^wb(u4,k[3]);wb2(t,p^u4,k[2],x3(u1,u3,h),k[4]);B[0]=red(t);wb2(e,p,k[1],u1^u4,k[2]);B[2]=red(e);t=wb(u3,k[6]);wb2(t,u2^u3,k[0],u2^g,k[3]);B[1]=red(t);t=wb(u2,k[6]);wb2(t,p^u3,k[0],u0^h,k[1]);B[3]=red(t);}}
 for(int z=0;z<8;z++)TA[48*z+47]=TV[48*z+47]=K8{};put(TA[47],0,pad[NM]);LP_(6)bad|=gl_fwd(w,x,c+1,ee,TA,TV);LP_(7)
 alignas(64) static K tp[8][72],s1[56],s2[56];int n=384,o0[17];K S=ee;for(int k=0;k<nTR-1;k++){o0[k]=nm;lr(TA,TV,TRD[k],n/=TRD[k],tp[k]);S=mul(S,tp[k][TRD[k]-1]);}
 K*p=tp[nTR-1];{int R=8*n;alignas(64) static u64 l[128],h[128];W8 a[9]={};for(int i=0;i<n;i++){Z ix=Q8(7,6,5,4,3,2,1,0);((Z*)l)[1+n-1-i]=PQ(255,ix,TV[i].l);((Z*)h)[1+n-1-i]=PQ(255,ix,TV[i].h);}
  for(int i=0;i<R;i++){B3 b=b3_(get(TA[i/8],i%8));for(int q=0;q<=n;q++)a[i/8+q]=a[i/8+q]^wb(K8{_mm512_loadu_si512(l+8+8*q-i%8),_mm512_loadu_si512(h+8+8*q-i%8)},b);}for(int q=0;q<2*n;q++)st8(p+8*q,red(a[q]));memcpy(ms+nm,p,16*(R-1));memcpy(ms+nm+R-1,p+R,16*(R-1));
  o0[nTR-1]=nm;lr2(R,p);A3 t=A0;for(int i=0;i<n;i++)mac(t,TA[i],ld8(p+8*i));aK=fin(t);S=mul(S,p[R-1]);}
 HK(rn_,&aK,1);rn_++;fs_kept(st,&aK,16,c,1);K iv=inv(S),ia=mul(iv,aK);LP_(8)
 for(int i=0;i<n;i++)s1[i]=mul(c[0],p[8*i]),s2[i]=mul(ia,p[8*(n-1-i)]);for(int k=nTR-2;k>0;n*=TRD[k--])for(int d=TRD[k]-1;d>=0;d--)for(int i=0;i<n;i++)s1[d*n+i]=mul(s1[i],tp[k][d]),s2[d*n+i]=mul(s2[i],tp[k][TRD[k]-1-d]);
 K8 E1[8],E2[8],EX[8];{K8 a=ld8(p),b={PQ(255,Q8(7,6,5,4,3,2,1,0),a.l),PQ(255,Q8(7,6,5,4,3,2,1,0),a.h)};for(int z=0;z<8;z++)E1[z]=mul8(a,bc(tp[0][z])),E2[z]=mul8(b,bc(tp[0][7-z])),EX[z]=mul8(E1[z],XP8[z]);}
 for(int y=0;y<5;y++){B3 a[7],b[7];for(int t=0;t<3;t++)a[t]=b3_(s1[3*y+t]),b[t]=b3_(s2[3*y+t]);
  for(int z=0;z<8;z++){K8*u=U+40*y+z,*v=KT+40*y+z,A=red(wb(E2[z],b[0])),B=red(wb(E2[z],b[1])),C=red(wb(E2[z],b[2]));v[8]=x3(red(wb(E1[z],a[0])),u[8],u[32]);v[24]=x3(red(wb(E1[z],a[1])),u[24],u[8]);v[0]=x3(red(wb(E1[z],a[2])^wm(A,u[32])),u[0],u[24]);v[16]=x3(red(wm(A,u[0])^wm(B,u[8])),u[16],u[0]);v[32]=x3(red(wm(B,u[16])^wm(C,u[24])),u[32],u[16]);}
  K*k=kk+7*y,*t=s2+15+4*y,*s=s1+15+4*y,t30=mul(t[3],k[0]),t31=mul(t[3],k[1]),t04=mul(t[0],k[4]),t02=mul(t[0],k[2]),t21=mul(t[2],k[1]),t22=mul(t[2],k[2]),t13=mul(t[1],k[3]),t10=mul(t[1],k[0]);
  K be[7]={t31,t02^t04^t21^t22^t30,mul2(t[0]^t[2],k[5],t[3],k[6])^t10^t13,t04^t10^mul(t[1],k[6])^t30,t02^mul(t[0],k[3])^t22,t04^t31,t02^t13^t21^t30},ga[7]={k[0]^k[1]^k[2]^k[3],k[1]^k[4],k[0]^k[2]^k[3],k[1]^k[2]^k[3]^k[4],k[0]^k[2]^k[4],k[1]^k[2]^k[4]^k[5],k[0]^k[3]^k[6]};
  U7{int o=224+8*(x<5?5*y+x:21+2*y+x);B3 e=b3_(be[x]),f=b3_(s[x<2?x:x-1]);K8 g=mul8(XP8[0],bc(ga[x]));for(int z=0;z<8;z++,g=x8(g)){GM[o+z]=g^red(x==2||x>4?wb(E2[z],e):wb(E2[z],e)^wb(EX[z],f));ZM[o+z]=FD_[200+56*y+8*x+z];}}}
 lt<0>(KT,GM+16);lt<1>(FD_,ZM+16);for(int z=0;z<8;z++)GM[216+z]=ZM[216+z]=GM[424+z]=ZM[424+z]=K8{};LP_(9)
 bad|=gl_bwd(w,x,E1,E2,s1,s2,tp[0][1],GM+512,wc);LP_(10)K8 mu[16];for(int o=0;o<16;o++)mu[o]=ld8(cell+cMU+8*o);t128(mu,ZM);
 {const u8*ab=(u8*)(cell+cAUX);A3 a=A0,b=A0,d=A0;K8 e={},f={};for(int i=0;i<256;i++){K8 z=ZM[i],y=ZM[256+i],g=GM[256+i],h=GM[512+i];mac(a,z,h);mac(b,z,g);mac(b,y,h);f=f^mz(ab[i],g);if(i>15)mac(d,y,GM[i]),e=e^mz(ab[i],GM[i]);}
  ms[nm]=fin(a);ms[nm+1]=fin(b);ms[nm+2]=fin(d)^hs(f);ms[nm+3]=hs(e);o0[nTR]=nm;p=tp[nTR];lr2(3,p);B3 r=b3_(p[1]),q=b3_(p[2]);K8 s=bc(p[2]);
  for(int i=0;i<256;i++){W8 g=wb(GM[256+i],r);if(i>15)g=g^wb(GM[i],q);GM[i]=red(g)^GM[512+i];ZM[i]=x3(red(wb(ZM[256+i],r)),mz(ab[i],s),ZM[i]);}}
 n=256;for(int k=1;k<nMR;k++)o0[nTR+k]=nm,lr(ZM,GM,MRD[k],n/=MRD[k],tp[nTR+k]);LP_(11)
 t128(ZM,mu);for(int o=0;o<16;o++)st8(sv+8*o,mu[o]);HK(rn_,sv,128);fs_long(st,sv,128,16+rn_++,c,129);for(int o=0;o<16;o++)mkm(ld8(c+8*o),M[o]);K*wt=(K*)lc_w(),tc[64]={one},sk[17],SM=one;
 n=1;for(int k=nMR-1;k>=0;n*=MRD[k--])for(int d=MRD[k]-1;d;d--)for(int i=0;i<n;i++)tc[d*n+i]=mul(tc[i],tp[nTR+k][d]);
 {K s=one;for(int k=nTR+nMR-1;k>=0;k--){if(k==nTR-1)SM=s,s=mul(s,iv);sk[k]=s;s=mul(s,tp[k][(k<nTR?TRD[k]:MRD[k-nTR])-1]);}o0[nTR+nMR]=nm;scl(0,39,s,wt+cPAD);for(int k=0;k<nTR+nMR;k++)scl(o0[k],o0[k+1],sk[k],wt+cPAD);memset(wt+cPAD+NM,0,144);wt[cPAD+NM]=mul(s1[47],SM);}
 K8 e8[4];for(int o=0;o<4;o++)e8[o]=ld8(ec+8*o);for(int i=0;i<97;i++){int s=i/18,q=i%18+(i>94?8:0);B3 f=b3_(s<5&&q<13?mul2(tc[1+q],es[s+1],tc[14+q],es[s]):mul(tc[14+q],es[s]));for(int o=0;o<4;o++)st8(of+27*i+8*o,red(wb(e8[o],f)));}
 memset(of+cIN,0,16*(cMU+64-cIN));for(int q=0;q<10;q++){B3 f=b3_(mul(tc[1+q],es[0]));for(int o=0;o<4;o++)st8(ec+8*o,red(wb(e8[o],f)));for(int i=0;i<27;i++)of[mp[i][q]<0?3071:mp[i][q]]^=ec[i];}memcpy(of+cAUX,tc+32,256);
 {B3 f=b3_(SM);alignas(64) u64 xt[16][8];for(int y=0;y<cMU;y+=64){Z l[8],h[8];K8 O[8];for(int i=0;i<8;i++){K8 t=ld8(of+y+8*i);l[i]=PB(TB,t.l),h[i]=PB(TB,t.h);}q88(l);q88(h);memcpy(xt,l,512);memcpy(xt+8,h,512);pass(O,xt[0],M);for(int i=0;i<8;i++)st8(wt+y+8*i,y+8*i+8>cOUT?O[i]^red(wb(ld8(wc+y+8*i),f)):O[i]);}}
 memcpy(wt+cMU,c,2048);LP_(12)int rs_=lc_open(st,c+128)|!(S[0]|S[1])|!(SM[0]|SM[1]);LP_(13)return !!(bad[0]|bad[1])|2*rs_;}
