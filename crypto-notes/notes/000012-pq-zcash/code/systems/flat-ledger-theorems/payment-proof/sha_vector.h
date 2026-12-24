// sha_vector.h: lane types of sha_symbols.h on the engine's vectors (needs kernels.h)
#pragma once
#include "sha_symbols.h"
namespace sh{ static V RO[32],PM[4]; static u64 PMK[4];
static void init(){for(int n=0;n<32;n++){u8 t[64]; for(int z=0;z<64;z++)t[z]=(z&32)|((z+n)&31); RO[n]=VL(t);} for(int k=0;k<4;k++){u8 t[64]; PMK[k]=0; for(int z=0;z<64;z++){int s=src(k,z); t[z]=s&63; PMK[k]|=(u64)(s>=0)<<z;} PM[k]=VL(t);}}
AI V vpr(V a,int i,V b,int j){return i?(j?_mm512_shuffle_i64x2(a,b,0xee):_mm512_shuffle_i64x2(a,b,0x4e)):(j?_mm512_mask_mov_epi64(a,0xf0,b):_mm512_shuffle_i64x2(a,b,0x44));}
AI V vro(V a,int n,u64 m){return ~m?_mm512_maskz_permutexvar_epi8(m,RO[n],a):_mm512_permutexvar_epi8(RO[n],a);}
AI V vpk(V a,int u){constexpr u64 G[8]={0,0x8081028488102040ULL,0x40c08142c4881020ULL,0x2060c0a162c48810ULL,0x103060d0b162c488ULL,0x889830e858b162c4ULL,0xc44c98f42c58b162ULL,0x62a64cfa962c58b1ULL}; return af(a,G[u]);}
struct LV{V v; static constexpr int D2=0; AI LV x(LV a,LV b){return{vx(a.v,b.v)};} AI LV mu(LV a,LV b,u64){return{gm(a.v,b.v)};} AI LV ck(LV a,u64 c){return{vx(a.v,_mm512_maskz_set1_epi8(c,1))};} AI LV mk(LV a,u64 m){return{_mm512_maskz_mov_epi8(m,a.v)};}
 AI LV ro(LV a,int n,u64 m){return{vro(a.v,n,m)};} AI LV pr(LV a,int i,LV b,int j){return{vpr(a.v,i,b.v,j)};} AI LV pm(LV a,int t){return{_mm512_maskz_permutexvar_epi8(PMK[t],PM[t],a.v)};} AI LV bc(LV a,int z){return{_mm512_permutexvar_epi8(_mm512_set1_epi8(z),a.v)};}};
struct OV{V*y; __attribute__((always_inline)) void put(int s,int u,LV a){y[s]=u?vx(y[s],vpk(a.v,u)):a.v;} __attribute__((always_inline)) void low(int s,int t){y[s]=_mm512_maskz_mov_epi8(LO,y[t]);}};
template<int g> NI void v1(const V*__restrict x,V*__restrict y){V t[NS]; OV o{t}; syms((const LV*)x,o,g); UN for(int s=0;s<NS;s++)if(GRP[s]&g)y[s]=t[s];}
static void symV(const V*x,V*y,int g){switch(g&3){case 1:v1<1>(x,y);break;case 2:v1<2>(x,y);break;case 3:v1<3>(x,y);} if(g&gW)v1<gW>(x,y); if(g&gM)v1<gM>(x,y); if(g&gK1)v1<gK1>(x,y); if(g&gK2)v1<gK2>(x,y); if(g&gY)v1<gY>(x,y);}
// K lanes: linear parts plane by plane, the three carry chains of one stored lane in one product. x has stride S planes
#define TA_ (SC_->sh)
#define TB_ (TA_+20)
#define TC_ (TA_+28)
#define TD_ (TA_+46)
AI void kq(const KQ*a,const KQ*b,KQ*o){km((const KV*)a,(const KV*)b,(KV*)o);}
#define PL_ for(int p=0;p<16;p++)
AI LV cp(LV a,u64 c,int p){return{vx(a.v,_mm512_maskz_set1_epi8(p?0:c,1))};}
static void mus(int n){for(int i=0;i<n;i++)kq(TA_+i,TB_+i,TC_+i);}
AI void pkp(KV*y,int p,int u,LV a){y->p[p]=u?vx(y->p[p],vpk(a.v,u)):a.v;}
#define LD(i) LV{x[(i)*S+p]}
#define T_(t,i) LV{t[i].p[p]}
#define ST(t,i,e) t[i].p[p]=(e).v
typedef LV L;
AI L g3(L a,L b,L c,int k,u64 m){return x3(k?L::ro(a,k,m):L::mk(a,m),k!=1?L::ro(b,(k+31)&31,m<<1):L::mk(b,m<<1),k!=2?L::ro(c,(k+30)&31,m<<2):L::mk(c,m<<2));} // place 3m+k of a,b,c to 3m, 3m+1, 3m+2
AI L sc(L a,int r,int k,u64 m){int n=(r-k+32)&31; return n?L::ro(a,n,m):L::mk(a,m);}                                                       // place 3m+r to 3m+k
AI L zt(int i,int p){L u=T_(TD_,i); return cp(L::x(x3(T_(TA_,i),T_(TB_,i),u),up(L::x(u,T_(TC_,i)),~B0_)),ALL,p);}
template<int S> AI L wq(const V*x,int p,int i,int j){return L::pr(LD(i>>1),i&1,LD(j>>1),j&1);}
template<int S,int t0> NI void kW3(const V*x,KV*y){PL_ SU for(int i=0;i<3;i++){int t=t0+i; L a=sg(wq<S>(x,p,t-2,t+10),17,19,10,1),b=wq<S>(x,p,t-7,t+5),c=sg(wq<S>(x,p,t-15,t-3),7,18,3,1),u=x3(a,b,c);
   ST(TA_,i,L::x(a,b));ST(TB_,i,L::x(a,c));ST(TD_,i,a); ST(TA_,3+i,L::x(u,wq<S>(x,p,t-16,t-4)));ST(TB_,3+i,cp(L::x(u,wq<S>(x,p,t,t+12)),ALL,p));}
 mus(6); PL_ SU for(int i=0;i<3;i++){L a=T_(TD_,i),v=x3(T_(TA_,i),T_(TB_,i),a),u=x3(T_(TA_,3+i),T_(TB_,3+i),v); ST(TA_,i,L::x(u,up(L::x(a,T_(TC_,i)),~B0_))); ST(TB_,i,L::x(u,up(L::x(v,T_(TC_,3+i)),~B0_))); ST(TD_,i,u);}
 mus(3); PL_ SU for(int i=0;i<3;i++)pkp(y+ySW0+(t0+i)/24,p,(t0+i)&7,zt(i,p));}
template<int S> NI void kW(const V*x,KV*y){kW3<S,16>(x,y);kW3<S,19>(x,y);kW3<S,22>(x,y);kW3<S,25>(x,y); PL_{V a=x[p],b=ZV,c=ZV,e=x[12*S+p]; SU for(int u=1;u<8;u++){V t=vpk(x[u*S+p],u); if(u<2||u>4)a=vx(a,t); else b=vx(b,t),c=vx(c,L::mk({t},WAM[u-2]).v); e=vx(e,vpk(x[(12+u)*S+p],u));} y[yWI].p[p]=vx(a,b); y[yWA].p[p]=vx(a,c); y[yWO].p[p]=e;}}
constexpr u64 gk(u64 a,u64 b,u64 c,int k){return (a>>k&M0&~D(1u<<30))|(b>>k&M0&~D(1u<<30))<<1|(c>>k&M0&~D(1u<<30))<<2;}
template<int S,int T> NI void kK(const V*x,KV*y){constexpr int n=T?5:6,o=T?10:4; constexpr u64 m=M0&~D(1u<<30); u64 kk[6][3]; SU for(int j=0;j<6;j++)SU for(int r=0;r<3;r++){int t=24*T+o+10*r+j; kk[j][r]=j<5?KK[t]|(u64)KK[t+5]<<32:r<2?KK[2*r]|(u64)KK[2*r+1]<<32:0;}
 PL_{L w[25]; SU for(int i=0;i<25;i++)w[i]=LD(i); SU for(int j=0;j<n;j++){L a[3],q[3]; SU for(int r=0;r<3;r++)a[r]=j<5?wp(w,o+10*r+j,o+10*r+j+5):r<2?w[r]:L{ZV},q[r]=cp(a[r],kk[j][r],p),ST(TD_,3*j+r,q[r]);
   L c=j<5?L::ro(w[20+j],29,D(0x3ffffff8)):L::x(L::ro(L::x(L::pm(w[20],0),L::pm(w[21],1)),1,ALL),L::x(L::pm(w[22],0),L::pm(w[23],1))); c=L::x(c,x3(L::mk(a[0],kk[j][0]&B0_),L::ro(a[1],31,(kk[j][1]&B0_)<<1),L::ro(a[2],30,(kk[j][2]&B0_)<<2)));
   ST(TD_,18+j,c); ST(TB_,j,cp(c,gk(kk[j][0],kk[j][1],kk[j][2],1),p)); SU for(int k=1;k<4;k++)ST(TA_,6*(k-1)+j,g3(q[0],q[1],q[2],k,m));}}
 for(int j=0;j<n;j++){u64 b[3]; for(int k=0;k<3;k++)b[k]=gk(kk[j][0],kk[j][1],kk[j][2],k+1); KQ*c=TB_+j; for(int k=0;k<3;k++){KQ*r=TC_+6*k+j; kq(TA_+6*k+j,c,r); V z=r->p[0]; if(k)c->p[0]=vx(c->p[0],_mm512_maskz_set1_epi8(b[k],1)); r->p[0]=vx(z,_mm512_maskz_set1_epi8(b[k]^(k<2?b[k+1]:0),1)); c=r;}}
 PL_{L k5={ZV}; SU for(int j=n-1;j>=0;j--){L c=T_(TD_,18+j),s1=T_(TC_,j),s2=T_(TC_,6+j),s3=T_(TC_,12+j); SU for(int r=0;r<(j<5?3:2);r++){L z=x3(x3(T_(TD_,3*j+r),sc(c,r,1,m<<1),sc(s1,r,2,m<<2)),sc(s2,r,3,m<<3),sc(s3,r,4,B31)); if(j<5)ST(TA_,5*r+j,z); else pkp(y+yZa,p,2*r,L::mk(z,LO)),pkp(y+yZa,p,2*r+1,L::mk(L::pr(z,1,z,1),LO));}
   if(j==5)k5=s3; else{L k=L::mk(L::x(LD(20+j),s3),D(0x7ffffff)); if(!T&&j<4)k=x3(k,L::mk(LD(20+j),XT),L::pm(sc(k5,j>>1,4,CK),2+(j&1))); ST(TA_,15+j,k);}}
  SU for(int r=0;r<4;r++)SU for(int j=0;j<5;j++)pkp(y+(T?yZe:yZb)+r,p,j,T_(TA_,5*r+j));}}
template<int S> AI L sa(const V*x,int p,int k){return k>3?LD(6+k):L::pr(LD(k?k>1?20:21:11),k==2,LD(11+k),0);}
template<int S> AI L se(const V*x,int p,int k){return k>3?LD(11+k):L::pr(LD(k?k>2?21:22:23),k&1,LD(16+k),0);}
template<int S,int j> NI void kR1(const V*x,KV*y){PL_{L e=se<S>(x,p,j+3),g=se<S>(x,p,j+1),a=sa<S>(x,p,j+3),X=LD(j),T=LD(5+j); ST(TA_,0,e);ST(TB_,0,L::x(se<S>(x,p,j+2),g));ST(TD_,0,g); ST(TA_,1,L::x(a,sa<S>(x,p,j+2)));ST(TB_,1,L::x(a,sa<S>(x,p,j+1)));ST(TD_,1,a);
   ST(TA_,2,L::x(X,sg(e,6,11,25,0)));ST(TB_,2,cp(L::x(X,T),ALL,p)); ST(TA_,3,L::x(T,sg(a,2,13,22,0)));ST(TB_,3,cp(L::x(T,LD(10+j)),ALL,p));
   if(j){L d=j<4?sa<S>(x,p,j):L::pr(LD(10),0,LD(11),0); ST(TD_,4,d); ST(TA_,4,L::x(d,j<4?T:L::pr(T,0,LD(5),1))); ST(TB_,4,cp(L::x(d,j<4?LD(15+j):L::pr(LD(19),0,LD(15),1)),ALL,p));}}
 mus(j?5:4); PL_ SU for(int i=0;i<2;i++){L X=LD(5*i+j),u=x3(T_(TA_,2+i),T_(TB_,2+i),X); ST(TA_,i,L::x(u,up(L::x(X,T_(TC_,2+i)),~B0_))); ST(TB_,i,x3(u,T_(TD_,i),T_(TC_,i))); ST(TD_,i,u);}
 mus(2); PL_{pkp(y+yRL0,p,j,zt(0,p)); pkp(y+yRL1,p,j,zt(1,p)); if(j)pkp(y+yRL0+j/4,p,j<4?4+j:5,zt(4,p));}}
template<int S,int h> NI void kR2(const V*x,KV*y,int g){constexpr u64 m=M0&~D(1u<<30); KQ*U=TD_;
 PL_{L a[3],b[3],s=h?L::pr(LD(23),1,LD(19),1):LD(24); SU for(int r=0;r<3;r++){int j=3*h+r; b[r]=j<5?cp(se<S>(x,p,j),ALL,p):cp(L::pr(LD(5),0,LD(9),1),LO,p); a[r]=L::x(b[r],j<5?LD(j):L::pr(LD(15),0,LD(10),1)); ST(U,r,a[r]);}
  L c=cp(L::ro(s,29,D(0x3ffffff8)),h?D(3)|4:D(7),p),b0=g3(b[0],b[1],b[2],0,m),b3=g3(b[0],b[1],b[2],3,D(1u<<27)); ST(U,3,s); ST(U,4,b0); ST(U,7,b3); ST(TA_,0,g3(a[0],a[1],a[2],0,m)); ST(TB_,0,L::x(b0,c)); ST(TA_,1,g3(a[0],a[1],a[2],3,D(1u<<27))); ST(TB_,1,L::x(b3,s));
  SU for(int k=1;k<3;k++)ST(TA_,1+k,g3(a[0],a[1],a[2],k,m)),ST(U,4+k,g3(b[0],b[1],b[2],k,m));}
 mus(2); for(int k=0;k<2;k++){PL_{L t=L::x(T_(U,4+k),T_(TC_,0)); ST(U,4+k,t); ST(TB_,0,L::x(t,T_(U,5+k)));} kq(TA_+2+k,TB_,TC_);}
 PL_{L s=T_(U,3),t1=T_(U,4),t2=T_(U,5),t4=L::x(T_(U,7),T_(TC_,1)),de; SU for(int r=0;r<3;r++){int j=3*h+r; L z=cp(x3(x3(T_(U,r),sc(s,r,3,C2),sc(t1,r,1,m<<1)),sc(t2,r,2,m<<2),sc(t4,r,4,B31)),j<5?B0_:1,p); if(j==4)y[yPZ].p[p]=L::mk({y[yRZ].p[p]},LO).v; if(j<5)pkp(y+yRZ,p,j,z); else de=z;}
  pkp(y+yRL1,p,6+h,L::mk(x3(s,T_(U,6),T_(TC_,0)),D(0x3fffffff))); if(h){y[yRI].p[p]=vx(vx3(x[20*S+p],vpk(x[21*S+p],1),vpk(x[22*S+p],2)),vpk(L::pr(LD(23),0,de,0).v,3)); y[yRO].p[p]=vx(vx3(L::pr(LD(14),1,LD(13),1).v,vpk(L::pr(LD(12),1,de,1).v,1),vpk(L::pr(LD(18),1,LD(17),1).v,2)),vpk(L::pr(LD(16),1,LD(11),1).v,3)); ST(U,8,de);}}}
template<int S> NI void kP(const V*x,KV*y){constexpr int q[8]={0,1,2,4,5,6,7,3}; PL_ SU for(int u=0;u<4;u++){L d=u<3?LD(20+u):L::pr(LD(23),0,LD(24),1); ST(TD_,u,d); ST(TA_,u,L::x(d,L::pr(LD(q[2*u]),1,LD(q[2*u+1]),1))); ST(TB_,u,cp(L::x(d,L::pr(LD(8+q[2*u]),1,LD(8+q[2*u+1]),1)),ALL,p));}
 mus(4); PL_{SU for(int h=0;h<2;h++)y[yPL0+h].p[p]=L::mk({y[yRL0+h].p[p]},LO).v; SU for(int u=0;u<4;u++)pkp(y+yPF,p,u,zt(u,p)); pkp(y+yPF,p,4,L::mk(L::x(T_(TD_,8),L::pr(LD(24),1,LD(24),1)),LO)); pkp(y+yPO,p,0,L::pr(LD(13),0,LD(12),0)); pkp(y+yPO,p,1,L::pr(LD(11),0,LD(18),0)); pkp(y+yPO,p,2,L::pr(LD(17),0,LD(16),0)); pkp(y+yPO,p,3,L::pr(LD(15),0,LD(10),0));}}
template<int S> static void kR(const V*x,KV*y,int g){kR1<S,0>(x,y);kR1<S,1>(x,y);kR1<S,2>(x,y);kR1<S,3>(x,y);kR1<S,4>(x,y); kR2<S,0>(x,y,g);kR2<S,1>(x,y,g); if(g&gP)kP<S>(x,y);}
template<int S,int h> NI void kY4(const V*x,KV*y){PL_ SU for(int i=0;i<4;i++){int u=4*h+i; L a=LD(u),b=LD(8+u); ST(TA_,i,L::x(a,LD(16+(u&1)))); ST(TB_,i,cp(L::x(a,b),ALL,p)); ST(TA_,4+i,L::bc(LD(20),u>>1)); ST(TB_,4+i,L::x(b,LD(18+(u&1))));} mus(8);
 PL_ SU for(int i=0;i<4;i++){int u=4*h+i; L a=LD(u); pkp(y+yYF,p,u,cp(L::x(x3(T_(TA_,i),T_(TB_,i),a),up(L::x(a,T_(TC_,i)),~B0_)),ALL,p)); pkp(y+yYX,p,u,L::x(LD(18+(u&1)),T_(TC_,4+i)));}}
template<int S> static void kY(const V*x,KV*y){kY4<S,0>(x,y);kY4<S,1>(x,y);}
template<int S> NI void kM(const V*x,KV*y){constexpr u64 m=0xffffULL<<32; PL_{L s=L::bc(LD(25),63),l=bl(LD(4),LD(2),m); ST(TA_,0,s);ST(TA_,1,s); ST(TB_,0,L::x(LD(3),LD(5))); ST(TB_,1,L::x(l,bl(LD(6),LD(4),m))); ST(TD_,0,l);} mus(2); PL_ pkp(y+ySM,p,0,L::x(LD(3),T_(TC_,0))),pkp(y+ySM,p,1,L::x(T_(TD_,0),T_(TC_,1)));}
template<int S> static void symK(const V*x,KV*y,int g){if(g&3)kR<S>(x,y,g); if(g&gW)kW<S>(x,y); if(g&gM)kM<S>(x,y); if(g&gK1)kK<S,0>(x,y); if(g&gK2)kK<S,1>(x,y); if(g&gY)kY<S>(x,y);}
#undef LD
#undef ST
#undef T_
}
