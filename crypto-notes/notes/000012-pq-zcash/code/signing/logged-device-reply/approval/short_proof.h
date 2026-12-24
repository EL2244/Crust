// The approval proof: prover, Derive, Unpack (vector code), Check on a body (plain code). Not constant time. -DRANK_TEST: fixed challenges and controls for rank.cpp.
#pragma once
#include "../../../systems/logged-design/chain/approval/fast_check.h"
#ifdef RANK_TEST
static int FAM,CTL,CS;
#define RK_(...) __VA_ARGS__
#else
#define RK_(...)
#endif
enum{XP=1088,XQ=1640,NQ=551,RU=137,RO=145,NC=153,R4=140,TL=1152,M2T=TL+3072};
static int TJ(int t){return t<8?t%2*8:t-8;} static int PD(int t){return XP+24*(t-(t>8));}
struct RX:Rec{vector<int>J;int nc,dr;vector<char>op;}; // op[(N + p) >> h]: open
struct PX:PQ{int cap,bnd,wR,mR,bl;u16 iG[132],iT[NQ],XT[35][132],ZT[35][4];PX(int a,int b,int c,int e,int f,int g):PQ{a,b,c,4,e,3,60},cap(f),bnd(g){}
 void init(const Rel&r,const u8*pid/*32, then bd 32*/,const u8*hm){R=&r;N=S<<lv;k=16;d=15+l;A=32+l;n=r.ng;nr=NC+eta;port=112;wR=2*eta*(d+1);mR=wR+15&~15;m2=mR+M2T;bl=(l+3)/4;len=144+wR+TL-48+16*(A-1)+l*(32+2*RO)+64*cap;
  F(a,132){u16 x=1;F(c,33)if(a%33!=c)x=sm(x,OM[a^a/33*33+c]);iG[a]=sinv(x);}F(a,NQ){u16 x=1;F(c,NQ)if(a!=c)x=sm(x,OM[a^c]);iT[a]=sinv(x);}F(a,35){F(p,4)ZT[a][p]=1;F(c,132)XT[a][c]=sm(iG[c],sinv(OM[256+a^c])),ZT[a][c/33]=sm(ZT[a][c/33],OM[256+a^c]);}
  u32 t[63]={(u32)r.id,(u32)S,(u32)lv,(u32)l,4,(u32)eta,3,60,4,(u32)cap,(u32)bnd};memcpy(t+11,pid,32);memcpy(t+19,hm,144);memcpy(t+55,pid+32,32);GO("ty s",t,252).at(0,ty);mu.resize(9);F(i,9)mu[i]=s2l(hm+16*i);}
 int mark(RX&c)const{std::sort(c.J.begin(),c.J.end());c.op.assign(2*N,0);c.nc=S-2*l;for(int p:c.J)F(h,lv+1){char&o=c.op[N+p>>h];c.nc+=!o;o=1;}return c.nc;}
 void fin(RX&c,int i,GO&g)const{RK_(u8 z_[2]={(u8)i,(u8)CS};g=GO("fix",z_,2);)g.at(32,c.lk);int z=i>1?16*l:i?928:2*nr+46;c.co[i].resize(z);g.at(64,&c.co[i][0],z);if(i<2)return;
  for(c.dr=1;c.dr<=bnd;c.dr++){u8 x[72]={};g.one(bl+c.dr,x);c.J.clear();for(int j=0;j<51&&(int)c.J.size()<l;j++){int p=(x[10*j/8]|x[10*j/8+1]<<8)>>10*j%8&1023&N-1;if(!std::count(c.J.begin(),c.J.end(),p))c.J.push_back(p);}if((int)c.J.size()==l&&mark(c)<=cap)return;}c.J.clear();F(j,l)c.J.push_back(j);mark(c);}
 template<class T>void cop(const RX&c,T f)const{for(int p=0;p<N;){int h=lv;while(h>=0&&(p&(1<<h)-1||c.op[N+p>>h]))h--;if(h>=0)f(N+p>>h);p+=h<0?1:1<<h;}}}; // co-path by rising first leaf
static void DeriveX(const PX&P,const u8*x,u32 g,const u8*stub,RX&c){stm(x,g,c);F(i,3){memcpy(c.d[i],stub+60*i,60);GO q=gpre(P,c,i);P.fin(c,i,q);}}
struct Px{L r,w[5],Z[4],iZ[4],h[132],q[35],u[7],N[32],rho[7];};
template<class T>static L oth(L*h,int n,T f){L x=L1,z;F(a,n)h[a]=x,x=x*f(a);z=x;x=L1;while(n--)h[n]=h[n]*x,x=x*f(n);return z;} // h_a = product of the others
static void ptx(const PX&P,const Rec&c,Px*o){F(s,3){Px&p=o[s];p.r=s2l(&c.co[0][2*P.nr-2+16*s]);L b{p.r.b,0};b+=rt(b,4);b+=rt(b,5);p.r+=X0*EMB[(k2s(b.a)^(s+1))&3];RK_(if(CTL==1)p.r.b=0;if(CTL==2&&s)p.r=fr(o[0].r,16);)p.w[0]=p.r;F(i,4)p.w[i+1]=p.w[i]*p.w[i]+p.w[i];
  F(g,4)p.Z[g]=oth(p.h+33*g,33,[&](int a){return p.w[4]+L{EMB[OM[33*g+a]],0};});L z=linv(oth(p.iZ,4,[&](int a){return p.Z[a];}));F(g,4)p.iZ[g]=p.iZ[g]*z;F(a,132)p.h[a]=p.h[a]*EMB[P.iG[a]];
  z=oth(p.u,7,[&](int a){return p.r+L{EMB[OM[4640+a]],0};});z=oth(p.q,35,[&](int a){return a>33?z:p.w[4]+L{EMB[OM[256+a]],0};});p.N[0]=L1;F(i,5)F(j,1<<i)p.N[j+(1<<i)]=p.N[j]*p.w[i];F(i,7)p.rho[i]=z,z=z*p.r;}}
static void lagx(const Px&p,L h,int a,L*o){o[0]=h;for(int i=3;i>=0;i--)for(int j=0;j<16;j+=2<<i){L x=o[j]*(p.w[i]+L{EMB[OM[16*a+j>>i]],0});o[j+(1<<i)]=x;o[j]+=x;}} // h (W_4 + om a) / (r + om(16a + j))
static void uq(const Px&p,L th,int a,L*o){th=th*p.q[a];if(a<34)lagx(p,th,256+a,o);else F(j,7)o[j]=th*p.u[j];} // th T / (r + x_i)
static void tailx(const L*G,u8*o){F(i,12){L x=G[i];F(j,16)l2s(x,o+256*i+16*j),x=rt(x,0);}}
struct Bd{u8 key[32],pc[112];Bytes lf,nd,top,m2,m3;}; // the hashed strings, less fixed bytes and links of c_i
struct CX:CK{const PX&P;CX(const PX&p):CK(p),P(p){}
 void lagv(const Px*T,const L*h,int a,L*o)const{F(j,16)o[j]=L0;for(int s=0;s<3;s+=VW){V t[16],y[4];F(i,4)F(e,VW)((L*)&y[i])[e]=T[(s+e)%3].w[i];t[0]=*(V*)(h+s);for(int i=3;i>=0;i--)for(int j=0;j<16;j+=2<<i){V x=vm(t[j],y[i]^bc(L{em(OM[16*a+j>>i]),0}));t[j+(1<<i)]=x;t[j]^=x;}F(j,16)o[j]+=hs(t[j]);}}
 // w[c R4 + r] = weight of cell 16 r + c at the tail G (place 3p + s; 0: w0); returns c0
 L wts(const Rec&rc,const Px*T,const L*G,L*w,L*de)const{const Rel&R=*P.R;static L g[2180],kg[4096],M[32][16][2],M1[32][16];L th[4]={},ep[24],h[4]={},a[16],b[16];F(i,27)(i<3?th[i]:ep[i-3])=s2l(&rc.co[1][16*i]);
  V A[16],B[16];F(j,16)A[j]=bc(ep[8+j]*em(sfr(SD1[j%8],16-j))),B[j]=bc(ep[8+j]*em(sfr(SD2[j%8],16-j)));static L y7[128];
  auto tb=[&](L*m,int st,int i,V x){F(e,VW){int n=i+e,b=1<<n%4;L*q=m+n/4*16*st;for(int v=b;v<2*b;v++)q[v*st]=q[(v-b)*st]+((L*)&x)[e];}};
  for(int i=0;i<128;i+=VW){V x={},y={};F(j,16)x^=vm(A[j],*(V*)&PH[j][i]),y^=vm(B[j],*(V*)&PH[j][i]);tb(**M,2,i,x);tb(*M1,1,i,y);*(V*)(y7+i)=vm(bc(ep[15]*CI),*(V*)&PH[7][i])^vm(bc(ep[23]*CI),*(V*)&PH[15][i]);}
  int nv=R.nw+1,nk=ko.size()-1;memset(g,0,16*nv);memset(kg,0,16*nk);auto sc=[&](const int*a,const int*b,L y){L z[4]={L0,y,y*IO[2]};z[3]=y+z[2];for(;a<b;a++)g[*a>>8]+=(*a&252)?y*IO[*a&255]:z[*a&3];};auto adj=[&](int f,L y){sc(&t[0]+o[f],&t[0]+o[f+1],y);kg[id[f]]+=y;};
  F(p,4){for(int i=0;i<128;i+=VW)tb(**M+1,2,i,*(V*)(y7+i)^vm(bc(ep[2*p]*CI),*(V*)&PH[0][i])^vm(bc(ep[2*p+1]*CI),*(V*)&PH[8][i]));L e[3],f[3];F(s,3)e[s]=th[s]*T[s].iZ[p],f[s]=G?th[s]*G[3*p+s]:L0;
   for(int q=33*p;q<33*p+33;q++){F(s,3)h[s]=e[s]*T[s].h[q];lagv(T,h,q,a);F(s,3)h[s]=f[s]*T[s].h[q];lagv(T,h,q,b);
    F(j,16){__m256i u=_mm256_setzero_si256(),v=u;__m128i y=_mm_setzero_si128(),z=y;K x0=a[j].a,x1=a[j].b,x2=b[j].a,x3=b[j].b;
#pragma GCC unroll 16
     F(i,16)u^=_mm256_loadu_si256((__m256i*)M[i][x0>>4*i&15]),v^=_mm256_loadu_si256((__m256i*)M[16+i][x1>>4*i&15]),y^=_mm_loadu_si128((__m128i*)&M1[i][x2>>4*i&15]),z^=_mm_loadu_si128((__m128i*)&M1[16+i][x3>>4*i&15]);
     L x[3];_mm256_storeu_si256((__m256i*)x,u^v);_mm_storeu_si128((__m128i*)(x+2),y^z);g[16*q+j]+=x[0]+x[2];adj(16*q+j,x[1]);}}}
  {L cw[64]={},xc[8]={};F(i,7)F(s,3)xc[i]+=th[s]*T[s].rho[i];F(q,R.cl.size())cw[fq[q]]+=R.mu[q]<0?xc[R.cl[q]]:xc[R.cl[q]]*P.mu[R.mu[q]];static L K8[16];if(K8[0]==L0)F(i,16)K8[i]=rt(KB[i],3);F(q,R.cl.size())if(fq[q]==q){L a=ep[8]*cw[q],b=ep[16]*rt(cw[q],3);
   for(int i=0;i<16;i+=VW){V y=vm(bc(a),*(V*)&KB[i])^vm(bc(b),*(V*)&K8[i]);F(e,VW)adj(P.n+16*q+i+e,((L*)&y)[e]);}}}
  F(i,nk)sc(&kt[0]+ko[i],&kt[0]+ko[i+1],kg[i]);memset(w,0,256*R4);auto wc=[&](int q)->L&{return w[q%16*R4+q/16];};K w1=em(0x121);F(i,XP)wc(i)=g[2*i]*w1+g[2*i+1];
  auto cj=[&](L x,L*o){L y[24];F(j,16)y[8+j]=x,x=rt(x,0);F(j,8)y[j]=y[8+j%2*8];for(int q=0;q<24;q+=VW)*(V*)(o+q)=vm(*(V*)(ep+q),*(V*)(y+q));};
  F(i,24){L y[24],x=L0;F(s,3)x+=th[s]*T[s].N[i];cj(x,y);F(q,24)if(q!=8)wc(PD(q)+i)=y[q];}F(s,3)cj(th[s],de+24*s);
  F(q,35){F(s,3)h[s]=de[24*s+8]*T[s].q[q];if(q<34)lagv(T,h,256+q,a);else F(j,7)a[j]=h[0]*T[0].u[j]+h[1]*T[1].u[j]+h[2]*T[2].u[j];F(j,q<34?16:7)wc(XQ+16*q+j)=a[j]*em(P.iT[16*q+j]);}return g[nv-1]*W;}
 void iw(L*w)const{ifft(w,4,0,R4,[&](L*a,L*b,u16 t,int){V x=bc(L{em(t),0});for(int r=0;r<R4;r+=VW){V y=*(V*)(b+r)^=*(V*)(a+r);if(t)*(V*)(a+r)^=vk(y,x);}});}
 bool digs(const Rec&rc,const u8*key,const u8*pc,const u8*top,const u8*m,const u8*m3)const{u8 dg[64],cs[128];ht(TRT,pc,112,top,64*P.S,dg);bool ok=1;F(i,3){chain(rc,i,key,i>1?m3:i?m:dg,i>1?16*P.A:P.m2,cs);last(rc,i,0,cs,dg);memcpy(cs,dg,64);ok&=!memcmp(dg,rc.d[i],60);}return ok;}
 // Unpack, then the digests; B (may be 0) gets the body whenever Unpack does not refuse
 bool operator()(const RX&rc,const Bytes&wire,Bd*B=0)const{if((int)wire.size()!=P.len)return 0;int d=P.d,N=P.N;const u8*p=&wire[0],*key=p,*pc=p+32;p+=P.len-64*P.cap;static u8 m[8192],m3[1024],lf[32][408],tr[2048][64];P.cop(rc,[&](int y){memcpy(tr[y],p,64);p+=64;});u8 z_=0;while(p<key+P.len)z_|=*p++;if(z_)return 0;
  p=key+144;memcpy(m,p,P.wR);memset(m+P.wR,0,16);p+=P.wR;static Px T[3];ptx(P,rc,T);static L w[16*R4];L G[12],q[72],de[72];
  F(s,3){u8*o=m+P.mR+384*s;memcpy(o,p,128);memcpy(o+144,p+128,240);p+=368;L*e=q+24*s,y=L0;F(i,24)e[i]=i-8?s2l(o+16*i):L0;F(g,4)G[3*g+s]=e[2*g]+fr(e[2*g+1],8);for(int j=23;j>7;j--)y=y*y+e[j];F(i,7)y+=T[s].rho[i]*s2l(pc+16*i);l2s(e[8]=y,o+128);}
  tailx(G,m+P.mR+TL);L sum=wts(rc,T,G,w,de);{V z={};for(int i=0;i<72;i+=VW)z^=vm(*(V*)(de+i),*(V*)(q+i));sum+=hs(z);}L Vc[68]={};F(i,P.A)if(i!=15)memcpy(m3+16*i,p,16),Vc[i]=s2l(p),p+=16;l2s(Vc[15]=sum,m3+240);iw(w);
  static u16 Ga[400];static L GK[NC*4],RK[64*4];memset(Ga,0,800);memcpy(Ga,&rc.co[0][0],2*P.nr-2);{K x[NC+32];F(i,NC+32)x[i]=s2k(Ga+i);F(r,NC)F(e,8)((K*)GK)[8*r+e]=x[r+4*e];}F(i,d+1)F(e,8)((K*)RK)[8*i+e]=4*e<P.eta?s2k((u16*)(m+2*(i*P.eta+4*e))):0;
  int ll=32+2*P.nr,lc=(ll+143)/136;L ck[NC+3]={},Nz[68]={};
  F(n,P.l){int z=rc.J[n]+OFF;memset(lf[n],0,408);memcpy(lf[n],p,32+2*RO);u16*col=(u16*)(lf[n]+32);p+=32+2*RO;F(r,RO)ck[r].a=em(col[r]);Nz[0].a=1;
   F(i,6){K x=em(OM[z>>i]);if(1<<i<VW)F(e,1<<i)Nz[e+(1<<i)].a=km(Nz[e].a,x);else for(int e=0;e<1<<i;e+=VW)*(V*)&Nz[e+(1<<i)]=vk(*(V*)&Nz[e],bc(L{x,0}));}
   V y0={},y1={},nb[16];F(c,16)nb[c]=bc(Nz[c]);for(int r=0;r<R4;r+=VW){V a={},b={};F(c,16){V x=*(V*)&w[c*R4+r];a^=CM(x,nb[c],0);b^=CM(x,nb[c],1);}V x=vr(a,b),c=*(V*)&ck[r];y0^=CM(x,c,0);y1^=CM(x,c,1);}
   for(int i=0;i<P.A;i+=VW){V x=*(V*)&Vc[i],c=*(V*)&Nz[i];y0^=CM(x,c,0);y1^=CM(x,c,1);}
   l2s(s2l(col+RU)*Nz[16].a+hs(vr(y0,y1)),col+RO);F(r,8)ck[RO+r].a=em(col[RO+r]);V a[4/VW]={},b[4/VW]={};
   F(i,d+1){V c=bc(Nz[i]);F(e,4/VW){V x=*(V*)&RK[4*i+e*VW];a[e]^=CM(x,c,0);b[e]^=CM(x,c,1);}}F(i,NC){V c=bc(ck[i]);F(e,4/VW){V x=*(V*)&GK[4*i+e*VW];a[e]^=CM(x,c,0);b[e]^=CM(x,c,1);}}
   K o[8];F(e,4/VW)((V*)o)[e]=vr(a[e],b[e]);F(e,(P.eta+3)/4)o[e]=k2s(o[e]);memcpy(col+NC,o,2*P.eta);((u64*)lf[n])[17*lc-1]=TCOL|0x9full<<56;}
  F(v,P.lv+1){int y[40],c=0;for(int j:rc.J)if(!c||y[c-1]!=N+j>>v)y[c++]=N+j>>v;for(int n=0;n<c;n+=KW){KV s[25]={};int f=std::min((int)KW,c-n);if(v){F(e,f)F(i,16)s[i][e]=((u64*)tr[2*y[n+e]])[i];s[16]^=TNOD|v|0x9full<<56;kpv(s);}else F(b,lc){F(i,17)F(e,f)s[i][e]^=((u64*)lf[n+e])[17*b+i];kpv(s);}F(e,f)F(i,8)((u64*)tr[y[n+e]])[i]=s[i][e];}}
  if(B){memcpy(B->key,key,144);B->lf.clear();B->nd.clear();F(n,P.l){B->lf.insert(B->lf.end(),lf[n],lf[n]+ll);F(v,P.lv){u8*a=tr[N+rc.J[n]>>v&~1];B->nd.insert(B->nd.end(),a,a+128);}}B->top.assign(tr[P.S],tr[2*P.S]);B->m2.assign(m,m+P.m2);B->m3.assign(m3,m3+16*P.A);}
  return digs(rc,key,pc,tr[P.S],m,m3);}
 // Check on a body: bits 1 fixed, links; 2 digests; 4 T1; 8 T3; 16 fit of R; 32 T4'
 int body(const RX&rc,const Bd&B)const{int bad=0,ll=32+2*P.nr;for(int i=P.wR;i<P.mR;i++)bad|=!!B.m2[i];F(n,P.l){u8 a[64];int j=rc.J[n];ht(TCOL,&B.lf[ll*n],ll,0,0,a);F(v,P.lv){const u8*x=&B.nd[128*(P.lv*n+v)];bad|=!!memcmp(a,x+64*(j>>v&1),64);ht(TNOD|v+1,x,128,0,0,a);}bad|=!!memcmp(a,&B.top[64*(j>>P.lv)],64);}
  bad|=2*!digs(rc,B.key,B.pc,&B.top[0],&B.m2[0],&B.m3[0]);static Px T[3];ptx(P,rc,T);static L w[16*R4],ac[XP];L de[72],q[72],g[192],ze[31],t[16],x=L0,sum=wts(rc,T,0,w,de);F(i,72)q[i]=s2l(&B.m2[P.mR+16*i]),sum+=de[i]*q[i];F(i,192)g[i]=s2l(&B.m2[P.mR+TL+16*i]);F(i,31)ze[i]=s2l(&rc.co[1][432+16*i]);
  F(i,12)F(j,16)x+=ze[i]*ze[12+j]*(g[16*i]+(j?fr(g[16*i+j],j):q[i%3*24+i/3*2]+fr(q[i%3*24+i/3*2+1],8)));F(s,3){L y=L0;F(j,16)y+=fr(q[24*s+8+j],j);F(i,7)y+=T[s].rho[i]*s2l(B.pc+16*i);x+=ze[28+s]*y;}bad|=4*!(x==L0);bad|=8*!(sum==s2l(&B.m3[240]));
  x=L0;memset(ac,0,sizeof ac);const u16*Ga=(u16*)&rc.co[0][0],*Rm=(u16*)&B.m2[0];F(n,P.l){int z=rc.J[n]+OFF;const u16*c=(u16*)&B.lf[ll*n+32];u16 Nz[64]={1},lg[16];F(i,6)F(e,1<<i)Nz[e+(1<<i)]=sm(Nz[e],OM[z>>i]);F(j,16)lg[j]=sm(Nz[16],sinv(OM[z^j]));
   F(e,P.eta){u16 y=c[NC+e];F(i,P.d+1)y^=sm(Rm[i*P.eta+e],Nz[i]);F(r,NC)y^=sm(Ga[e+r],c[r]);bad|=16*!!y;}L y=s2l(c+RO)+s2l(c+RU)*EMB[Nz[16]],la=s2l(&rc.co[2][16*n]);F(i,P.A)y+=s2l(&B.m3[16*i])*EMB[Nz[i]];
   F(i,16*RU){K e=EMB[sm(lg[i%16],c[i/16])];y+=w[i%16*R4+i/16]*e;if(i<XP)ac[i]+=la*e;}x+=la*y;}
  F(s,3){L A[64]={};F(a,132){lagx(T[s],T[s].h[a],a,t);F(e,16){L y=ac[8*a+e/2]*EMB[e&1?1:0x121],z=t[e];F(j,16)A[a/33*16+j]+=y*z,z=rt(z,0);}}F(i,64)x+=g[(i/16*3+s)*16+i%16]*(A[i]*de[24*s+8+i%16]*EMB[sfr(SD2[i%8],16-i%16)]);}return bad|32*!(x==L0);}
 void prove(const In&in,Bytes&stub,Bytes&wire,Bd*B=0)const{const Rel&R=*P.R;int nr=P.nr,d=P.d,N=P.N;u8 tk[32],tm[256]={},pc[144];memcpy(tm,P.ty,32);memcpy(tm+32,in.z,196);tapekey(in.tn,tm,4,tk);RX rc;stm(in.m,in.g,rc);
  Bytes v(R.nw);R.wit(in.z,0,&v[0],0);if(BAD==1)v[5]^=1;if(BAD==6)v[2111]^=64;ports(P,&v[0],0,pc);if(BAD==2)pc[17]^=4;vector<u16>c(64*nr,0);F(i,d+1)tape(tk,i,&c[i*nr],2*nr);auto ce=[&](int q)->u16&{return c[q%16*nr+q/16];};F(i,XP)ce(i)=v[2*i]|v[2*i+1]<<8;RK_(if(!FAM)F(i,192)ce(XP+i)=77*i;if(CTL==3)F(i,d+1)c[i*nr+RU]=0;if(CTL>3)ce(PD(CTL)+7)=0;)
  F(r,8){u16 z=0;F(j,16)z^=c[j*nr+RO+r];c[15*nr+RO+r]^=z;}
  vector<u16>vt(R.nw+1),xt(P.n),X(3*P.n);F(i,R.nw)vt[i]=sm(ce(i/2),i&1?1:0x121);vt.back()=256;auto lift=[&](const Form&f){u16 r=0;for(auto e:f)r^=sm(e.c,vt[e.var]);return r;};
  F(u,P.n){xt[u]=lift(R.x[u]);u8 a=xt[u]>>8,y=LINV[v[u]];X[3*u]=a;X[3*u+1]=ESQ[7][y]|ESQ[1][y]<<8;X[3*u+2]=ESQ[7][a]|y<<8;}u16 pd[24][24]={},H[5][32]={};F(t,24)if(t-8)F(a,24)H[t<8?t/2:4][a]^=pd[t][a]=sfr(ce(PD(t)+a),TJ(t));
  F(a,132)ifft(&X[48*a],4,16*a,3,BS{3});F(a,35){u16 o[16]={};F(p,4){u16 e[48]={};F(j,16)e[3*j]=H[p][j]^sm(H[p][16+j],OM[256+a]),e[3*j+2]=p?0:H[4][j]^sm(H[4][16+j],OM[256+a]);for(int b=33*p;b<33*p+33;b++){int g=LG[P.XT[a][b]];u16*y=&X[48*b];F(j,48)e[j]^=y[j]?EX[LG[y[j]]+g]:0;}
    fft(e,4,4096+16*a,3,BS{3});F(j,16)o[j]^=sm(sm(e[3*j],e[3*j+1]),P.ZT[a][p])^e[3*j+2];}F(j,a<34?16:7)ce(XQ+16*a+j)=o[j];}if(BAD==3)ce(XQ+9)^=1;
  vector<u16>Q(NQ);F(i,NQ)Q[i]=sm(ce(XQ+i),P.iT[i]);ifft(&c[0],4,0,nr,BS{nr});int NN=N+OFF+63&~63;vector<u16>col(NN*nr);F(q,NN/64){memcpy(&col[64*q*nr],&c[0],128*nr);fft(&col[64*q*nr],6,64*q,nr,BS{nr});}
  Bytes tr(128*N),salt(32*N);u8 key[32],Rt[64],dg[64],cs[128];F(p,N/4)tape(tk,4096+p,&salt[128*p],128);tape(tk,8192,key,32);F(p,N)ht(TCOL,&salt[32*p],32,&col[(p+OFF)*nr],2*nr,&tr[64*(N+p)]);
  F(i,P.lv)for(int y=N>>i+1;y<N>>i;y++)ht(TNOD|i+1,&tr[128*y],128,0,0,&tr[64*y]);ht(TRT,pc,112,&tr[64*P.S],64*P.S,Rt);memcpy(ROOT,&tr[64*P.S],64);
  int rd=0;wire.clear();stub.clear();auto put=[&](const void*p,int n){wire.insert(wire.end(),(u8*)p,(u8*)p+n);};auto round=[&](const void*m,int n){chain(rc,rd,key,m,n,cs);last(rc,rd,0,cs,dg);memcpy(rc.d[rd],dg,60);memcpy(cs,dg,64);stub.insert(stub.end(),dg,dg+60);GO g=gpre(P,rc,rd);P.fin(rc,rd++,g);};
  put(key,32);put(pc,112);round(Rt,64);Bytes m(P.m2),m3(16*P.A);{const u16*G=(u16*)&rc.co[0][0];u16*o=(u16*)&m[0];F(i,d+1)F(e,P.eta){u16 z=c[i*nr+NC+e];F(r,NC)z^=sm(G[e+r],c[i*nr+r]);*o++=z;}}put(&m[0],P.wR);
  static Px T[3];ptx(P,rc,T);vector<u16>ft(R.lin.size());F(i,ft.size())ft[i]=lift(R.lin[i]);L G[12],de[72],t[64],Vv[64];
  F(s,3){L q[24]={};F(i,24)F(a,24)q[i]+=T[s].N[a]*EMB[pd[i][a]];F(a,35){uq(T[s],L1,a,t);F(j,a<34?16:7)q[8]+=t[j]*EMB[Q[16*a+j]];}
   F(p,4){L ac[32]={},y[16]={},iZ=T[s].iZ[p];for(int a=33*p;a<33*p+33;a++){lagx(T[s],T[s].h[a],a,t);F(j,16)for(u32 y=vt[16*a+j]|xt[16*a+j]<<16;y;y&=y-1)ac[__builtin_ctz(y)]+=t[j];}
    F(j,16){L z=L0;F(b,16){K e=EMB[sfr(1<<b,j)];y[j]+=ac[b]*e;if(j%8%7==0)z+=ac[16+b]*e;}if(j%8==0)q[2*p+j/8]+=z*iZ*CI;if(j%8==7)q[8+j]+=z*iZ*C7;}if(BAD==5&&s+p==2)q[2*p]+=L1;L g=G[3*p+s]=q[2*p]+q[2*p+1];F(j,16)q[8+j]+=(g*D2[j%8]+iZ*D1[j%8])*y[j];}
   F(i,R.cl.size()){L x=T[s].rho[R.cl[i]],y=L0,z=L0;if(R.mu[i]>=0)x=x*P.mu[R.mu[i]];F(b,16)y+=KB[b]*EMB[ft[16*i+b]],z+=KB[b]*EMB[sfr(ft[16*i+b],8)];q[8]+=x*y;q[16]+=x*z;}
   if(BAD==4&&s==1)q[10]+=L1,q[11]+=L1;F(i,24){u8*o=&m[P.mR+16*(24*s+i)];l2s(rtj(q[i],TJ(i)),o);if(i-8)put(o,16);}}
  tailx(G,&m[P.mR+TL]);if(BAD==7)m[P.mR+TL+700]^=1;round(&m[0],P.m2);static L w[16*R4];wts(rc,T,G,w,de);iw(w);F(z,64)Vv[z]=s2l(&col[z*nr+RO])+s2l(&col[z*nr+RU])*EMB[OM[z>>4]];
  F(r,RU)F(q,4){F(j,16)t[j]=w[j*R4+r];fft(t,4,16*q,1,BL{});F(j,16)Vv[16*q+j]+=t[j]*EMB[col[(16*q+j)*nr+r]];}ifft(Vv,6,0,1,BL{});F(i,P.A){l2s(Vv[i],&m3[16*i]);if(i-15)put(&m3[16*i],16);}round(&m3[0],16*P.A);
  for(int p:rc.J)put(&salt[32*p],32),put(&col[(p+OFF)*nr],2*RO);P.cop(rc,[&](int y){put(&tr[64*y],64);});wire.resize(P.len);
  if(B){memcpy(B->key,&wire[0],144);B->lf.clear();B->nd.clear();for(int p:rc.J){B->lf.insert(B->lf.end(),&salt[32*p],&salt[32*p]+32);u8*a=(u8*)&col[(p+OFF)*nr];B->lf.insert(B->lf.end(),a,a+2*nr);F(v,P.lv)a=&tr[64*(N+p>>v&~1)],B->nd.insert(B->nd.end(),a,a+128);}B->top.assign(&tr[64*P.S],&tr[128*P.S]);B->m2=m;B->m3=m3;}}};
