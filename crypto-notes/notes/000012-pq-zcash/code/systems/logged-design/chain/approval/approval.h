// approval.h: reference prover, Derive, Check. Not constant time. Test code.
#pragma once
#include "fields.h"
#include "oracle.h"
using u16=uint16_t;
#define F(i,n) for(int i=0;i<(int)(n);i++)
static K EMB[65536],KS[8][256],X0_;static u16 LG[65536],EX[131072+65536*2],OM[65536],S2[65536],SD1[8],SD2[8];static L PH[16][128],KB[16],X0;
static inline u16 sm(u16 a,u16 b){return a&&b?EX[LG[a]+LG[b]]:0;} static inline u16 sinv(u16 a){return EX[65535-LG[a]];} static u16 sfr(u16 a,int j){while(j--)a=S2[a];return a;}
static K SK[8][256],Y4i,CI,C7;static L Y4; // tower bytes: y1^2 = 21 y1 + 1, y(n+1)^2 = y_n y(n+1) + 1
static inline K s2k(const u16*t){K r=0;F(i,8)r^=SK[i][((u8*)t)[i]];return r;} static inline K k2s(K a){K r=0;F(i,8)r^=KS[i][a>>8*i&255];return r;}
static inline L s2l(const void*t){L x=Y4*s2k((u16*)t+4);x.a^=s2k((u16*)t);return x;} static inline void l2s(L a,void*t){K h=km(a.b,Y4i),o[2]={k2s(a.a^km(h,Y4.a)),k2s(h)};memcpy(t,o,16);}
static L rtj(L x,int j){F(b,4)if(j>>b&1)x=rt(x,b);return x;}
static void init(){fields();{vector<K>q(64);F(i,64)q[i]=km(1ull<<i,1ull<<i)^1ull<<i;K y[4]={IO[0x21]};F(i,4){K v=kinv(km(y[i],y[i]));if(i<3)y[i+1]=km(y[i],solve(q,v));else Y4=L{solve(q,v^1ull<<61),1}*y[3];}
  W=y[1];Y4i=kinv(Y4.b);X0=Y4*kinv(W);u8 c=EINV[0x21];CI=IO[c];C7=IO[efr(c,7)];F(p,8){K t=1;F(i,3)if(p>>i&1)t=km(t,y[i+1]);F(v,256)SK[p][v]=km(t,IO[v]);}
  F(j,8)D1[j]=km(km(W,IO[LC[j]]),IO[efr(c,j)]),D2[j]=km(IO[efr(LC[(j+1)%8],7)]^km(W,IO[efr(LC[(j+7)%8],1)]),IO[efr(c,j)]);}std::map<K,u16>bk;F(t,65536)bk[EMB[t]=IO[t&255]^km(W,IO[t>>8])]=t;
 for(int g=256;;g++){K x=1;int i=0;do{u16 t=bk[x];EX[i]=EX[i+65535]=t;LG[t]=i++;x=km(x,EMB[g]);}while(x!=1);if(i==65535)break;}
 F(t,65536)S2[t]=sm(t,t);OM[1]=1;F(i,15){int t=0;while((S2[t]^t)!=OM[1<<i])t++;F(v,2<<i)OM[v+(2<<i)]=OM[v]^t;}F(j,8)SD1[j]=bk[D1[j]],SD2[j]=bk[D2[j]];vector<K>im(64);F(i,64){K t=1ull<<i;im[i]=s2k((u16*)&t);}
 F(i,64){K x=solve(im,1ull<<i);int b=1<<i%8;for(int v=b;v<2*b;v++)KS[i/8][v]=KS[i/8][v-b]^x;}
 F(j,16)F(i,128)PH[j][i]=rtj(i<64?L{1ull<<i,0}:L{0,1ull<<(i-64)},j);F(i,16){u16 t[8]={};t[i/2]=i&1?256:1;KB[i]=s2l(t)*CI;}
}
template<class T,class M>static void fft(T*a,int lg,int base,int st,M mad){for(int i=lg-1;i>=0;i--)for(int j=0;j<1<<lg;j+=2<<i)F(e,1<<i)mad(a+(j+e)*st,a+(j+e+(1<<i))*st,OM[(base+j)>>i],0);}
template<class T,class M>static void ifft(T*a,int lg,int base,int st,M mad){F(i,lg)for(int j=0;j<1<<lg;j+=2<<i)F(e,1<<i)mad(a+(j+e)*st,a+(j+e+(1<<i))*st,OM[(base+j)>>i],1);}
struct BS{int n;void operator()(u16*a,u16*b,u16 t,int v){if(v)F(r,n)b[r]^=a[r];if(t){int g=LG[t];F(r,n)a[r]^=b[r]?EX[LG[b[r]]+g]:0;}if(!v)F(r,n)b[r]^=a[r];}};
struct BL{void operator()(L*a,L*b,u16 t,int v){if(v)*b+=*a;*a+=*b*EMB[t];if(!v)*b+=*a;}};
struct PQ{int S,lv,l,ka,eta,s,dw,b[3]/*zero bits a round*/;int nwc,N,k,d,A,n,n1,nb,bo,pc,ru,rq,rows,nr,tb,len,m2,port;vector<u16>iD,iE,iZ,XT;u8 ty[32];const Rel*R;vector<L>mu;
 void init(const Rel&r,const u8*pid/*32, then the branch's 32*/,const u8*hm){R=&r;N=S<<lv;k=1<<ka;d=k+l-1;A=d+k+1;n=r.ng;nb=(n+8*s+k-1)/k;n1=nb*k;for(bo=1;bo<nb;)bo*=2;nwc=r.nw/2;pc=(nwc+k-1)/k*k;ru=(pc+272*s+k-1)/k;rq=ru+nb;rows=rq+8;nr=rows+8+eta;for(tb=0;s>>tb;)tb++;port=16*r.ncl;
  len=32+port+64*(S-l)+2*eta*(d+1)+16*33*s+16*(A-1)+4*(!!b[0]+!!b[1]+!!b[2])+l*(32+2*rows+64*lv);iD=iE=iZ=vector<u16>(nb,1);XT.resize(nb*nb);
  F(a,nb){u16 z=1,x=1;F(c,nb){if(c!=a)x=sm(x,OM[a^c]);z=sm(z,OM[bo+a^c]);}iD[a]=iE[a]=sinv(x);iZ[a]=sinv(z);}F(a,nb)F(c,nb)XT[a*nb+c]=sm(iD[c],sinv(sm(iZ[a],OM[bo+a^c])));
  u32 t[88]={(u32)r.id,(u32)S,(u32)lv,(u32)l,(u32)ka,(u32)eta,(u32)s,(u32)dw,(u32)b[0],(u32)b[1],(u32)b[2]};int nh=r.nmu;memcpy(t+11,pid,32);memcpy(t+19,hm,16*nh);memcpy(t+19+4*nh,pid+32,32);GO("ty a",t,108+16*nh).at(0,ty);mu.resize(r.nmu);F(i,nh)mu[i]=s2l(hm+16*i);}
 int cl(int i)const{return i>1?6*l:i?16*(4*s+35):2*(nr-1)+16*s;}};
struct Rec{u32 g;u8 x[32],d[3][64]={},lk[32]={};Bytes co[3];}; // statement, stub, challenges
static GO gpre(const PQ&P,Rec&c,int i){u8 m[6*64]={};memcpy(m,P.ty,32);memcpy(m+32,c.x,32);memcpy(m+64,c.lk,32);m[96]=i+1;memcpy(m+100,&c.g,4);F(j,i+1)memcpy(m+128+64*j,c.d[j],P.dw);return GO("q a",m,188+64*i,4);} // dw <= 60
static bool gfin(const PQ&P,Rec&c,int i,GO&g){u32 o;g.at(0,&o,4);if(o&((1u<<P.b[i])-1))return 0;g.at(32,c.lk);c.co[i].resize(P.cl(i));g.at(64,&c.co[i][0],P.cl(i));return 1;}
static void stm(const u8*x,u32 g,Rec&c){memcpy(c.x,x,32);c.g=g;}
static bool Derive(const PQ&P,const u8*x,u32 g,const u8*stub,Rec&c){stm(x,g,c);F(i,3){memcpy(c.d[i],stub+P.dw*i,P.dw);GO g=gpre(P,c,i);if(!gfin(P,c,i,g))return 0;}return 1;}
static const u64 TCOL=28ull<<51,TNOD=29ull<<51,TDIG=30ull<<51,TRT=31ull<<51|5ull<<40,TMS=31ull<<51|6ull<<40;
static void ht(u64 w,const void*a,int na,const void*b,int nb,void*o){TS h;h.in(a,na);h.in(b,nb);if(h.n>128)kp12(h.s);h.n=128;h.in(&w,7);h.out(0x1f,o);} // data, zero fill, number and tag
static void chain(const Rec&c,int i,const u8*key,const void*m,int n,u8*s){if(!i)memcpy(s,key,32),memcpy(s+32,c.x,32),memcpy(s+64,m,64);else ht(TMS|i+1,c.x,32,m,n,s+64);} // s = the two words of c_(i+1)
static void last(const Rec&c,int i,u32 x,const u8*s,u8*o){ht(TDIG|(i?0:(u64)c.g<<36)|i+1ull<<32|x,s,128,0,0,o);}
struct Pt{L r,Z,w[6];vector<L>hD,hE,lo,rho;}; // all from the record
static vector<Pt>pts(const PQ&P,const Rec&c){const u8*q=&c.co[0][2*(P.nr-1)];vector<Pt>o(P.s);F(s,P.s){Pt&p=o[s];p.r=s2l(q+16*s);K b=p.r.b,t=b^kfr(b,16);t^=kfr(t,32);p.r+=X0*EMB[(k2s(t)^(s+1))&((1<<P.tb)-1)];
  p.w[0]=p.r;F(i,P.ka)p.w[i+1]=p.w[i]*p.w[i]+p.w[i];F(z,2){vector<L>&h=z?p.hE:p.hD;h.resize(P.nb);L x=L1;auto f=[&](int a){return p.w[P.ka]+L{EMB[OM[a+z*P.bo]],0};};F(a,P.nb)h[a]=x*EMB[P.iD[a]],x=x*f(a);if(!z)p.Z=x;x=z?p.Z:L1;for(int a=P.nb-1;a>=0;a--)h[a]=h[a]*x,x=x*f(a);} // hE holds Z
  p.lo.assign(P.k,L1);F(i,P.ka)F(j,1<<i)p.lo[j+(1<<i)]=p.lo[j]*p.w[i];L x=p.Z*p.Z;F(i,P.R->ncl+1)p.rho.push_back(x),x=x*p.r;}return o;}
static void lag(const PQ&P,const Pt&p,L th,int a,L*o){o[0]=th*p.hD[a];for(int i=P.ka-1;i>=0;i--)for(int j=0;j<P.k;j+=2<<i){L x=o[j]*(p.w[i]+L{EMB[OM[(a*P.k+j)>>i]],0});o[j+(1<<i)]=x;o[j]+=x;}} // th L_u(r), block a
static int PJ(int q){return q<2?8*q:(q-2)%16;}
struct Wt{vector<L>w,qa,qo,de;L c0;}; // cell weights, Q row factors qa[s][row], Q column factors qo[s][c], delta, constant
static void weights(const PQ&P,const Rec&c,const vector<Pt>&T,const u8*pub,Wt&o){const Rel&R=*P.R;L th[48],*ep=th+P.s;F(i,P.s+34)th[i]=s2l(&c.co[1][16*i]);vector<L>La(P.n1,L0),g(R.nw+R.npub+1,L0);L t[32];
 F(s,P.s)F(a,P.nb){lag(P,T[s],th[s],a,t);F(j,P.k)La[a*P.k+j]+=t[j];}
 static L M[32][16][2];L A[16];F(j,16)A[j]=ep[2+j]*EMB[sfr(SD2[j%8],16-j)]+ep[18+j]*EMB[sfr(SD1[j%8],16-j)];
 F(i,128){L x=L0;F(j,16)x+=A[j]*PH[j][i];L y=(ep[0]*PH[0][i]+ep[1]*PH[8][i]+ep[25]*PH[7][i]+ep[33]*PH[15][i])*CI;int b=1<<i%4;for(int v=b;v<2*b;v++)M[i/4][v][0]=M[i/4][v-b][0]+x,M[i/4][v][1]=M[i/4][v-b][1]+y;}
 auto adj=[&](const Form&f,L y){L m[4]={L0,y,y*IO[2]};m[3]=y+m[2];for(auto e:f)g[e.var]+=e.c<4?m[e.c]:y*IO[e.c];};
 F(u,P.n){__m256i a=_mm256_setzero_si256();F(i,16)a^=_mm256_loadu_si256((__m256i*)M[i][La[u].a>>4*i&15])^_mm256_loadu_si256((__m256i*)M[16+i][La[u].b>>4*i&15]);L x[2];_mm256_storeu_si256((__m256i*)x,a);g[u]+=x[0];adj(R.x[u],x[1]);}
 F(q,R.cl.size()){L x=L0;F(s,P.s)x+=th[s]*T[s].rho[R.cl[q]];if(R.mu[q]>=0)x=x*P.mu[R.mu[q]];F(i,16){L y=x*KB[i];adj(R.lin[16*q+i],ep[18]*y+ep[26]*rt(y,3));}}
 o.w.assign(P.ru*P.k,L0);F(i,P.nwc)o.w[i]=g[2*i]*EMB[0x121]+g[2*i+1];o.c0=g[R.nw+R.npub];F(i,R.npub)o.c0+=g[R.nw+i]*IO[pub[i]];o.c0=o.c0*W;
 F(a,8*P.s){L x=La[P.n1-8*P.s+a],y[16];F(j,16)y[j]=x,x=rt(x,0);F(q,34)o.w[P.pc+q*8*P.s+a]=ep[q]*y[PJ(q)];}
 o.de.resize(34*P.s);o.qa.clear();o.qo.clear();F(s,P.s){L x=th[s],y[16];F(j,16)y[j]=x,x=rt(x,0);F(q,34)o.de[34*s+q]=ep[q]*y[PJ(q)];F(a,P.nb)o.qa.push_back(T[s].hE[a]);F(j,P.k)o.qo.push_back(T[s].lo[j]*o.de[34*s+18]);}}
static void tail(const PQ&P,const L*e,const L*f,u8*o){int s=P.s;F(i,s)l2s(e[i],o+16*i),l2s(f[i],o+16*(s+i));F(z,2*s-1){L x=L0,y=L0;F(i,s){u16 g=1;F(j,s)if(j!=i)g=sm(g,sm(OM[z^j],sinv(OM[i^j])));x+=e[i]*EMB[g];y+=f[i]*EMB[g];}l2s(x*y,o+16*(2*s+z));}}
static vector<int>posn(const PQ&P,const Rec&c){vector<int>a(P.S),J;F(i,P.S)a[i]=i;const u8*q=&c.co[2][0];vector<int>lo(P.S,-1);F(i,P.l){u32 x;u16 y;memcpy(&x,q+6*i,4);memcpy(&y,q+6*i+4,2);std::swap(a[i],a[i+((u64)x*(P.S-i)>>32)]);lo[a[i]]=y&((1<<P.lv)-1);}F(i,P.S)if(lo[i]>=0)J.push_back(i<<P.lv|lo[i]);return J;}
enum{OFF=32};static int BAD=0; // BAD: plain negative tests
static void ports(const PQ&P,const u8*v,const u8*pub,u8*port){const Rel&R=*P.R;Bytes a(v,v+R.nw);a.insert(a.end(),pub,pub+R.npub);a.push_back(1);vector<L>c(R.ncl,L0);F(q,R.cl.size()){u8 f[16];F(i,16)f[i]=ev(R.lin[16*q+i],&a[0]);L x=s2l(f);c[R.cl[q]]+=R.mu[q]<0?x:x*P.mu[R.mu[q]];}F(i,R.ncl)l2s(c[i],port+16*i);}
struct In{u8 tn[32],z[32],k[32],m[32],aux[96];u32 g;}; // aux = bid, rq, name; g < 2^12
static void gen(const u8*seed,const u8*pid,const u8*name,In&o){u8 m[96];memcpy(m,seed,32);memcpy(m+32,pid,32);memcpy(m+64,name,32);GO("zn",m,96).at(0,o.z);GO("tn",m,96).at(0,o.tn);}
static u8 ROOT[64];
static bool Prove(const PQ&P,const In&in,Bytes&stub,Bytes&body){const Rel&R=*P.R;int k=P.k,nr=P.nr,d=P.d,np=8*P.s,n1=P.n1;
 u8 tk[32],tm[256]={};const u8*sec=in.z;memcpy(tm,P.ty,32);memcpy(tm+32,in.z,196);tapekey(in.tn,tm,4,tk);
 Rec rc;stm(in.m,in.g,rc);u8*pub=0;
 Bytes v(R.nw),port(P.port);R.wit(sec,(u8*)pub,&v[0],0);if(BAD==1)v[5]^=1;ports(P,&v[0],pub,&port[0]);if(BAD==2)port[17]^=4;
 vector<u16>c(128*nr,0);F(i,d+1)tape(tk,i,&c[i*nr],2*nr);auto ce=[&](int q)->u16&{return c[q%k*nr+q/k];};F(i,P.nwc)ce(i)=v[2*i]|v[2*i+1]<<8;
 F(r,8){u16 z=0;F(j,k)z^=c[j*nr+P.rows+r];c[(k-1)*nr+P.rows+r]^=z;}
 vector<u16>vt(R.nw+R.npub+1),xt(P.n),X(3*n1,0),E(3*n1,0);F(i,R.nw)vt[i]=sm(ce(i/2),i&1?1:0x121);F(i,R.npub)vt[R.nw+i]=pub[i]<<8;vt.back()=256;auto lift=[&](const Form&f){u16 r=0;for(auto e:f)r^=sm(e.c,vt[e.var]);return r;};
 F(u,P.n){xt[u]=lift(R.x[u]);u8 a=xt[u]>>8,y=LINV[v[u]];X[3*u]=a;X[3*u+1]=ESQ[7][y]|ESQ[1][y]<<8;X[3*u+2]=ESQ[7][a]|y<<8;}
 F(a,np){u16*g=&X[3*(n1-np+a)];F(q,34)g[(q+14)/16]^=sfr(ce(P.pc+q*np+a),PJ(q));u16 z=g[2]^sm(g[0],g[1])^(BAD==3&&a==2);g[2]^=z;ce(P.pc+18*np+a)^=z;}
 F(a,P.nb)ifft(&X[3*k*a],P.ka,a*k,3,BS{3});F(a,P.nb){u16*e=&E[3*k*a];F(b,P.nb){int g=LG[P.XT[a*P.nb+b]];u16*y=&X[3*k*b];F(j,3*k)e[j]^=y[j]?EX[LG[y[j]]+g]:0;}
  fft(e,P.ka,(a+P.bo)*k,3,BS{2});F(j,k)e[3*j]=sm(e[3*j],e[3*j+1]);ifft(e,P.ka,(a+P.bo)*k,3,BS{1});F(j,k)c[j*nr+P.ru+a]=sm(e[3*j]^e[3*j+2],P.iZ[a]);}
 vector<u16>cell(c.begin(),c.begin()+k*nr);ifft(&c[0],P.ka,0,nr,BS{nr});int NN=(P.N+OFF+127)&~127;vector<u16>col(NN*nr);F(q,NN/128){memcpy(&col[128*q*nr],&c[0],256*nr);fft(&col[128*q*nr],7,128*q,nr,BS{nr});}
 vector<Bytes>tr(P.lv+1);Bytes salt(32*P.N);u8 key[32],Rt[64],dg[64];F(p,P.N/4)tape(tk,4096+p,&salt[128*p],128);tape(tk,8192,key,32);tr[0].resize(64*P.N);F(p,P.N)ht(TCOL,&salt[32*p],32,&col[(p+OFF)*nr],2*nr,&tr[0][64*p]);
 F(i,P.lv){tr[i+1].resize(tr[i].size()/2);F(p,P.N>>i+1)ht(TNOD|i+1,&tr[i][128*p],128,0,0,&tr[i+1][64*p]);}ht(TRT,&port[0],P.port,&tr[P.lv][0],64*P.S,Rt);memcpy(ROOT,&tr[P.lv][0],64);
 u8 cs[128];int rd=0;bool ok=1;body.clear();stub.clear();auto put=[&](const void*p,int n){body.insert(body.end(),(u8*)p,(u8*)p+n);};
 auto round=[&](const void*m,int n){chain(rc,rd,key,m,n,cs);GO g=gpre(P,rc,rd);u32 x=0;for(;;x++){if(x>>P.b[rd]+11){ok=0;break;}last(rc,rd,x,cs,dg);memcpy(g.last60(),dg,P.dw);if(gfin(P,rc,rd,g))break;}memcpy(rc.d[rd],dg,P.dw);memcpy(cs,dg,64);stub.insert(stub.end(),dg,dg+P.dw);put(&x,4*!!P.b[rd]);rd++;};
 put(key,32);put(&port[0],P.port);round(Rt,64);if(!ok)return 0;
 int wR=2*P.eta*(d+1),mR=wR+15&~15;Bytes m(mR+16*(34*P.s+4*P.s-1));{const u16*G=(u16*)&rc.co[0][0];u16*o=(u16*)&m[0];F(i,d+1)F(e,P.eta){u16 z=c[i*nr+P.rows+8+e];F(r,P.rows+8)z^=sm(G[e+r],c[i*nr+r]);*o++=z;}}
 put(&m[0],wR);
 auto T=pts(P,rc);vector<u16>ft(R.lin.size());F(i,ft.size())ft[i]=lift(R.lin[i]);
 L ee[8],ff[8];F(s,P.s){L ac[32]={},t[32],p[35]={};F(a,P.nb){lag(P,T[s],L1,a,t);F(j,k){int u=a*k+j;if(u<P.n)for(u32 y=vt[u]|xt[u]<<16;y;y&=y-1)ac[__builtin_ctz(y)]+=t[j];else if(u>=n1-np)F(q,34){int z=P.pc+q*np+u-n1+np;p[q]+=t[j]*EMB[sfr(cell[z%k*nr+z/k],PJ(q))];}}
   L y=L0;F(j,k)y+=T[s].lo[j]*EMB[cell[j*nr+P.ru+a]];p[18]+=y*T[s].hE[a];}
  F(j,16){L y=L0,z=L0;F(b,16){K e=EMB[sfr(1<<b,j)];y+=ac[b]*e;if(j%8%7==0)z+=ac[16+b]*e;}p[2+j]+=y*D2[j%8];p[18+j]+=y*D1[j%8];if(j%8==0)p[j/8]+=z*CI;if(j%8==7)p[18+j]+=z*C7;}
  F(q,R.cl.size()){L x=T[s].rho[R.cl[q]],y=L0,z=L0;if(R.mu[q]>=0)x=x*P.mu[R.mu[q]];F(i,16)y+=KB[i]*EMB[ft[16*q+i]],z+=KB[i]*EMB[sfr(ft[16*q+i],8)];p[18]+=x*y;p[26]+=x*z;}
  if(BAD==4&&s==1)p[20]+=L1,p[21]+=L1;ee[s]=p[0]+p[1];ff[s]=L0;F(j,16)ff[s]+=p[2+j];F(q,34){l2s(rtj(p[q],PJ(q)),&m[mR+16*(34*s+q)]);if(q!=18)put(&m[mR+16*(34*s+q)],16);}}
 tail(P,ee,ff,&m[mR+16*34*P.s]);round(&m[0],m.size());if(!ok)return 0;
 Wt w;weights(P,rc,T,pub,w);L V[128],t[128];F(z,128)V[z]=s2l(&col[z*nr+P.rows])+s2l(&col[z*nr+P.rq])*EMB[OM[z>>P.ka]];
 F(r,P.ru+P.s){int s=r-P.ru;memcpy(t,s<0?&w.w[r*k]:&w.qo[s*k],16*k);ifft(t,P.ka,0,1,BL{});for(int q=128/k-1;q>=0;q--)memcpy(t+q*k,t,16*k),fft(t+q*k,P.ka,q*k,1,BL{});
  F(z,128)if(s<0)V[z]+=t[z]*EMB[col[z*nr+r]];else{L y=L0;F(a,P.nb)y+=w.qa[s*P.nb+a]*EMB[col[z*nr+P.ru+a]];V[z]+=t[z]*y;}}
 ifft(V,7,0,1,BL{});m.resize(16*P.A);F(i,P.A){l2s(V[i],&m[16*i]);if(i!=k-1)put(&m[16*i],16);}round(&m[0],m.size());if(!ok)return 0;
 auto J=posn(P,rc);for(int p:J){put(&salt[32*p],32);put(&col[(p+OFF)*nr],2*P.rows);F(i,P.lv)put(&tr[i][64*(p>>i^1)],64);}int j=0;F(i,P.S)if(j<P.l&&J[j]>>P.lv==i)j++;else put(&tr[P.lv][64*i],64);return 1;}
static inline __m128i cx(K a,K b){return cl(a,b);}
static bool Check(const PQ&P,const Rec&rc,const Bytes&body){const u8*pub=0;if((int)body.size()!=P.len)return 0;int k=P.k,d=P.d,wR=2*P.eta*(d+1),mR=wR+15&~15;const u8*p=&body[0],*key=p,*port=p+32,*nc[3];p+=32+P.port;nc[0]=p;p+=4*!!P.b[0];
 Bytes m(mR+16*(34*P.s+4*P.s-1)+8),m3(16*P.A);memcpy(&m[0],p,wR);p+=wR;auto T=pts(P,rc);Wt w;weights(P,rc,T,pub,w);L sum=w.c0,ee[8],ff[8];
 F(s,P.s){L q[35],y[3];F(i,34)if(i!=18)memcpy(&m[mR+16*(34*s+i)],p,16),q[i]=s2l(p),p+=16;q[18]=L0;y[0]=q[0]+fr(q[1],8);F(z,2){L x=L0;for(int j=15;j>=0;j--)x=x*x+q[2+16*z+j];y[1+z]=x;}
  q[18]=y[2]+(ee[s]=y[0])*(ff[s]=y[1]);F(i,P.R->ncl)q[18]+=T[s].rho[i]*s2l(port+16*i);l2s(q[18],&m[mR+16*(34*s+18)]);F(i,34)sum+=w.de[34*s+i]*q[i];}
 tail(P,ee,ff,&m[mR+16*34*P.s]);nc[1]=p;p+=4*!!P.b[1];L V[128];F(i,P.A)if(i!=k-1)memcpy(&m3[16*i],p,16),V[i]=s2l(p),p+=16;V[k-1]=sum;l2s(sum,&m3[16*k-16]);nc[2]=p;p+=4*!!P.b[2];
 F(r,P.ru)ifft(&w.w[r*k],P.ka,0,1,BL{});F(s,P.s)ifft(&w.qo[s*k],P.ka,0,1,BL{});int e4=(P.eta+3)/4,nc_=P.rows+8;vector<u16>G(P.nr+8,0);memcpy(&G[0],&rc.co[0][0],2*(P.nr-1));vector<K>GK(P.nr+4),RK((d+1)*e4);F(i,P.nr+4)GK[i]=s2k(&G[i]);F(i,d+1)F(e,e4)RK[e*(d+1)+i]=s2k((u16*)&m[2*(i*P.eta+4*e)]);
 auto J=posn(P,rc);Bytes top(64*P.S);vector<u16>col(P.nr+4);vector<K>ck(P.nr);K Nz[128];auto dot=[](const L*a,const K*b,int n){__m128i x=_mm_setzero_si128(),y=x;F(i,n)x^=cx(a[i].a,b[i]),y^=cx(a[i].b,b[i]);return L{red(x),red(y)};};vector<L>wr(P.ru);
 for(int j:J){int z=j+OFF;const u8*salt=p;memcpy(&col[0],p+32,2*P.rows);p+=32+2*P.rows;F(r,P.rows)ck[r]=EMB[col[r]];Nz[0]=1;F(i,7)F(e,std::min(1<<i,P.A-(1<<i)))Nz[e+(1<<i)]=km(Nz[e],EMB[OM[z>>i]]);
  F(r,P.ru)wr[r]=dot(&w.w[r*k],Nz,k);L y=dot(V,Nz,P.A)+dot(&wr[0],&ck[0],P.ru)+s2l(&col[P.rq])*Nz[k];F(s,P.s)y+=dot(&w.qo[s*k],Nz,k)*dot(&w.qa[s*P.nb],&ck[P.ru],P.nb);l2s(y,&col[P.rows]);F(r,8)ck[P.rows+r]=EMB[col[P.rows+r]];
  F(e,e4){__m128i x=_mm_setzero_si128();F(i,d+1)x^=cx(RK[e*(d+1)+i],Nz[i]);F(r,nc_)x^=cx(GK[4*e+r],ck[r]);K o=k2s(red(x));memcpy(&col[nc_+4*e],&o,8);}
  u8 a[128];ht(TCOL,salt,32,&col[0],2*P.nr,a+64*(j&1));F(i,P.lv){memcpy(a+64*(~j>>i&1),p,64);p+=64;ht(TNOD|i+1,a,128,0,0,i<P.lv-1?a+64*(j>>i+1&1):&top[64*(j>>P.lv)]);}}
 int j=0;F(i,P.S)if(j<P.l&&J[j]>>P.lv==i)j++;else memcpy(&top[64*i],p,64),p+=64;u8 dg[64],cs[128];ht(TRT,port,P.port,&top[0],64*P.S,dg);int mP=m.size()-8-mR;
 F(i,3){u32 x=0;memcpy(&x,nc[i],4*!!P.b[i]);if(!i)chain(rc,0,key,dg,64,cs);else if(i==2)chain(rc,i,0,&m3[0],16*P.A,cs);else chain(rc,i,0,&m[0],mR+mP,cs);last(rc,i,x,cs,dg);memcpy(cs,dg,64);if(memcmp(dg,rc.d[i],P.dw))return 0;}return 1;}
// c_i = E_k(block i) + sum_j mu_(i+j) F_j(z), i < nk, j < nz. Secrets z, k are the last wires.
static Rel relAes(int nz,int nk,int ng){int hole=nz==3?571:-1; // the public key Y has 47 bytes: dropping its last byte saves S-box (2, 14, 11) and leaves 2,112 = 33 * 64 of them; the last counted box takes its slot
 int ns=64,w0=ng+1&~1;Bld b(16+16*nz+nk,ng,w0+ns,0,ns);F(i,ns)b.R.secwire[i]=w0+i;int nx=192*(nz+nk);b.place=[&](int id,int r,int i){return r>2&&id>=0?192*id+16*(r-3)+i:nx++==ng?hole:nx-1;};
 vector<Bytes>z[2],w[2];F(i,ns)z[i/32].push_back(b.sec(i));F(i,ns/32)w[i]=b.keys(z[i],i);vector<Bld::Blk>o(nz+nk);F(q,nz+nk){F(i,16)o[q][i]=b.con(i%4||i>8?0:(q<nz?q:q-nz)>>i/4&1);o[q]=b.enc(w[q>=nz],o[q],q);if(q==2&&hole>0){o[2][15]=b.con(0);b.R.order.erase(std::find(b.R.order.begin(),b.R.order.end(),hole));}}
 if(nx!=ng+(hole>0)){printf("ng is %d\n",nx);exit(1);}auto gr=[&](int q,int c,int m){F(i,16)b.R.lin.push_back(b.sp(o[q][i]));b.R.cl.push_back(c);b.R.mu.push_back(m);};
 F(i,nk){gr(nz+i,i,-1);F(j,nz)gr(j,i,i+j);}b.R.ncl=nk;b.R.nmu=nk+nz-1;return b.done();}
