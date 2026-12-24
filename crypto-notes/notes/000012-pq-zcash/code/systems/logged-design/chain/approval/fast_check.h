// fast_check.h: CK = Check of approval.h, same bytes, vector code (VPCLMUL-512 + 8-way Keccak, else PCLMUL + 4-way AVX2). Test code.
#pragma once
#include "approval.h"
#ifdef __VPCLMULQDQ__
enum{VW=4,KW=8};typedef u64 V __attribute__((vector_size(64),aligned(8)));
#define CM(a,b,i) (V)_mm512_clmulepi64_epi128((__m512i)(a),(__m512i)(b),i)
#define UL(a,b) (V)_mm512_unpacklo_epi64((__m512i)(a),(__m512i)(b))
#define UH(a,b) (V)_mm512_unpackhi_epi64((__m512i)(a),(__m512i)(b))
static inline V bc(L x){return(V)_mm512_broadcast_i64x2(_mm_set_epi64x(x.b,x.a));} static inline L hs(V x){return{x[0]^x[2]^x[4]^x[6],x[1]^x[3]^x[5]^x[7]};}
#else
enum{VW=1,KW=4};typedef u64 V __attribute__((vector_size(16),aligned(8)));
#define CM(a,b,i) (V)_mm_clmulepi64_si128((__m128i)(a),(__m128i)(b),i)
#define UL(a,b) (V)_mm_unpacklo_epi64((__m128i)(a),(__m128i)(b))
#define UH(a,b) (V)_mm_unpackhi_epi64((__m128i)(a),(__m128i)(b))
static inline V bc(L x){return V{x.a,x.b};} static inline L hs(V x){return{x[0],x[1]};}
#endif
static inline V vr(V p,V q){V l=UL(p,q),h=UH(p,q);h^=h>>63^h>>61^h>>60;return l^h^h<<1^h<<3^h<<4;} static inline V vk(V x,V k){return vr(CM(x,k,0),CM(x,k,1));} // k in the low word
static inline V vm(V x,V y){V q=CM(x,y,17);return vr(CM(x,y,0)^CM(vr(q,q),bc(L{1ull<<61,0}),0),CM(x,y,1)^CM(x,y,16)^q);}
typedef u64 KV __attribute__((vector_size(8*KW)));
static void kpv(KV*s){static const u64 RC[12]={0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
 static constexpr int R[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};KV b[25],c[5],d[5];
 F(r,12){
#pragma GCC unroll 5
 F(x,5)c[x]=s[x]^s[x+5]^s[x+10]^s[x+15]^s[x+20];
#pragma GCC unroll 5
 F(x,5)d[x]=c[(x+4)%5]^(c[(x+1)%5]<<1|c[(x+1)%5]>>63);
#pragma GCC unroll 25
 F(i,25){KV t=s[i]^d[i%5];b[i/5+5*((2*(i%5)+3*(i/5))%5)]=R[i]?t<<R[i]|t>>(64-R[i]):t;}
#pragma GCC unroll 25
 F(i,25)s[i]=b[i]^(~b[i/5*5+(i+1)%5]&b[i/5*5+(i+2)%5]);
 s[0]^=RC[r];}}
static vector<Pt>pts2(const PQ&P,const Rec&c){const u8*q=&c.co[0][2*(P.nr-1)];vector<Pt>o(P.s);L y[16]={},x[16];int n=2*P.s;static L h[256][16],f[256][16];
 F(s,P.s){Pt&p=o[s];p.r=s2l(q+16*s);L b{p.r.b,0};b+=rt(b,4);b+=rt(b,5);p.r+=X0*EMB[(k2s(b.a)^(s+1))&((1<<P.tb)-1)];p.w[0]=p.r;F(i,P.ka)p.w[i+1]=p.w[i]*p.w[i]+p.w[i];y[2*s]=p.w[P.ka];y[2*s+1]=y[2*s]+L{EMB[OM[P.bo]],0};p.hD.resize(P.nb);p.hE.resize(P.nb);}
 F(i,16)x[i]=L1;F(a,P.nb)for(int i=0;i<n;i+=VW){V g=*(V*)&f[a][i]=*(V*)&y[i]^bc(L{EMB[OM[a]],0});*(V*)&h[a][i]=vk(*(V*)&x[i],bc(L{EMB[P.iD[a]],0}));*(V*)&x[i]=vm(*(V*)&x[i],g);}
 F(s,P.s)x[2*s+1]=o[s].Z=x[2*s],x[2*s]=L1;for(int a=P.nb-1;a>=0;a--){for(int i=0;i<n;i+=VW)*(V*)&h[a][i]=vm(*(V*)&h[a][i],*(V*)&x[i]),*(V*)&x[i]=vm(*(V*)&x[i],*(V*)&f[a][i]);F(s,P.s)o[s].hD[a]=h[a][2*s],o[s].hE[a]=h[a][2*s+1];}
 for(auto&p:o){p.lo.assign(P.k,L1);F(i,P.ka)F(j,1<<i)p.lo[j+(1<<i)]=p.lo[j]*p.w[i];L x=p.Z*p.Z;F(i,P.R->ncl+1)p.rho.push_back(x),x=x*p.r;}return o;}
#ifndef SHARED
#define SHARED 30
#endif
static u8*XB[4];
struct CK{vector<int>fq;const PQ&P;vector<int>o,t,ko,kt,id;K WI[256]; // forms cut in a local part and a shared part (id); term = var<<8 | coefficient
 CK(const PQ&p):P(p){const Rel&R=*P.R;F(i,256)WI[i]=EMB[i<<8];vector<int>n(R.nw+R.npub+1);vector<const Form*>f;for(auto&x:R.x)f.push_back(&x);for(auto&x:R.lin)f.push_back(&x);for(auto x:f)for(auto e:*x)n[e.var]++;
  std::map<vector<int>,int>m;o={0};ko={0};for(auto x:f){vector<int>y;for(auto e:*x)(n[e.var]>SHARED?y:t).push_back(e.var<<8|e.c);o.push_back(t.size());auto q=m.find(y);if(q==m.end()){q=m.insert({y,m.size()}).first;kt.insert(kt.end(),y.begin(),y.end());ko.push_back(kt.size());}id.push_back(q->second);}F(q,R.cl.size()){int z=0;auto eq=[&](int a,int b){return id[a]==id[b]&&o[a+1]-o[a]==o[b+1]-o[b]&&std::equal(&t[0]+o[a],&t[0]+o[a+1],&t[0]+o[b]);};for(;;z++){int i=0;while(i<16&&eq(P.n+16*q+i,P.n+16*z+i))i++;if(i==16)break;}fq.push_back(z);}}
 inline K em(u16 t)const{return IO[t&255]^WI[t>>8];}
 bool operator()(const Rec&rc,const Bytes&body)const{const u8*pub=0;if((int)body.size()!=P.len)return 0;const Rel&R=*P.R;int k=P.k,d=P.d,wR=2*P.eta*(d+1),mR=wR+15&~15,np=8*P.s,r4=P.ru+P.s+3&~3;const u8*p=&body[0],*key=p,*port=p+32,*nc[3];p+=32+P.port;nc[0]=p;p+=4*!!P.b[0];
  static u8 m[16384],m3[2048],top[8192],lf[72][704];XB[0]=m,XB[1]=m3,XB[2]=top,XB[3]=*lf;static L La[4096],g[4352],kg[4096],M[32][16][2],w[32*320],qa[8*256];memcpy(m,p,wR);memset(m+wR,0,16);p+=wR;auto T=pts2(P,rc);L th[8]={},ep[36]={};F(i,P.s+34)(i<P.s?th[i]:ep[i-P.s])=s2l(&rc.co[1][16*i]);int q6=16*34;
  memset(La,0,16*P.n1);for(int s=0;s<P.s;s+=VW){V t[32],y[5],h;F(i,5)F(e,VW)((L*)&y[i])[e]=s+e<P.s?T[s+e].w[i]:L0;F(a,P.nb){F(e,VW)((L*)&h)[e]=s+e<P.s?T[s+e].hD[a]:L0;t[0]=vm(h,*(V*)(th+s));
   for(int i=P.ka-1;i>=0;i--)for(int j=0;j<k;j+=2<<i){V x=vm(t[j],y[i]^bc(L{em(OM[(a*k+j)>>i]),0}));t[j+(1<<i)]=x;t[j]^=x;}F(j,k)La[a*k+j]+=hs(t[j]);}}
  V A[16];F(j,16)A[j]=bc(ep[2+j]*em(sfr(SD2[j%8],16-j))+ep[18+j]*em(sfr(SD1[j%8],16-j)));
  for(int i=0;i<128;i+=VW){V x={};F(j,16)x^=vm(A[j],*(V*)&PH[j][i]);V y=vm(bc(ep[0]*CI),*(V*)&PH[0][i])^vm(bc(ep[1]*CI),*(V*)&PH[8][i])^vm(bc(ep[25]*CI),*(V*)&PH[7][i])^vm(bc(ep[33]*CI),*(V*)&PH[15][i]);
   F(e,VW){int n=i+e,b=1<<n%4;for(int v=b;v<2*b;v++)M[n/4][v][0]=M[n/4][v-b][0]+((L*)&x)[e],M[n/4][v][1]=M[n/4][v-b][1]+((L*)&y)[e];}}
  int nv=R.nw+R.npub+1,nk=ko.size()-1;memset(g,0,16*nv);memset(kg,0,16*nk);auto sc=[&](const int*a,const int*b,L y){L z[4]={L0,y,y*IO[2]};z[3]=y+z[2];for(;a<b;a++)g[*a>>8]+=(*a&252)?y*IO[*a&255]:z[*a&3];};auto adj=[&](int f,L y){sc(&t[0]+o[f],&t[0]+o[f+1],y);kg[id[f]]+=y;};
  F(u,P.n){__m256i a=_mm256_setzero_si256(),b=a;K x0=La[u].a,x1=La[u].b;
#pragma GCC unroll 16
   F(i,16)a^=_mm256_loadu_si256((__m256i*)M[i][x0>>4*i&15]),b^=_mm256_loadu_si256((__m256i*)M[16+i][x1>>4*i&15]);L x[2];_mm256_storeu_si256((__m256i*)x,a^b);g[u]+=x[0];adj(u,x[1]);}
  {L cw[64]={},xc[64]={};F(i,R.ncl)F(s,P.s)xc[i]+=th[s]*T[s].rho[i];F(q,R.cl.size())cw[fq[q]]+=R.mu[q]<0?xc[R.cl[q]]:xc[R.cl[q]]*P.mu[R.mu[q]];F(q,R.cl.size())if(fq[q]==q){L x=cw[q];L a=ep[18]*x,b=ep[26]*rt(x,3);static L K8[16];if(K8[0]==L0)F(i,16)K8[i]=rt(KB[i],3);
   for(int i=0;i<16;i+=VW){V y=vm(bc(a),*(V*)&KB[i])^vm(bc(b),*(V*)&K8[i]);F(e,VW)adj(P.n+16*q+i+e,((L*)&y)[e]);}}}
  F(i,nk)sc(&kt[0]+ko[i],&kt[0]+ko[i+1],kg[i]);memset(w,0,16*k*r4);auto wc=[&](int q)->L&{return w[(q&k-1)*r4+(q>>P.ka)];};K w1=em(0x121);F(i,P.nwc)wc(i)=g[2*i]*w1+g[2*i+1];L sum=g[nv-1];F(i,R.npub)sum+=g[R.nw+i]*IO[pub[i]];sum=sum*W;
  auto cj=[&](L x,L*o){L y[36]={};F(j,16)y[2+j]=y[18+j]=x,x=rt(x,0);y[0]=y[2];y[1]=y[10];for(int q=0;q<34;q+=VW)*(V*)(o+q)=vm(*(V*)(ep+q),*(V*)(y+q));};
  F(a,np){L y[36];cj(La[P.n1-np+a],y);F(q,34)wc(P.pc+q*np+a)=y[q];}L ee[8],ff[8];int b4=P.nb+3&~3;
  F(s,P.s){L de[36],q[36]={},y[3];cj(th[s],de);F(a,b4)qa[s*b4+a]=a<P.nb?T[s].hE[a]:L0;F(j,k)w[j*r4+P.ru+s]=T[s].lo[j]*de[18];
   memcpy(m+mR+q6*s,p,288);memcpy(m+mR+q6*s+304,p+288,q6-304);F(i,34)if(i!=18)q[i]=s2l(p),p+=16;y[0]=q[0]+fr(q[1],8);y[1]=y[2]=L0;for(int j=15;j>=0;j--)y[1]=y[1]*y[1]+q[2+j],y[2]=y[2]*y[2]+q[18+j];
   q[18]=y[2]+(ee[s]=y[0])*(ff[s]=y[1]);F(i,P.R->ncl)q[18]+=T[s].rho[i]*s2l(port+16*i);l2s(q[18],m+mR+q6*s+288);de[34]=de[35]=L0;V z={};for(int i=0;i<34;i+=VW)z^=vm(*(V*)(de+i),*(V*)(q+i));sum+=hs(z);}
  tail(P,ee,ff,m+mR+q6*P.s);nc[1]=p;p+=4*!!P.b[1];L Vc[132]={};F(i,P.A)if(i!=k-1)memcpy(m3+16*i,p,16),Vc[i]=s2l(p),p+=16;Vc[k-1]=sum;l2s(sum,m3+16*k-16);nc[2]=p;p+=4*!!P.b[2];
  ifft(w,P.ka,0,r4,[&](L*a,L*b,u16 t,int){V x=bc(L{em(t),0});for(int r=0;r<r4;r+=VW){V y=*(V*)(b+r)^=*(V*)(a+r);if(t)*(V*)(a+r)^=vk(y,x);}});
  int n_=P.rows+8;static u16 G[400];static L GK[400*4],RK[128*4];memset(G,0,800);memcpy(G,&rc.co[0][0],2*(P.nr-1));{K x[400];F(i,n_+32)x[i]=s2k(G+i);F(r,n_)F(e,8)((K*)GK)[8*r+e]=x[r+4*e];}F(i,d+1)F(e,8)((K*)RK)[8*i+e]=4*e<P.eta?s2k((u16*)(m+2*(i*P.eta+4*e))):0;
  auto J=posn(P,rc);int ll=32+2*P.nr,lc=(ll+143)/136;const u8*pa[72];L ck[400]={},Nz[132]={};
  F(n,P.l){int z=J[n]+OFF;memset(lf[n],0,704);memcpy(lf[n],p,32+2*P.rows);u16*col=(u16*)(lf[n]+32);p+=32+2*P.rows;pa[n]=p;p+=64*P.lv;F(r,P.rows)ck[r].a=em(col[r]);Nz[0].a=1;
   F(i,7){K x=em(OM[z>>i]);int c=std::min(1<<i,P.A-(1<<i));if(c<VW)F(e,c)Nz[e+(1<<i)].a=km(Nz[e].a,x);else for(int e=0;e<c;e+=VW)*(V*)&Nz[e+(1<<i)]=vk(*(V*)&Nz[e],bc(L{x,0}));}
   V y0={},y1={},nb[32];F(c,k)nb[c]=bc(Nz[c]);L wr[324];for(int r=0;r<r4;r+=VW){V a={},b={};F(c,k){V x=*(V*)&w[c*r4+r];a^=CM(x,nb[c],0);b^=CM(x,nb[c],1);}*(V*)&wr[r]=vr(a,b);}
   L y=s2l(col+P.rq)*Nz[k].a;F(s,P.s){V a={},b={};for(int r=0;r<P.nb;r+=VW){V x=*(V*)&qa[s*b4+r],c=*(V*)&ck[P.ru+r];a^=CM(x,c,0);b^=CM(x,c,1);}y+=wr[P.ru+s]*hs(vr(a,b));wr[P.ru+s]=L0;}
   for(int r=0;r<P.ru;r+=VW){V x=*(V*)&wr[r],c=*(V*)&ck[r];y0^=CM(x,c,0);y1^=CM(x,c,1);}for(int i=0;i<P.A;i+=VW){V x=*(V*)&Vc[i],c=*(V*)&Nz[i];y0^=CM(x,c,0);y1^=CM(x,c,1);}
   l2s(y+hs(vr(y0,y1)),col+P.rows);F(r,8)ck[P.rows+r].a=em(col[P.rows+r]);V a[4/VW]={},b[4/VW]={};
   F(i,d+1){V c=bc(Nz[i]);F(e,4/VW){V x=*(V*)&RK[4*i+e*VW];a[e]^=CM(x,c,0);b[e]^=CM(x,c,1);}}F(i,n_){V c=bc(ck[i]);F(e,4/VW){V x=*(V*)&GK[4*i+e*VW];a[e]^=CM(x,c,0);b[e]^=CM(x,c,1);}}
   K o[8];F(e,4/VW)((V*)o)[e]=vr(a[e],b[e]);F(e,(P.eta+3)/4)o[e]=k2s(o[e]);memcpy(col+n_,o,2*P.eta);((u64*)lf[n])[17*lc-1]=TCOL|0x9full<<56;}
  for(int n=0;n<P.l;n+=KW){KV s[25]={};int c=std::min((int)KW,P.l-n);F(b,lc){F(i,17)F(e,c)s[i][e]^=((u64*)lf[n+e])[17*b+i];kpv(s);}
   F(v,P.lv){F(e,c){const u64*q=(u64*)(pa[n+e]+64*v);if(J[n+e]>>v&1)F(i,8)s[8+i][e]=s[i][e],s[i][e]=q[i];else F(i,8)s[8+i][e]=q[i];}F(i,9)s[16+i]=KV{};s[16]^=TNOD|v+1|0x9full<<56;kpv(s);}F(e,c)F(i,8)((u64*)top)[8*(J[n+e]>>P.lv)+i]=s[i][e];}
  int j=0;F(i,P.S)if(j<P.l&&J[j]>>P.lv==i)j++;else memcpy(top+64*i,p,64),p+=64;u8 dg[64],cs[128];ht(TRT,port,P.port,top,64*P.S,dg);int mP=(q6+64)*P.s-16;
  F(i,3){u32 x=0;memcpy(&x,nc[i],4*!!P.b[i]);if(!i)chain(rc,0,key,dg,64,cs);else if(i==2)chain(rc,i,0,&m3[0],16*P.A,cs);else chain(rc,i,0,&m[0],mR+mP,cs);last(rc,i,x,cs,dg);memcpy(cs,dg,64);if(memcmp(dg,rc.d[i],P.dw))return 0;}return 1;}};
