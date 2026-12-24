// The signer of suite C with options: -DSUITE=1|3 (BLAKE3 call, SHA-256), -DSEAL=0|1.
#ifndef SUITE
#define SUITE 1
#endif
#ifndef SEAL
#define SEAL 0
#endif
// Not constant time (tables are indexed by secrets).
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <algorithm>
#include <immintrin.h>
using u8=uint8_t; using u32=uint32_t; using u64=uint64_t; using K=u64; using std::vector; using Bytes=vector<u8>;
// ---------- fields ----------
static u64 nK=0,nH=0;                                   // counters: K products, hash calls
static inline __m128i cl(K a,K b){nK++;return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);}
static inline K red(__m128i p){K lo=_mm_cvtsi128_si64(p),h=_mm_extract_epi64(p,1);h^=h>>63^h>>61^h>>60;return lo^h^h<<1^h<<3^h<<4;}
static inline K km(K a,K b){return red(cl(a,b));}
static K kfr(K a,int j){while(j--)a=km(a,a);return a;}
static K kinv(K a){K r=1;for(int i=1;i<64;i++){a=km(a,a);r=km(r,a);}return r;}
struct L{K a,b;bool operator==(const L&o)const{return a==o.a&&b==o.b;}};   // a + b z
static const L L0{0,0},L1{1,0},LZ{0,1};
static inline L operator+(L x,L y){return{x.a^y.a,x.b^y.b};}
static inline L&operator+=(L&x,L y){x.a^=y.a;x.b^=y.b;return x;}
static inline L operator*(L x,K s){return{km(x.a,s),km(x.b,s)};}
static inline L operator*(L x,L y){__m128i p=cl(x.a,y.a),q=cl(x.b,y.b),s=cl(x.a^x.b,y.a^y.b);return{red(p^cl(red(q),1ull<<61)),red(s^p)};}
static L fr(L x,int j){while(j--)x=x*x;return x;}                          // phi^j
static L RT[6][16][256];                                                   // phi^(-2^s) by byte tables
static inline L rt(L x,int s){L r=L0;const u8*p=(const u8*)&x;for(int i=0;i<16;i++)r+=RT[s][i][p[i]];return r;}
static L linv(L x){L c{x.a^x.b,x.b};return c*kinv((c*x).a);}
static u8 em(u8 a,u8 b){u8 r=0;for(;b;b>>=1,a=a<<1^(a>>7?27:0))if(b&1)r^=a;return r;}
static u8 efr(u8 a,int j){while(j--)a=em(a,a);return a;}
static u8 EINV[256],SB[256],LINV[256],ESQ[8][256]; static K IO[256],CB[16],DUAL[8],W,D1[8],D2[8];
static const u8 LC[8]={0x05,0xfe,0x7f,0x5a,0x78,0x59,0xdb,0x6e};           // Lin^-1(v) = sum LC[j] v^(2^j)
static K pt(u32 p){K x=0;for(int i=0;p>>i;i++)if(p>>i&1)x^=CB[i];return x;}
static K pack(const u8*b){K t=0;for(int j=0;j<8;j++)t^=km(IO[b[j]],1ull<<j);return t;}
static K solve(vector<K>im,K y){vector<K>c(64);for(int i=0;i<64;i++)c[i]=1ull<<i;K x=0;   // x with sum x_i im[i] = y
  for(int i=0;i<64;i++){if(!im[i])continue;K lo=im[i]&-im[i];if(y&lo)y^=im[i],x^=c[i];for(int j=i+1;j<64;j++)if(im[j]&lo)im[j]^=im[i],c[j]^=c[i];}return y?0:x;}
static void fields(){
  for(int a=0;a<256;a++){for(int b=0;b<256;b++)if(em(a,b)==1)EINV[a]=b;K x=0,g=1;for(int i=0;i<8;i++,g=km(g,0x033ce8beddc8a656ull))if(a>>i&1)x^=g;IO[a]=x;for(int j=0;j<8;j++)ESQ[j][a]=efr(a,j);}
  for(int a=0;a<256;a++){u8 y=a,v=y;for(int i=1;i<5;i++)v^=y<<i|y>>(8-i);LINV[v]=y;SB[EINV[a]]=v^0x63;}
  vector<K>im(64);for(int i=0;i<64;i++)im[i]=km(1ull<<i,1ull<<i)^1ull<<i;CB[0]=1;for(int i=1;i<16;i++)CB[i]=solve(im,CB[i-1])&~1ull;W=CB[8];
  std::map<K,u8>back;for(int a=0;a<256;a++)back[IO[a]]=a;                 // dual basis: Tr_{K/E}(DUAL[j] X^i) = [i = j]
  for(int b=0;b<64;b++){im[b]=0;for(int i=0;i<8;i++){K x=km(1ull<<b,1ull<<i),t=0;for(int k=0;k<8;k++,x=kfr(x,8))t^=x;im[b]|=(K)back[t]<<8*i;}}
  for(int j=0;j<8;j++){DUAL[j]=solve(im,1ull<<8*j);D1[j]=km(W,IO[LC[j]]);D2[j]=IO[efr(LC[(j+1)%8],7)]^km(W,IO[efr(LC[(j+7)%8],1)]);}
  for(int s=0;s<6;s++)for(int i=0;i<128;i++){L e=i<64?L{1ull<<i,0}:L{0,1ull<<(i-64)};e=fr(e,128-(1<<s));int b=1<<i%8;for(int v=b;v<2*b;v++)RT[s][i/8][v]=RT[s][i/8][v-b]+e;}}
// ---------- hash: one BLAKE3 compression = keyed BLAKE3 of 64 bytes, output read at offset 64 a (32 bytes; 64 with hi) ----------
struct D{K w[4];bool operator==(const D&o)const{return!memcmp(w,o.w,32);}};
enum{T_GID,T_KEY,T_SID,T_KC,T_RND,T_LEAF,T_NODE,T_ROOT,T_ABS,T_COIN};
static u64 FMT=0;   // format number of the running (relation, set); 0 for KEY
static inline u64 adr(u64 tag,u64 e,u64 i,u64 f){return 14ull<<54|tag<<48|e<<40|i<<32|(tag==T_KEY?0:FMT)<<24|f;}
#if SUITE==1
static D h(u64 a,const D&key,const K*blk,K*hi=0){static const u8 PM[16]={2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};nH++;
  u32 v[16]={0,0,0,0,0,0,0,0,0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,(u32)a,(u32)(a>>32),64,27},m[16],t[16];memcpy(v,key.w,32);memcpy(m,blk,64);
  auto ro=[](u32 x,int n){return x>>n|x<<(32-n);};
  auto G=[&](int a,int b,int c,int d,u32 x,u32 y){v[a]+=v[b]+x;v[d]=ro(v[d]^v[a],16);v[c]+=v[d];v[b]=ro(v[b]^v[c],12);v[a]+=v[b]+y;v[d]=ro(v[d]^v[a],8);v[c]+=v[d];v[b]=ro(v[b]^v[c],7);};
  #pragma GCC unroll 7
  for(int r=0;r<7;r++){G(0,4,8,12,m[0],m[1]);G(1,5,9,13,m[2],m[3]);G(2,6,10,14,m[4],m[5]);G(3,7,11,15,m[6],m[7]);G(0,5,10,15,m[8],m[9]);G(1,6,11,12,m[10],m[11]);G(2,7,8,13,m[12],m[13]);G(3,4,9,14,m[14],m[15]);
    #pragma GCC unroll 16
    for(int i=0;i<16;i++)t[i]=m[PM[i]];
    memcpy(m,t,64);}
  for(int i=0;i<8;i++)v[i]^=v[i+8];D o;memcpy(o.w,v,32);if(hi){memcpy(hi,v+8,32);for(int i=0;i<4;i++)hi[i]^=key.w[i];}return o;}
static void xof(u64 a,const D&key,const K*blk,K*o,int n){for(int q=0;q<n;q+=8){K t[8];D x=h(a++,key,blk,t+4);memcpy(t,x.w,32);memcpy(o+q,t,8*std::min(8,n-q));}}
static D ch(int tag,int e,u32 f,D st,const K*w,int n){for(int i=0;8*i<n;i++){K b[8]={0};memcpy(b,w+8*i,8*std::min(8,n-8*i));st=h(adr(tag,e,i,f),st,b);}return st;}
#else   // one hash call on (key zero-padded to a block) | address | data; nH counts blocks, a repeated key block once
#include <openssl/sha.h>
enum{BL=64};using St=SHA256_CTX;static void blk(St&S,const u8*p){nH++;SHA256_Update(&S,p,64);}static St ini(){St S;SHA256_Init(&S);return S;}
static void fin(St S,const u8*p,int n,u8*o,int m){nH+=n>55?2:1;u8 t[32];SHA256_Update(&S,p,n);SHA256_Final(t,&S);memcpy(o,t,m);}
struct Hs{St S;Bytes r;Hs(u64 a,const D&key,const void*p,int n){static D lk;static St ls;static bool on=0;if(!on||!(lk==key)){u8 b[BL]={0};memcpy(b,&key,32);ls=ini();blk(ls,b);lk=key;on=1;}S=ls;
    r.resize(8+n);memcpy(&r[0],&a,8);memcpy(&r[8],p,n);size_t q=0;for(;q+BL<=r.size();q+=BL)blk(S,&r[q]);r.erase(r.begin(),r.begin()+q);}
  void out(const void*x,int n,void*o,int m){St t=S;Bytes b=r;b.insert(b.end(),(u8*)x,(u8*)x+n);size_t q=0;if(b.size()>=BL)blk(t,&b[0]),q=BL;fin(t,b.data()+q,b.size()-q,(u8*)o,m);}};
static D ch(int tag,int e,u32 f,const D&st,const K*w,int n){D o{};Hs(adr(tag,e,0,f),st,w,8*n).out(0,0,&o,32);return o;}
static D h(u64 a,const D&key,const K*b){D o{};Hs(a,key,b,64).out(0,0,&o,32);return o;}
static void xof(u64 a,const D&key,const K*b,K*o,int n,int len=64){for(int q=0;q<n;q+=4)Hs(a++,key,b,len).out(0,0,o+q,8*std::min(4,n-q));}
#endif
static D cat(int tag,int e,u32 f,const D&sid,const D*c,int n=2){return ch(tag,e,f,sid,c->w,4*n);}
enum{T_NU=12,T_SEAL=15};static D SK,SB_[2];   // seal: kk = (k_0, k_1, T_0..T_4) in L, fresh a row; tape key and block of the running signature
static D seal(int p,D x,const L*kk,const K*s){if(!SEAL)return x;for(int i=0;i<2;i++){L y=kk[i];for(int j=0;j<4;j++)y+=kk[2+i+j]*L{s[2*j],s[2*j+1]};x.w[2*i]^=y.a;x.w[2*i+1]^=y.b;}return h(adr(T_SEAL,0,0,p),x,s);}
static void salt(int p,K*s){if(SEAL)xof(adr(T_RND,255,0,p),SK,SB_[0].w,s,8);}
// ---------- relation ----------
struct Term{int var;u8 c;}; using Form=vector<Term>;     // var < nw: wire byte; nw + i: public byte i; nw + npub: the constant 1
struct Rel{u64 id;int ng,nw,npub,nsec;vector<Form>x,lin;  // ng gates (input x[u], wire u = S(x)+63)
  int pg=-1;Form pb;   // optional product gate: x[pg] * pb = 0 (wire pg unused)
  int ncl=0,nmu=0;vector<int>cl,mu;   // lin: groups of 16 forms; claim c: sum over groups with cl = c of mu * pack16(group) = 0; mu = 1 (-1) or the public element mu[.]
  vector<int>order,secwire;vector<Form>x0,out;vector<int>outpub; // witness recipe over (wires, publics, 1, secrets)
  bool wit(const u8*sec,u8*pub,u8*v,bool fill)const;};
struct Par{int fmt,N,ht,k,l,eta,g1,g,cap,nz,plain=0;int hb,kap,d,T,nt,gt,kr,lr,rows,nr,npad,nl,len,w0;vector<int>pc,ps,wc;   // pad q sits in cells pc[q], pc[q]+ps[q]
  void init(const Rel&R){for(hb=0;1<<hb<N;)hb++;for(kap=0;1<<kap<k;)kap++;d=k+l-1;T=(R.ng+(4<<nz)-1)/(4<<nz);for(nt=0;1<<nt<T;)nt++;for(gt=0;1<<gt<nz+nt;)gt++;
    int ww=R.nw/8;kr=(ww+k-1)/k;npad=T+9+2*nz;int hz=(kr*k-ww)/2;lr=std::max(2,(npad-hz+2+k-1)/k);rows=kr+2*lr+2;nr=rows+2+eta;nl=R.ncl;w0=(2*lr+2)*k;   // w0 = cell of wire word 0
    for(int r=0;r<lr;r++)for(int j=r<2;j<k;j++)pc.push_back(2*r*k+j),ps.push_back(k);
    for(int q=0;q<hz;q++)pc.push_back(w0+ww+2*q),ps.push_back(1);
    for(int s=0;s<ww;s++)wc.push_back(w0+s);
    len=32+8*eta*(d+1)+16*(npad+1+2*kap+d)+(plain?16:(g1?3:0)+7+nz+kap)+8*rows*l+32*cap+SEAL*(112+64*l);}
  D gid(const Rel&R,const D&net)const{FMT=fmt;K b[8]={SUITE,R.id,(K)N|(K)k<<16|(K)l<<32|(K)eta<<48,(K)g1|(K)g<<16|(K)cap<<32|(K)nz<<48,(K)ht,(K)plain,SEAL<<1};return h(adr(T_GID,0,0,0),net,b);}};
static u8 ev(const Form&f,const u8*val){u8 r=0;for(auto t:f)r^=em(t.c,val[t.var]);return r;}
inline bool Rel::wit(const u8*sec,u8*pub,u8*v,bool fill)const{Bytes a(nw+npub+1+nsec,0);memcpy(&a[nw],pub,npub);a[nw+npub]=1;memcpy(&a[nw+npub+1],sec,nsec);
  for(int i=0;i<nsec;i++)if(secwire[i]>=0)a[secwire[i]]=sec[i];
  for(int u:order)a[u]=SB[ev(x0[u],&a[0])]^0x63;
  bool ok=1;for(size_t i=0;i<out.size();i++){u8 y=ev(out[i],&a[0]);if(fill)pub[outpub[i]]=y;ok&=pub[outpub[i]]==y;}memcpy(v,&a[0],nw);return ok;}
// ---------- transcript ----------
static FILE*LOG=0;static bool FIX=0;static int RHO=-1;   // FIX, RHO: rank tests only (coins independent of the messages)
static void lg(const char*n,const void*p,size_t len){if(!LOG)return;fprintf(LOG,",\n  \"%s\": \"",n);for(size_t i=0;i<len;i++)fprintf(LOG,"%02x",((u8*)p)[i]);fputc('"',LOG);}
struct Tr{D st;Bytes*out=0;const u8*p=0,*end=0;bool bad=0,plain=0;int e=0;
  void io(void*x,size_t n){if(out)out->insert(out->end(),(u8*)x,(u8*)x+n);else if(p+n>end)bad=1,memset(x,0,n);else memcpy(x,p,n),p+=n;}
  // one round: n message words (sent unless known), a nonce of nb bytes, g ground bits, nc coin words, an extra predicate on the first coin words
  template<class F>void round(void*msg,int n,int nb,int g,void*coin,int nc,F good){if(plain)nb=g=0;if(e)io(msg,8*n);vector<K>w((n+8)/8*8,0);if(!FIX)memcpy(&w[0],msg,8*n);
#if SUITE>1
    Hs H(adr(T_COIN,e,0,0),st,&w[0],8*n);D o;K x=0;int nq=std::max(nc,6);vector<K>c(nq+5);
    auto tr=[&]{o=D{};H.out(&x,8,&o,32);if(o.w[3]&((1ull<<g)-1))return false;c[0]=o.w[0];c[1]=o.w[1];xof(adr(T_ABS,e,0,0),o,0,&c[2],nc-2,0);return(bool)good(&c[0]);};
    if(out){while(!tr())if(++x>>8*nb){bad=1;break;}io(&x,nb);}else{io(&x,nb);if(!tr())bad=1;}memcpy(coin,&c[0],8*nc);
#else
    int last=n/8;D s=ch(T_ABS,e,0,st,&w[0],8*last),o;K x=0,c0[6];auto tr=[&]{w[n]=x;o=h(adr(T_COIN,e,0,0),s,&w[8*last],c0+2);c0[0]=o.w[0];c0[1]=o.w[1];return!(o.w[3]&((1ull<<g)-1))&&good(c0);};
    if(out){while(!tr())if(++x>>8*nb){bad=1;break;}io(&x,nb);}else{io(&x,nb);if(!tr())bad=1;}
    memcpy(coin,c0,8*std::min(nc,6));xof(adr(T_COIN,e,0,1),s,&w[8*last],(K*)coin+6,nc-6);
#endif
    st=o;if(LOG){char b[32];sprintf(b,"msg%d",e);lg(b,msg,8*n);sprintf(b,"nonce%d",e);lg(b,&x,nb);sprintf(b,"st%d",e);lg(b,&st,32);sprintf(b,"coin%d",e);lg(b,coin,8*nc);}e++;}
  void round(void*m,int n,int nb,int g,void*c,int nc){round(m,n,nb,g,c,nc,[](const K*){return true;});}};
static vector<L>eqt(const L*c,int n,vector<L>e={L1}){for(int i=0;i<n;i++){size_t q=e.size();e.resize(2*q);for(size_t j=0;j<q;j++)e[q+j]=e[j]*c[i],e[j]+=e[q+j];}return e;}
static vector<L>lag(L r){L r2=r*r,r3=r2*r;vector<L>o(4);for(int i=0;i<4;i++)o[i]=r3+r2*pt(i)+r*km(pt(i),pt(i))+(i?L0:L1);return o;}
static int sibs(const Par&P,vector<int>J,vector<std::pair<int,int>>*o=0){std::sort(J.begin(),J.end());int n=0;
  for(int v=0;v<P.ht;v++){vector<int>x;for(size_t i=0;i<J.size();){int b=J[i]/2;for(int c=0;c<2;c++)if(i<J.size()&&J[i]==2*b+c)i++;else{n++;if(o)o->push_back({v,2*b+c});}x.push_back(b);}J=x;}
  for(int p=0;p<P.N>>P.ht;p++)if(!std::count(J.begin(),J.end(),p)){n++;if(o)o->push_back({P.ht,p});}return n;}
static bool pos(const Par&P,const K*o,vector<int>&J){J.clear();int f=64/(P.plain?P.ht:P.hb);if(P.plain){for(int i=0;i<P.l;i++)J.push_back(i<<P.ht|o[i/f]>>P.ht*(i%f)&((1<<P.ht)-1));return 1;}for(int i=0;i<P.l;i++){int x=o[i/f]>>P.hb*(i%f)&((1<<P.hb)-1);if(x>=P.N||std::count(J.begin(),J.end(),x))return 0;J.push_back(x);}return sibs(P,J)<=P.cap;}
// ---------- rounds 1 .. last, shared. c = coefficients [row][0..d] and v = wire bytes for the signer, null for the verifier ----------
struct Out{vector<K>G,R;vector<L>V,at;vector<int>J;};
static void core(const Rel&Rl,const Par&P,Tr&T,vector<K>m0,const u8*pub,const K*c,const u8*v,Out&O,const K*pubw=0,const L*mu=0){if(!pubw)pubw=&m0[4];T.plain=P.plain;
  int k=P.k,l=P.l,d=P.d,D1_=d+1,rows=P.rows,nc=rows+2,nz=P.nz,n=nz+P.nt,ng=Rl.ng,nw=Rl.nw,gs=4<<nz;
  auto cell=[&](int s){return c[s/k*D1_+l+s%k];};auto pad=[&](int q){return L{cell(P.pc[q]),cell(P.pc[q]+P.ps[q])};};auto M0=[&](int i){return L{c[rows*D1_+i],c[(rows+1)*D1_+i]};};
  int qa=0,qp=P.T,qz=P.T+6;vector<L>pw(P.npad),tau(n),cc(nz);L m[24],r;
  O.G.resize(nc+P.eta-1);T.round(&m0[0],m0.size(),P.g1?3:0,P.g1,&O.G[0],O.G.size());O.R.assign(P.eta*D1_,0);
  if(c)for(int e=0;e<P.eta;e++)for(int i=0;i<=d;i++){__m128i s=_mm_cvtsi64_si128(c[(nc+e)*D1_+i]);for(int r=0;r<nc;r++)s^=cl(O.G[e+r],c[r*D1_+i]);O.R[e*D1_+i]=red(s);}
  T.round(&O.R[0],O.R.size(),2,P.gt,&tau[0],2*n);
  Bytes xs(4<<n,0);vector<K>xa(4<<n,0),xb=xa,xc=xa;vector<L>A(1<<n),B=A,C=A;
  if(c){Bytes a(v,v+nw);a.insert(a.end(),pub,pub+Rl.npub);a.push_back(1);for(int u=0;u<ng;u++){u8 x=xs[u]=ev(Rl.x[u],&a[0]),y=LINV[v[u]];xa[u]=IO[x];xb[u]=IO[ESQ[7][y]]^km(W,IO[ESQ[1][y]]);xc[u]=IO[ESQ[7][x]]^km(W,IO[y]);if(u==Rl.pg)xb[u]=IO[ev(Rl.pb,&a[0])],xc[u]=0;}
    auto E=eqt(&tau[0],n);for(int i=0;i<3;i++)m[i]=pad(qz+i);
    for(int p=0;p<ng/4;p++){K x[4]={0},y[4]={0};for(int j=0;j<4;j++){K o=pt(j),o2=km(o,o),s=xa[4*p+j],t=xb[4*p+j];x[3]^=s;x[2]^=km(s,o);x[1]^=km(s,o2);y[3]^=t;y[2]^=km(t,o);y[1]^=km(t,o2);}
      m[2]+=E[p]*km(x[3],y[3]);m[1]+=E[p]*(km(x[3],y[2])^km(x[2],y[3]));m[0]+=E[p]*(km(x[3],y[1])^km(x[2],y[2])^km(x[1],y[3]));}}
  T.round(m,6,2,3,&r,2);pw[qz]=fr(r,2)+r;pw[qz+1]=pw[qz]*r;pw[qz+2]=pw[qz+1]*r;L S=pw[qz]*m[0]+pw[qz+1]*m[1]+pw[qz+2]*m[2];auto Lh=lag(r);
  if(c)for(int p=0;p<1<<n;p++){A[p]=B[p]=C[p]=L0;for(int j=0;j<4;j++)A[p]+=Lh[j]*xa[4*p+j],B[p]+=Lh[j]*xb[4*p+j],C[p]+=Lh[j]*xc[4*p+j];}
  for(int i=0;i<nz;i++){int q=1<<(n-1-i),z=qz+3+2*i;
    if(c){auto E=eqt(&tau[i+1],n-1-i);L s1=L0,s2=L0;for(int j=0;j<q;j++){s2+=E[j]*((A[2*j]+A[2*j+1])*(B[2*j]+B[2*j+1]));s1+=E[j]*(A[2*j]*B[2*j]+A[2*j+1]*B[2*j+1]+C[2*j]+C[2*j+1]);}m[0]=s1+s2+pad(z);m[1]=s2+pad(z+1);}
    T.round(m,4,1,1,&cc[i],2);pw[z]=tau[i]+cc[i];pw[z+1]=tau[i]+cc[i]*cc[i];S+=pw[z]*m[0]+pw[z+1]*m[1];
    if(c)for(int j=0;j<q;j++)for(auto*X:{&A,&B,&C})(*X)[j]=(*X)[2*j]+cc[i]*((*X)[2*j]+(*X)[2*j+1]);}
  if(c){m[0]=L0;for(int s=0;s<6;s++)m[0]+=fr(pad(qp+s),1<<s);for(int j=0;j<k;j++)m[0]+=L{cell(P.w0-2*k+j),cell(P.w0-k+j)}*pt(j)+M0(l+j);lg("Pi",m,16);for(int t=0;t<P.T;t++)m[0]+=pad(qa+t)*B[t];}
  L chi;T.round(m,2,0,0,&chi,2);L y=m[0]+chi*S;lg("S",&S,16);lg("y_chi",&y,16);for(int q=qz;q<P.npad;q++)pw[q]=chi*pw[q];
  auto ce=eqt(&tau[nz],P.nt,{chi});vector<L>eps(P.T),nn(8*P.T),mx=ce,co(1+P.T+P.nl),la[8];la[0]=eqt(&cc[0],nz,Lh);L Tj[8],o;
  auto coef=[&]{for(int t=0;t<P.T;t++)for(int j=0;j<8;j++)nn[8*t+j]=(FIX?fr(chi,t+1):eps[t])*D2[j]+ce[t]*D1[j];};
  if(c){for(int t=0;t<P.T;t++)eps[t]=ce[t]*A[t]+pad(qa+t);coef();for(int j=1;j<8;j++)Tj[j]=L0;
    for(int t=0;t<P.T;t++){L U[8]={},sx=L0;for(int u=t*gs;u<std::min(ng,t*gs+gs);u++){L w=u==Rl.pg?L0:la[0][u%gs];for(int i=0;i<8;i++)if(v[u]>>i&1)U[i]+=w;sx+=w*IO[ESQ[7][xs[u]]];}
      for(int j=1;j<8;j++){L s=L0;for(int i=0;i<8;i++)s+=U[i]*IO[ESQ[j][1<<i]];Tj[j]+=nn[8*t+j]*s;}Tj[7]+=ce[t]*sx;}}
  for(int s=0;s<3;s++){int b=1<<s;if(c){o=pad(qp+s);for(int j=b;j<8;j+=2*b)o+=Tj[j]=rt(Tj[j],s);}
    if(s)T.round(&o,2,0,0,&co[0],s<2?2:2*co.size());else{if(c)std::copy(eps.begin(),eps.end(),m),m[P.T]=o;T.round(m,2*P.T+2,0,0,&co[0],2);if(!c)eps.assign(m,m+P.T),o=m[P.T],coef();}
    L de=pw[qp+s]=co[0];y+=fr(o,b)+de*o;if(c)for(int j=3*b;j<8;j+=2*b)Tj[j-b]+=de*Tj[j];
    for(int t=0;t<P.T;t++){for(int j=0;j<8;j++)if(j&b)nn[8*t+j]=de*rt(nn[8*t+j],s);mx[t]=de*rt(mx[t],s);}}
  for(int j=1;j<8;j++){la[j]=la[j-1];for(auto&x:la[j])x=rt(x,0);}        // phi^-j(lambda)
  int np=Rl.npub/8,pr=np/k+1,nb=nw+Rl.npub+8;vector<K>pw_(pr*k,0);std::copy(pubw,pubw+np,pw_.begin());pw_[np]=1;   // public rows
  vector<L>g(nb,L0);auto add=[&](const Form&f,L w){L w2=w*IO[2];for(auto t:f)g[t.var]+=t.c==1?w:t.c==2?w2:t.c==3?w+w2:w*IO[t.c];};
  for(int t=0;t<P.T;t++){pw[qa+t]=co[1+t];y+=co[1+t]*eps[t];L te=co[1+t]*ce[t];
    for(int u=t*gs;u<std::min(ng,t*gs+gs);u++){if(u==Rl.pg){add(Rl.x[u],te*la[0][u%gs]);add(Rl.pb,(FIX?fr(chi,t+1):eps[t])*la[0][u%gs]);continue;}for(int j=0;j<8;j++)g[u]+=nn[8*t+j]*la[j][u%gs];add(Rl.x[u],te*la[0][u%gs]+mx[t]*la[7][u%gs]);}}
  for(size_t i=0;i<Rl.lin.size();i++){int q=Rl.mu[i/16];add(Rl.lin[i],co[1+P.T+Rl.cl[i/16]]*(q<0?L1:mu[q])*(i&8?L{0,1ull<<i%8}:L{1ull<<i%8,0}));}
  lg("y_bytes",&y,16);lg("g_first16",&g[0],256);
  vector<K>tr[3];if(c){tr[2].resize(nb);for(int u=0;u<nb;u++)tr[2][u]=km(DUAL[u%8],u<nw?cell(P.wc[u/8]):pw_[(u-nw)/8]);for(int s=1;s>=0;s--){tr[s]=tr[s+1];for(auto&x:tr[s])x^=s?rt(L{x,0},5).a:rt(L{x,0},4).a;}}
  for(int s=3;s<6;s++){vector<L>f(nb);for(int u=0;u<nb;u++)f[u]=rt(g[u],s);if(c){o=pad(qp+s);for(int u=0;u<nb;u++)o+=f[u]*tr[s-3][u];}
    T.round(&o,2,0,0,&pw[qp+s],2);y+=fr(o,1<<s)+pw[qp+s]*o;for(int u=0;u<nb;u++)g[u]+=pw[qp+s]*f[u];}
  vector<L>a((rows+1+pr)*k,L0),t;for(int u=0;u<nb;u++)a[u<nw?P.wc[u/8]:(rows+1)*k+(u-nw)/8]+=g[u]*DUAL[u%8];for(int q=0;q<P.npad;q++)a[P.pc[q]]=pw[q],a[P.pc[q]+P.ps[q]]=pw[q]*LZ;
  for(int j=0;j<k;j++)a[P.w0-2*k+j]={pt(j),0},a[P.w0-k+j]={0,pt(j)},a[rows*k+j]=L1;lg("y_cells",&y,16);lg("a_cells",&a[0],16*a.size());
  if(c){for(int s=0;s<rows*k;s++)t.push_back({cell(s),0});for(int j=0;j<k;j++)t.push_back(M0(l+j));for(K x:pw_)t.push_back({x,0});}
  vector<L>rho(P.kap);for(int s=0;s<P.kap;s++){size_t q=a.size()/2;if(c){m[0]=m[1]=L0;for(size_t j=0;j<q;j++)m[0]+=a[2*j]*t[2*j],m[1]+=(a[2*j]+a[2*j+1])*(t[2*j]+t[2*j+1]);}
    T.round(m,4,1,1,&rho[s],2,[&](const K*o){return P.plain||o[0]||o[1];});if(RHO>=0)rho[s]={pt(RHO>>2*s&3),0};L x=rho[s];y=m[0]+x*(y+m[1]+x*m[1]);
    for(size_t j=0;j<q;j++){a[j]=a[2*j]+x*(a[2*j]+a[2*j+1]);if(c)t[j]=t[2*j]+x*(t[2*j]+t[2*j+1]);}a.resize(q);}
  O.V.resize(d+P.plain);if(c)for(int i=0;i<d+P.plain;i++){O.V[i]=M0(i);for(int r=0;r<rows;r++)O.V[i]+=a[r]*c[r*D1_+i];}
  T.round(&O.V[0],2*O.V.size(),3,P.g,m,6,[&](const K*o){return pos(P,o,O.J);});
  if(!c||LOG){auto E=eqt(&rho[0],P.kap);for(int i=0;i<=np;i++)y+=a[rows+1+i/k]*E[i%k]*pw_[i];lg("y_final",&y,16);for(int j=0;j+1<k;j++)y+=E[j]*O.V[l+j];if(P.plain)T.bad|=!(y==E[k-1]*O.V[d]);else O.V.push_back(y*linv(E[k-1]));lg("a_rows",&a[0],16*rows);lg("V_top",&O.V[d],16);lg("J_u32",&O.J[0],4*l);}O.at=a;}
// claims: the value of each linear claim from wire bytes and unpacked public bytes
// stmt (below): pub is packed public words. Round 0 message = (gid, hs, m); hs = (pub, mu)
static vector<L>claims(const Rel&R,const u8*v,const u8*pub,const L*mu){Bytes a(v,v+R.nw);a.insert(a.end(),pub,pub+R.npub);a.push_back(1);vector<L>o(R.ncl,L0);
  for(size_t q=0;q<R.cl.size();q++){u8 b[16];for(int i=0;i<16;i++)b[i]=ev(R.lin[16*q+i],&a[0]);L x{pack(b),pack(b+8)};o[R.cl[q]]+=R.mu[q]<0?x:mu[R.mu[q]]*x;}return o;}
static void unpack(K t,u8*b){for(int j=0;j<8;j++){K x=km(DUAL[j],t),s=0;for(int i=0;i<8;i++,x=kfr(x,8))s^=x;b[j]=std::find(IO,IO+256,s)-IO;}}
static vector<K>stmt(const Rel&R,const D&gid,const K*pub,const u8*m,D&sid,const L*mu=0){vector<K>w(pub,pub+R.npub/8);w.insert(w.end(),(const K*)mu,(const K*)(mu+R.nmu));w.resize(w.size()+4);memcpy(&w[w.size()-4],m,32);sid=ch(T_SID,0,0,gid,&w[0],w.size());w.insert(w.begin(),gid.w,gid.w+4);return w;}
static vector<K>basis(const Par&P,int p){vector<K>x{1};for(int b=0;1<<b<=P.d;b++)for(int i=0;i<1<<b&&i+(1<<b)<=P.d;i++)x.push_back(km(x[i],pt(p>>b)));return x;}   // X_i(x_p)
static K dotK(const K*a,const K*b,int n){__m128i z=_mm_setzero_si128();for(int i=0;i<n;i++)z^=cl(a[i],b[i]);return red(z);}
static void column(const Par&P,const K*c,int p,int n,K*o){auto x=basis(P,p);for(int r=0;r<n;r++)o[r]=dotK(c+r*(P.d+1),&x[0],P.d+1);}
// prove with given coefficients (wire cells are overwritten here)
static bool prove(const Rel&R,const Par&P,vector<K>m0,const D&sid,const u8*pub,const u8*v,vector<K>&c,Bytes&sig,Out*OO=0,const K*pubw=0,const L*mu=0){int D1_=P.d+1,nr=P.nr,lgn=0;while(1<<lgn<D1_)lgn++;int n2=1<<lgn;
  for(int s=0;s<R.nw/8;s++)c[P.wc[s]/P.k*D1_+P.l+P.wc[s]%P.k]=pack(v+8*s);lg("coef",&c[0],8*c.size());vector<vector<D>>tr(P.ht+1);Tr T;T.st=sid;L kk[7];K sp[8];if(SEAL)xof(adr(T_RND,254,0,0),SK,SB_[0].w,&kk[0].a,14),m0.insert(m0.end(),&kk[0].a,&kk[0].a+14);
  if(!FIX){vector<K>nv(n2*nr,0),w;for(int r=0;r<nr;r++)for(int i=0;i<D1_;i++)nv[i*nr+r]=c[r*D1_+i];   // additive FFT, one coset at a time
    tr[0].resize(P.N);for(int cs=0;cs*n2<P.N;cs++){w=nv;for(int i=lgn-1;i>=0;i--)for(int j=0;j<n2>>(i+1);j++){K tw=pt((cs<<(lgn-i))+2*j),*x=&w[(j<<(i+1))*nr],*y=x+(nr<<i);for(int e=0;e<nr<<i;e++)x[e]^=km(tw,y[e]),y[e]^=x[e];}
      for(int e=0;e<n2&&cs*n2+e<P.N;e++)salt(cs*n2+e,sp),tr[0][cs*n2+e]=seal(cs*n2+e,ch(T_LEAF,0,cs*n2+e,sid,&w[e*nr],nr),kk,sp);}
    for(int s=1;s<=P.ht;s++)for(int p=0;p<P.N>>s;p++)tr[s].push_back(cat(T_NODE,s,p,sid,&tr[s-1][2*p]));
    T.st=cat(T_ROOT,0,0,sid,&tr[P.ht][0],tr[P.ht].size());lg("leaf0",&tr[0][0],32);lg("leaf_last",&tr[0][P.N-1],32);lg("tops",&tr[P.ht][0],32*tr[P.ht].size());}
  sig.clear();T.out=&sig;T.io(&T.st,32);T.io(kk,112*SEAL);Out O;core(R,P,T,m0,pub,&c[0],v,O,pubw,mu);if(T.bad)return 0;
  vector<K>col(nr);for(int p:O.J)column(P,&c[0],p,P.rows,&col[0]),T.io(&col[0],8*P.rows),salt(p,sp),T.io(sp,64*SEAL);
  if(!FIX){vector<std::pair<int,int>>sb;sibs(P,O.J,&sb);for(auto s:sb)T.io(&tr[s.first][s.second],32);sig.resize(P.len,0);}if(OO)*OO=O;return 1;}
// pub: public bytes (unpacked); the signer recomputes its outputs and refuses a mismatch
static bool sign(const Rel&R,const Par&P,const D&gid,const D&bid,const D&zc,const u8*sec,const u8*pub,const u8*m,const D&req,const D&noise,Bytes&sig,const L*mu=0){
  FMT=P.fmt;Bytes v(R.nw),pb(pub,pub+R.npub);if(!R.wit(sec,&pb[0],&v[0],0))return 0;for(L x:claims(R,&v[0],pub,mu))if(!(x==L0))return 0;vector<K>pw(R.npub/8),w(bid.w,bid.w+4);for(size_t i=0;i<pw.size();i++)pw[i]=pack(pub+8*i);D sid;auto m0=stmt(R,gid,&pw[0],m,sid,mu);
  w.insert(w.end(),m0.begin(),m0.end());w.insert(w.end(),req.w,req.w+4);w.insert(w.end(),noise.w,noise.w+4);w.insert(w.end(),(const K*)sec,(const K*)(sec+R.nsec));D kc=ch(T_KC,0,0,zc,&w[0],w.size());
  lg("gid",&gid,32);lg("sid",&sid,32);lg("kc",&kc,32);lg("wires",&v[0],R.nw);
  vector<K>c(P.nr*(P.d+1));D z[2]={kc,sid};SK=zc;SB_[0]=kc;SB_[1]=sid;for(int r=0;r<P.nr;r++)xof(adr(T_RND,r,0,0),zc,z[0].w,&c[r*(P.d+1)],P.d+1);
  return prove(R,P,m0,sid,pub,&v[0],c,sig,0,&pw[0],mu);}
static bool verify(const Rel&R,const Par&P,const D&gid,const K*pub,const u8*m,const Bytes&sig,const L*mu=0){FMT=P.fmt;if((int)sig.size()!=P.len)return 0;
  D sid,root{};auto m0=stmt(R,gid,pub,m,sid,mu);Tr T;T.p=&sig[0];T.end=T.p+sig.size();T.io(&root,32);L kk[7];K sp[8];T.io(kk,112*SEAL);m0.insert(m0.end(),&kk[0].a,&kk[0].a+14*SEAL);T.st=root;Out O;core(R,P,T,m0,0,0,0,O,pub,mu);if(T.bad)return 0;
  int nc=P.rows+2;vector<K>w(P.nr);vector<std::pair<int,D>>cur,nx;
  for(int p:O.J){T.io(&w[0],8*P.rows);T.io(sp,64*SEAL);auto x=basis(P,p);L s=L0;for(int i=0;i<=P.d;i++)s+=O.V[i]*x[i];for(int r=0;r<P.rows;r++)s+=O.at[r]*w[r];w[P.rows]=s.a;w[P.rows+1]=s.b;
    for(int e=0;e<P.eta;e++)w[nc+e]=dotK(&O.R[e*(P.d+1)],&x[0],P.d+1)^dotK(&O.G[e],&w[0],nc);cur.push_back({p,seal(p,ch(T_LEAF,0,p,sid,&w[0],P.nr),kk,sp)});}
  std::sort(cur.begin(),cur.end(),[](auto&a,auto&b){return a.first<b.first;});
  for(int s=0;s<P.ht;s++,cur=nx){nx.clear();for(size_t i=0;i<cur.size();){int b=cur[i].first/2;D c[2]={};for(int q=0;q<2;q++)if(i<cur.size()&&cur[i].first==2*b+q)c[q]=cur[i++].second;else T.io(&c[q],32);nx.push_back({b,cat(T_NODE,s+1,b,sid,c)});}}
  vector<D>top(P.N>>P.ht,D{});size_t q=0;for(int p=0;p<(int)top.size();p++)if(q<cur.size()&&cur[q].first==p)top[p]=cur[q++].second;else T.io(&top[p],32);
  while(T.p<T.end)if(*T.p++)return 0;return!T.bad&&cat(T_ROOT,0,0,sid,&top[0],top.size())==root;}
