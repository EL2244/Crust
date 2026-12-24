// Reference signer and verifier (second form: 16-bit symbols, residue tail, calls of suite P). Not constant time (tables are indexed by secrets).
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <algorithm>
#include <immintrin.h>
using u8=uint8_t; using u32=uint32_t; using u64=uint64_t; using u16=uint16_t; using K=u64; using std::vector; using Bytes=vector<u8>;
// ---------- fields ----------
static u64 nK=0,nH=0;                                   // counters: K products, hash compressions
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
static L RT[7][16][256];                                                   // phi^(-2^s) by byte tables
static inline L rt(L x,int s){L r=L0;const u8*p=(const u8*)&x;for(int i=0;i<16;i++)r+=RT[s][i][p[i]];return r;}
static L linv(L x){L c{x.a^x.b,x.b};return c*kinv((c*x).a);}
static u8 em(u8 a,u8 b){u8 r=0;for(;b;b>>=1,a=a<<1^(a>>7?27:0))if(b&1)r^=a;return r;}
static u8 efr(u8 a,int j){while(j--)a=em(a,a);return a;}
static u8 EINV[256],SB[256],LINV[256],ESQ[8][256]; static K IO[256],CB[33],DUAL[8],W,D1[8],D2[8];
static const u8 LC[8]={0x05,0xfe,0x7f,0x5a,0x78,0x59,0xdb,0x6e};           // Lin^-1(v) = sum LC[j] v^(2^j)
static K pt(u32 p){K x=0;for(int i=0;p>>i;i++)if(p>>i&1)x^=CB[i];return x;}
static K pack(const u8*b){K t=0;for(int j=0;j<8;j++)t^=km(IO[b[j]],1ull<<j);return t;}
static K solve(vector<K>im,K y){vector<K>c(64);for(int i=0;i<64;i++)c[i]=1ull<<i;K x=0;   // x with sum x_i im[i] = y
  for(int i=0;i<64;i++){if(!im[i])continue;K lo=im[i]&-im[i];if(y&lo)y^=im[i],x^=c[i];for(int j=i+1;j<64;j++)if(im[j]&lo)im[j]^=im[i],c[j]^=c[i];}return y?0:x;}
// symbols: bit i stands for the product of be_(2^b) over the set bits b of i; L has the basis LA[t] = be_16^t0 be_32^t1 Z^t2 over them
static K SKT[2][256];static u16 SE[1<<18],PS[16];static u32 SL[1<<16];static L LA[8],CO[16][256],DU[16];
static inline K sk(u16 x){return SKT[0][x&255]^SKT[1][x>>8];}static inline u16 sm(u16 a,u16 b){return SE[SL[a]+SL[b]];}static u16 sinv(u16 a){return SE[65535-SL[a]];}
static inline void co(L x,u16*o){L r=L0;const u8*p=(const u8*)&x;for(int i=0;i<16;i++)r+=CO[i][p[i]];memcpy(o,&r,16);}
static inline L unco(const u16*p,int st){L r=L0;for(int t=0;t<8;t++)r+=LA[t]*sk(p[t*st]);return r;}
// polynomials p[i][c], i < q (4 | q), c < n, as words: coefficient-major, four symbols a word on LA[0..3]
static void tow(const u16*p,int q,int n,K*w){for(int x=0;x<q*n;x+=4){K t=0;for(int i=0;i<4;i++)t^=km(LA[i].a,sk(p[(x%q+i)*n+x/q]));w[x/4]=t;}}
static void frw(const K*w,int q,int n,u16*p){for(int x=0;x<q*n;x+=4){u16 t[8];co({w[x/4],0},t);for(int i=0;i<4;i++)p[(x%q+i)*n+x/q]=t[i];}}
static u16 ps(u32 p){u16 x=0;for(int i=0;p>>i;i++)if(p>>i&1)x^=PS[i];return x;}
static void symbols(){K b[16];for(int i=0;i<16;i++){b[i]=1;for(int j=0;j<4;j++)if(i>>j&1)b[i]=km(b[i],CB[1<<j]);int q=1<<i%8;for(int v=q;v<2*q;v++)SKT[i/8][v]=SKT[i/8][v-q]^b[i];}
  for(int t=0;t<8;t++){K x=km(t&1?CB[16]:1,t&2?CB[32]:1);LA[t]=t&4?L{0,x}:L{x,0};}vector<K>im(64);for(int i=0;i<64;i++)im[i]=km(b[i%16],LA[i/16].a);
  for(int i=0;i<128;i++){K x=solve(im,1ull<<i%64);L e=i<64?L{x,0}:L{0,x};int q=1<<i%8;for(int v=q;v<2*q;v++)CO[i/8][v]=CO[i/8][v-q]+e;}
  u16 t[8];for(u32 g=256;;g++){u16 y=1;u32 n=0;do{SE[n]=SE[n+65535]=y;SL[y]=n++;co({km(sk(y),sk(g)),0},t);y=t[0];}while(y!=1);if(n==65535)break;}SL[0]=131070;
  for(int i=0;i<16;i++)co({CB[i],0},t),PS[i]=t[0],DU[i]=i<8?L{DUAL[i],DUAL[i]}:L{DUAL[i-8],0};}
using Mat=vector<vector<u16>>;
static Mat minv(Mat M){int n=M.size();for(int i=0;i<n;i++)M[i].resize(2*n,0),M[i][n+i]=1;for(int c=0;c<n;c++){int p=c;while(p<n&&!M[p][c])p++;if(p==n)abort();M[p].swap(M[c]);u16 v=sinv(M[c][c]);for(auto&x:M[c])x=sm(x,v);
    for(int r=0;r<n;r++)if(r!=c&&M[r][c]){u16 q=M[r][c];for(int j=0;j<2*n;j++)M[r][j]^=sm(q,M[c][j]);}}for(auto&r:M)r.erase(r.begin(),r.begin()+n);return M;}
static void app(const Mat&M,const L*x,u16*o){int n=M.size();u16 t[32];for(int a=0;a<n/8;a++)co(x[a],t+8*a);for(int r=0;r<n;r++)for(int j=0;j<n;j++)o[r]^=sm(M[r][j],t[j]);}   // o += M coords(x)
static inline void xr(u16&a,u16 b){a^=b;}static inline void xr(L&a,L b){a+=b;}
template<class V>static void mulN(int t,vector<V>y,V*o){for(int b=0;t>>b;b++)if(t>>b&1){vector<V>z(y.size()+(1<<b),V{});for(size_t i=0;i<y.size();i++){int u=i,w=b;for(;u>>w&1;u-=1<<w++)xr(z[u],y[i]);xr(z[u+(1<<w)],y[i]);}y=z;}for(size_t i=0;i<y.size();i++)xr(o[i],y[i]);}   // o += N_t y
static void fields(){
  for(int a=0;a<256;a++){for(int b=0;b<256;b++)if(em(a,b)==1)EINV[a]=b;K x=0,g=1;for(int i=0;i<8;i++,g=km(g,0x033ce8beddc8a656ull))if(a>>i&1)x^=g;IO[a]=x;for(int j=0;j<8;j++)ESQ[j][a]=efr(a,j);}
  for(int a=0;a<256;a++){u8 y=a,v=y;for(int i=1;i<5;i++)v^=y<<i|y>>(8-i);LINV[v]=y;SB[EINV[a]]=v^0x63;}
  vector<K>im(64);for(int i=0;i<64;i++)im[i]=km(1ull<<i,1ull<<i)^1ull<<i;CB[0]=1;for(int i=1;i<33;i++)CB[i]=solve(im,CB[i-1])&~1ull;W=CB[8];
  std::map<K,u8>back;for(int a=0;a<256;a++)back[IO[a]]=a;                 // dual basis: Tr_{K/E}(DUAL[j] X^i) = [i = j]
  for(int b=0;b<64;b++){im[b]=0;for(int i=0;i<8;i++){K x=km(1ull<<b,1ull<<i),t=0;for(int k=0;k<8;k++,x=kfr(x,8))t^=x;im[b]|=(K)back[t]<<8*i;}}
  for(int j=0;j<8;j++){DUAL[j]=solve(im,1ull<<8*j);D1[j]=km(W,IO[LC[j]]);D2[j]=IO[efr(LC[(j+1)%8],7)]^km(W,IO[efr(LC[(j+7)%8],1)]);}
  for(int s=0;s<7;s++)for(int i=0;i<128;i++){L e=i<64?L{1ull<<i,0}:L{0,1ull<<(i-64)};e=fr(e,128-(1<<s));int b=1<<i%8;for(int v=b;v<2*b;v++)RT[s][i/8][v]=RT[s][i/8][v-b]+e;}symbols();}
// ---------- hash: standard BLAKE3; inputs of at most 1,024 bytes, output read from block number a < 2^32; nH counts compressions ----------
#include "blake3.h"
struct D{K w[4];bool operator==(const D&o)const{return!memcmp(w,o.w,32);}};
enum{T_GID,T_LEAF,T_NODE,T_ROOT,T_ROUND,T_PIN,T_NU,T_SID,T_ABS,T_DER,T_REQ,T_PAD,T_WRD,T_KEY,T_TAPE,T_N};static int FMT=0;
struct Hw{blake3_hasher s;   // input = tag (32 bytes) | head (32 bytes) | data. nH leaves out block one: a constant, or counted once a role and signature
  Hw(int role,const void*p,size_t n,const D&head=D{}){static const char*nm[]={"gid","leaf","node","root","round","pin","nu","sid","abs","der","req","pad","wrd","key","tape"};static char tg[256][T_N][32];int f=role==T_KEY?0:FMT;char*t=tg[f][role];
    if(!*t)sprintf(t,"LS-AES P %d %s",f,nm[role]);u8 b[1024];memcpy(b,t,32);memcpy(b+32,&head,32);if(n>960)abort();memcpy(b+64,p,n);blake3_hasher_init(&s);blake3_hasher_update(&s,b,64+n);nH+=(n+63)/64-1+(role>=T_KEY);}
  void out(u64 a,void*o,size_t n){nH+=(n+63)/64;blake3_hasher_finalize_seek(&s,64*a,(u8*)o,n);}
  D dig(u64 a=0){D o;out(a,&o,32);return o;}};
static D tree(int role,u64 a,const D&sid,const void*w,int n){return Hw(role,w,8*n,sid).dig(a);}
static D leaf(int p,const D&sid,const K*w,int n){return tree(T_LEAF,p,sid,w,n);}
// ---------- relation ----------
struct Term{int var;u8 c;}; using Form=vector<Term>;     // var < nw: wire byte; nw + i: public byte i; nw + npub: the constant 1
struct Rel{u64 id;int ng,nw,npub,nsec;vector<Form>x,lin;  // ng gates (input x[u], wire u = S(x)+63)
  int ncl=0,nmu=0;vector<int>cl,mu;   // lin: groups of 16 forms; claim c: sum over groups with cl = c of mu * pack16(group) = 0; mu = 1 (-1) or the public element mu[.]
  vector<int>order,secwire;vector<Form>x0,out;vector<int>outpub; // witness recipe over (wires, publics, 1, secrets)
  bool wit(const u8*sec,u8*pub,u8*v,bool fill)const;};
struct Par{int fmt,N,ht,k,j,tb,r,eta,sh,l,g1,g,cap,nz;int hb,rs,m,e,d0,wl,d,D1,T,nt,gt,ne,npad,rows,n,nr,ng_,nl,rw,ww,len;L nz_[4][64],ev_[8][64];Mat I1,I2,I3;
  void init(const Rel&R){for(hb=0;1<<hb<N;)hb++;for(rs=1;rs<=r;)rs*=2;m=k/8;e=k/j-1;d0=k+l;d=d0+e-1+tb;wl=d0+e+1;D1=d+r+1;T=(R.ng+(4<<nz)-1)/(4<<nz);for(nt=0;1<<nt<T;)nt++;for(gt=0;1<<gt<nz+nt;)gt++;
    ne=R.nw/16;npad=T+10+2*nz;rows=(ne+npad+m-1)/m;n=rows+j;nr=n+eta;ng_=(nr+4*!!sh+31)/32;nl=R.ncl;
    rw=eta*D1/4;ww=j*wl/4;len=32+8*!!sh+2*eta*D1+16*(npad+1)+8*ww-16+(g1?3:0)+7+nz+2*rows*l+8*cap;
    for(int a=0;a<m;a++){L w{pt(2*a),1};nz_[a][0]=L1;for(int b=0;b<6;b++,w=w*w+w)for(int i=0;i<1<<b;i++)nz_[a][i+(1<<b)]=nz_[a][i]*w;}   // N_i(zeta_a), zeta_a = Z + om(2a), kappa_a = be_a
    for(int i=0;i<j;i++)for(int c=0;c<64;c++){ev_[i][c]=L0;for(int a=0;a<m;a++)ev_[i][c]+=nz_[a][(e+1)*i]*nz_[a][c]*CB[a];}
    Mat A(k,vector<u16>(k)),B=A,C(8,vector<u16>(8));u16 t[8];for(int i=0;i<k;i++)for(int a=0;a<m;a++){co(nz_[a][i],t);for(int q=0;q<8;q++)A[8*a+q][i]=t[q];co(nz_[a][i-i%(e+1)]*nz_[a][i%(e+1)]*CB[a],t);for(int q=0;q<8;q++)B[8*a+q][i]=t[q];}
    for(int i=0;i<8;i++){co(ev_[i%j][i/j],t);for(int q=0;q<8;q++)C[q][i]=t[q];}I1=minv(A);I2=minv(B);I3=minv(C);}
  D gid(const Rel&R,const D&net)const{FMT=fmt;K b[10]={net.w[0],net.w[1],net.w[2],net.w[3],7,R.id,(K)N|(K)k<<16|(K)l<<32|(K)eta<<48,(K)g1|(K)g<<16|(K)cap<<32|(K)nz<<48,(K)ht,(K)j|(K)tb<<16|(K)r<<32|(K)sh<<48};return Hw(T_GID,b,80).dig();}};
static u8 ev(const Form&f,const u8*val){u8 r=0;for(auto t:f)r^=em(t.c,val[t.var]);return r;}
inline bool Rel::wit(const u8*sec,u8*pub,u8*v,bool fill)const{Bytes a(nw+npub+1+nsec,0);memcpy(&a[nw],pub,npub);a[nw+npub]=1;memcpy(&a[nw+npub+1],sec,nsec);
  for(int i=0;i<nsec;i++)if(secwire[i]>=0)a[secwire[i]]=sec[i];
  for(int u:order)a[u]=SB[ev(x0[u],&a[0])]^0x63;
  bool ok=1;for(size_t i=0;i<out.size();i++){u8 y=ev(out[i],&a[0]);if(fill)pub[outpub[i]]=y;ok&=pub[outpub[i]]==y;}memcpy(v,&a[0],nw);return ok;}
// ---------- transcript ----------
static FILE*LOG=0;static bool FIX=0;static void(*HOOK)(vector<u16>&)=0;   // FIX, HOOK: rank tests only (coins independent of the messages)
static void lg(const char*n,const void*p,size_t len){if(!LOG)return;fprintf(LOG,",\n  \"%s\": \"",n);for(size_t i=0;i<len;i++)fprintf(LOG,"%02x",((u8*)p)[i]);fputc('"',LOG);}
struct Tr{D st;Bytes*out=0;const u8*p=0,*end=0;bool bad=0,known=1;int e=0;   // known: the caller moves the bytes of this message

  void io(void*x,size_t n){if(out)out->insert(out->end(),(u8*)x,(u8*)x+n);else if(p+n>end)bad=1,memset(x,0,n);else memcpy(x,p,n),p+=n;}
  // one round: n message words (sent unless known), a nonce of nb bytes, g ground bits, nc coin words, an extra predicate on the first coin words
  template<class F>void round(void*msg,int n,int nb,int g,void*coin,int nc,F good){if(!known)io(msg,8*n);known=0;vector<K>w(n+4,0);memcpy(&w[0],&st,32);if(!FIX)memcpy(&w[4],msg,8*n);
    int q=0;if(n>116){q=116;D a=Hw(T_ABS,&w[0],960).dig(e);memcpy(&w[q],&a,32);}
    Hw H(T_ROUND,&w[q],8*(n-q)+32);u64 a0=(u64)e<<26;D o;K x=0,t[8],c0[6];auto tr=[&]{H.out(a0+4*x,t,64);memcpy(&o,t,32);memcpy(c0,t,16);memcpy(c0+2,t+4,32);return!(t[3]&((1ull<<g)-1))&&good(c0);};
    if(out){while(!tr())if(++x>>8*nb){bad=1;memset(coin,0,8*nc);e++;return;}io(&x,nb);}else{io(&x,nb);if(!tr())bad=1;}
    memcpy(coin,c0,8*std::min(nc,6));for(int f=1;8*f-2<nc;f++)H.out(a0+4*x+f,(K*)coin+8*f-2,8*std::min(8,nc-8*f+2));
    st=o;if(LOG){char b[32];sprintf(b,"msg%d",e);lg(b,msg,8*n);sprintf(b,"nonce%d",e);lg(b,&x,nb);sprintf(b,"st%d",e);lg(b,&st,32);sprintf(b,"coin%d",e);lg(b,coin,8*nc);}e++;}
  void round(void*m,int n,int nb,int g,void*c,int nc){round(m,n,nb,g,c,nc,[](const K*){return true;});}};
static vector<L>eqt(const L*c,int n,vector<L>e={L1}){for(int i=0;i<n;i++){size_t q=e.size();e.resize(2*q);for(size_t j=0;j<q;j++)e[q+j]=e[j]*c[i],e[j]+=e[q+j];}return e;}
static vector<L>lag(L r){L r2=r*r,r3=r2*r;vector<L>o(4);for(int i=0;i<4;i++)o[i]=r3+r2*pt(i)+r*km(pt(i),pt(i))+(i?L0:L1);return o;}
static int sibs(const Par&P,vector<int>J,vector<std::pair<int,int>>*o=0){std::sort(J.begin(),J.end());int n=0;
  for(int v=0;v<P.ht;v++){vector<int>x;for(size_t i=0;i<J.size();i++){if(i+1<J.size()&&J[i+1]==(J[i]^1))i++;else{n+=4-(v<P.sh);if(o)o->push_back({v,J[i]^1});}x.push_back(J[i]>>1);}J=x;}
  for(int p=0;p<P.N>>P.ht;p++)if(!std::count(J.begin(),J.end(),p)){n+=4;if(o)o->push_back({P.ht,p});}return n;}
static bool pos(const Par&P,const K*o,vector<int>&J){J.clear();int f=64/P.hb;for(int i=0;i<P.l;i++){int x=o[i/f]>>P.hb*(i%f)&((1<<P.hb)-1);if(x>=P.N||std::count(J.begin(),J.end(),x))return 0;J.push_back(x);}return sibs(P,J)<=P.cap;}
// ---------- rounds 1 .. last, shared. c = coefficients [row][0..d] and v = wire bytes for the signer, null for the verifier ----------
struct Out{vector<K>R;vector<L>psi;vector<u16>G,Rs,W,a;vector<int>J;};
static void core(const Rel&Rl,const Par&P,Tr&T,vector<K>m0,const u8*pub,const u16*c,const L*el,const u8*v,Out&O,const K*pubw,const L*mu){
  int k=P.k,l=P.l,d=P.d,D1_=P.D1,rows=P.rows,nc=P.n,nz=P.nz,n=nz+P.nt,ng=Rl.ng,nw=Rl.nw,gs=4<<nz,r1=P.r+1,e1=P.e+1;auto pad=[&](int q){return el[P.ne+q];};
  int qa=0,qp=P.T,qz=P.T+7;vector<L>pw(P.npad),tau(n),cc(nz);L m[24],r;O.R.assign(P.rw,0);
  if(P.r){T.round(&m0[0],m0.size(),P.g1?3:0,P.g1,m,4*r1);O.psi.assign(nc*P.rs,L0);for(auto&x:O.psi)for(int t=0;t<r1;t++)x+=m[2*t],m[2*t]=m[2*t]*m[2*t+1];
    if(c){L*R=(L*)&O.R[0];for(int i=0;i<D1_;i++)R[i]=unco(c+nc*D1_+i,D1_);for(int t=0;t<r1;t++){vector<L>y(d+1,L0);for(int q=0;q<nc;q++)for(int i=0;i<=d;i++)y[i]+=O.psi[P.rs*q+t]*sk(c[q*D1_+i]);mulN(t,y,R);}}}
  else{O.G.resize(nc+P.eta+3);T.round(&m0[0],m0.size(),P.g1?3:0,P.g1,&O.G[0],(nc+P.eta+2)/4);O.Rs.resize(P.eta*D1_);
    if(c)for(int e=0;e<P.eta;e++)for(int i=0;i<=d;i++){u16 x=c[(nc+e)*D1_+i];for(int q=0;q<nc;q++)x^=sm(O.G[e+q],c[q*D1_+i]);O.Rs[e*D1_+i]=x;}if(c)tow(&O.Rs[0],P.eta,D1_,&O.R[0]);}
  T.round(&O.R[0],O.R.size(),2,P.gt,&tau[0],2*n);if(!P.r)frw(&O.R[0],P.eta,D1_,&O.Rs[0]);
  Bytes xs(4<<n,0);vector<K>xa(4<<n,0),xb=xa,xc=xa;vector<L>A(1<<n),B=A,C=A;
  if(c){Bytes a(v,v+nw);a.insert(a.end(),pub,pub+Rl.npub);a.push_back(1);for(int u=0;u<ng;u++){u8 x=xs[u]=ev(Rl.x[u],&a[0]),y=LINV[v[u]];xa[u]=IO[x];xb[u]=IO[ESQ[7][y]]^km(W,IO[ESQ[1][y]]);xc[u]=IO[ESQ[7][x]]^km(W,IO[y]);}
    auto E=eqt(&tau[0],n);for(int i=0;i<3;i++)m[i]=pad(qz+i);
    for(int p=0;p<ng/4;p++){K x[4]={0},y[4]={0};for(int j=0;j<4;j++){K o=pt(j),o2=km(o,o),s=xa[4*p+j],t=xb[4*p+j];x[3]^=s;x[2]^=km(s,o);x[1]^=km(s,o2);y[3]^=t;y[2]^=km(t,o);y[1]^=km(t,o2);}
      m[2]+=E[p]*km(x[3],y[3]);m[1]+=E[p]*(km(x[3],y[2])^km(x[2],y[3]));m[0]+=E[p]*(km(x[3],y[1])^km(x[2],y[2])^km(x[1],y[3]));}}
  T.round(m,6,2,3,&r,2);pw[qz]=fr(r,2)+r;pw[qz+1]=pw[qz]*r;pw[qz+2]=pw[qz+1]*r;L S=pw[qz]*m[0]+pw[qz+1]*m[1]+pw[qz+2]*m[2];auto Lh=lag(r);
  if(c)for(int p=0;p<1<<n;p++){A[p]=B[p]=C[p]=L0;for(int j=0;j<4;j++)A[p]+=Lh[j]*xa[4*p+j],B[p]+=Lh[j]*xb[4*p+j],C[p]+=Lh[j]*xc[4*p+j];}
  for(int i=0;i<nz;i++){int q=1<<(n-1-i),z=qz+3+2*i;
    if(c){auto E=eqt(&tau[i+1],n-1-i);L s1=L0,s2=L0;for(int j=0;j<q;j++){s2+=E[j]*((A[2*j]+A[2*j+1])*(B[2*j]+B[2*j+1]));s1+=E[j]*(A[2*j]*B[2*j]+A[2*j+1]*B[2*j+1]+C[2*j]+C[2*j+1]);}m[0]=s1+s2+pad(z);m[1]=s2+pad(z+1);}
    T.round(m,4,1,1,&cc[i],2);pw[z]=tau[i]+cc[i];pw[z+1]=tau[i]+cc[i]*cc[i];S+=pw[z]*m[0]+pw[z+1]*m[1];
    if(c)for(int j=0;j<q;j++)for(auto*X:{&A,&B,&C})(*X)[j]=(*X)[2*j]+cc[i]*((*X)[2*j]+(*X)[2*j+1]);}
  if(c){m[0]=L0;for(int s=0;s<7;s++)m[0]+=fr(pad(qp+s),1<<s);for(int q=0;q<P.j;q++)for(int i=0;i<=d;i++)m[0]+=P.ev_[q][i]*sk(c[(rows+q)*D1_+i]);lg("Pi",m,16);for(int t=0;t<P.T;t++)m[0]+=pad(qa+t)*B[t];}
  L chi;T.round(m,2,0,0,&chi,2);L y=m[0]+chi*S;lg("S",&S,16);lg("y_chi",&y,16);for(int q=qz;q<P.npad;q++)pw[q]=chi*pw[q];
  auto ce=eqt(&tau[nz],P.nt,{chi});vector<L>eps(P.T),nn(8*P.T),mx=ce,cn(1+P.T+P.nl),la[8];la[0]=eqt(&cc[0],nz,Lh);L Tj[8],o;
  auto coef=[&]{for(int t=0;t<P.T;t++)for(int j=0;j<8;j++)nn[8*t+j]=(FIX?fr(chi,t+1):eps[t])*D2[j]+ce[t]*D1[j];};
  if(c){for(int t=0;t<P.T;t++)eps[t]=ce[t]*A[t]+pad(qa+t);coef();for(int j=1;j<8;j++)Tj[j]=L0;
    for(int t=0;t<P.T;t++){L U[8]={},sx=L0;for(int u=t*gs;u<std::min(ng,t*gs+gs);u++){L w=la[0][u%gs];for(int i=0;i<8;i++)if(v[u]>>i&1)U[i]+=w;sx+=w*IO[ESQ[7][xs[u]]];}
      for(int j=1;j<8;j++){L s=L0;for(int i=0;i<8;i++)s+=U[i]*IO[ESQ[j][1<<i]];Tj[j]+=nn[8*t+j]*s;}Tj[7]+=ce[t]*sx;}}
  for(int s=0;s<3;s++){int b=1<<s;if(c){o=pad(qp+s);for(int j=b;j<8;j+=2*b)o+=Tj[j]=rt(Tj[j],s);}
    if(s)T.round(&o,2,0,0,&cn[0],s<2?2:2*cn.size());else{if(c)std::copy(eps.begin(),eps.end(),m),m[P.T]=o;T.round(m,2*P.T+2,0,0,&cn[0],2);if(!c)eps.assign(m,m+P.T),o=m[P.T],coef();}
    L de=pw[qp+s]=cn[0];y+=fr(o,b)+de*o;if(c)for(int j=3*b;j<8;j+=2*b)Tj[j-b]+=de*Tj[j];
    for(int t=0;t<P.T;t++){for(int j=0;j<8;j++)if(j&b)nn[8*t+j]=de*rt(nn[8*t+j],s);mx[t]=de*rt(mx[t],s);}}
  for(int j=1;j<8;j++){la[j]=la[j-1];for(auto&x:la[j])x=rt(x,0);}        // phi^-j(lambda)
  int np=Rl.npub/16,nb=nw+Rl.npub+16;vector<L>pe((const L*)pubw,(const L*)pubw+np);pe.push_back(L1);   // public elements
  vector<L>g(nb,L0);auto add=[&](const Form&f,L w){L w2=w*IO[2];for(auto t:f)g[t.var]+=t.c==1?w:t.c==2?w2:t.c==3?w+w2:w*IO[t.c];};
  for(int t=0;t<P.T;t++){pw[qa+t]=cn[1+t];y+=cn[1+t]*eps[t];L te=cn[1+t]*ce[t];
    for(int u=t*gs;u<std::min(ng,t*gs+gs);u++){for(int j=0;j<8;j++)g[u]+=nn[8*t+j]*la[j][u%gs];add(Rl.x[u],te*la[0][u%gs]+mx[t]*la[7][u%gs]);}}
  for(size_t i=0;i<Rl.lin.size();i++){int q=Rl.mu[i/16];add(Rl.lin[i],cn[1+P.T+Rl.cl[i/16]]*(q<0?L1:mu[q])*(i&8?L{0,1ull<<i%8}:L{1ull<<i%8,0}));}
  lg("y_bytes",&y,16);lg("g_first16",&g[0],256);
  vector<L>tr[4];if(c){tr[3].resize(nb);for(int u=0;u<nb;u++)tr[3][u]=DU[u%16]*(u<nw?el[u/16]:pe[(u-nw)/16]);for(int s=2;s>=0;s--){tr[s]=tr[s+1];for(auto&x:tr[s])x+=rt(x,s+4);}}
  for(int s=3;s<7;s++){vector<L>f(nb);for(int u=0;u<nb;u++)f[u]=rt(g[u],s);if(c){o=pad(qp+s);for(int u=0;u<nb;u++)o+=f[u]*tr[s-3][u];}
    T.round(&o,2,0,0,&pw[qp+s],2);y+=fr(o,1<<s)+pw[qp+s]*o;for(int u=0;u<nb;u++)g[u]+=pw[qp+s]*f[u];}
  pw.insert(pw.begin(),P.ne,L0);pw.resize(rows*P.m+np+1,L0);for(int u=0;u<nb;u++)pw[u<nw?u/16:rows*P.m+(u-nw)/16]+=g[u]*DU[u%16];for(int i=0;i<=np;i++)y+=pw[rows*P.m+i]*pe[i];lg("y_final",&y,16);lg("weights",&pw[0],16*pw.size());
  O.a.assign(rows*k,0);for(int q=0;q<rows;q++)app(P.I2,&pw[q*P.m],&O.a[q*k]);if(HOOK)HOOK(O.a);O.W.assign(P.j*P.wl,0);vector<K>wk(P.ww,0);
  if(c){for(int q=0;q<P.j;q++)memcpy(&O.W[q*P.wl],c+(rows+q)*D1_,2*d+2);for(int i=0;i<k;i++){vector<u16>z(P.d0+1,0);for(int q=0;q<rows;q++)for(int x=0;x<=P.d0;x++)z[x]^=sm(O.a[q*k+i],c[q*D1_+x]);mulN(i%e1,z,&O.W[i/e1*P.wl]);}tow(&O.W[0],P.j,P.wl,&wk[0]);}
  T.io(&wk[2],8*P.ww-16);if(!c){frw(&wk[0],P.j,P.wl,&O.W[0]);for(int i=0;i<P.j*P.wl;i++)y+=P.ev_[i/P.wl][i%P.wl]*sk(O.W[i]);u16 t[8]={0};app(P.I3,&y,t);for(int i=0;i<8;i++)O.W[i%P.j*P.wl+i/P.j]=t[i];tow(&O.W[0],P.j,P.wl,&wk[0]);}
  T.known=1;T.round(&wk[0],P.ww,3,P.g,m,6,[&](const K*o){return pos(P,o,O.J);});lg("a_rows",&O.a[0],2*O.a.size());lg("J_u32",&O.J[0],4*l);}
// claims: the value of each linear claim from wire bytes and unpacked public bytes
// stmt (below): pub is packed public words. Round 0 message = (gid, hs, m); hs = (pub, mu)
static vector<L>claims(const Rel&R,const u8*v,const u8*pub,const L*mu){Bytes a(v,v+R.nw);a.insert(a.end(),pub,pub+R.npub);a.push_back(1);vector<L>o(R.ncl,L0);
  for(size_t q=0;q<R.cl.size();q++){u8 b[16];for(int i=0;i<16;i++)b[i]=ev(R.lin[16*q+i],&a[0]);L x{pack(b),pack(b+8)};o[R.cl[q]]+=R.mu[q]<0?x:mu[R.mu[q]]*x;}return o;}
static void unpack(K t,u8*b){for(int j=0;j<8;j++){K x=km(DUAL[j],t),s=0;for(int i=0;i<8;i++,x=kfr(x,8))s^=x;b[j]=std::find(IO,IO+256,s)-IO;}}
static vector<K>stmt(const Rel&R,const D&gid,const K*pub,const u8*m,D&sid,const L*mu=0){vector<K>w(pub,pub+R.npub/8);w.insert(w.end(),(const K*)mu,(const K*)(mu+R.nmu));w.resize(w.size()+4);memcpy(&w[w.size()-4],m,32);w.insert(w.begin(),gid.w,gid.w+4);sid=Hw(T_SID,&w[4],8*w.size()-32,gid).dig();nH+=3;return w;}
static vector<u16>basis(int p){vector<u16>x{1};for(int b=0;b<6;b++)for(int i=0;i<1<<b;i++)x.push_back(sm(x[i],ps(p>>b)));return x;}   // N_i(om(p))
static u16 dotS(const u16*a,const u16*b,int n){u16 z=0;for(int i=0;i<n;i++)z^=sm(a[i],b[i]);return z;}
static void column(const Par&P,const u16*c,int p,int n,u16*o){auto x=basis(p);for(int r=0;r<n;r++)o[r]=dotS(c+r*P.D1,&x[0],P.D1);}
// leaf: symbols (rows, then sa in the next four places, then zeros) in groups of 32, each group as 16 bit planes of 32 bits
static D leaf2(const Par&P,int p,const D&sid,K sa,const u16*w){u16 t[128]={0};u32 pl[64];memcpy(t,w,2*P.nr);memcpy(t+P.nr,&sa,8);
  for(int q=0;q<P.ng_;q++){__m512i x=_mm512_loadu_si512(t+32*q);for(int b=15;b>=0;b--,x=_mm512_slli_epi16(x,1))pl[16*q+b]=_mm512_movepi16_mask(x);}D o=tree(T_LEAF,p,sid,pl,8*P.ng_);if(P.sh)o.w[3]=0;return o;}
static D node(const Par&P,int s,int p,const D&sid,K sa,const D*c){K b[7]={c[0].w[0],c[0].w[1],c[0].w[2],c[1].w[0],c[1].w[1],c[1].w[2],sa};D o=s>P.sh?tree(T_NODE,s<<24|p,sid,c,8):tree(T_NODE,s<<24|p,sid,b,7);if(s<P.sh)o.w[3]=0;return o;}
static D rootof(const D&sid,const vector<D>&top){return tree(T_ROOT,0,sid,&top[0],4*top.size());}
// prove from the tape c (rows x D1 symbols; data rows are cut at d0, the S_i at d here) and the salt
static bool prove(const Rel&R,const Par&P,vector<K>m0,const D&sid,const u8*pub,const u8*v,vector<u16>c,K sa,Bytes&sig,const K*pubw,const L*mu,Out*OO=0,vector<u16>*cf=0){int D1_=P.D1,nr=P.nr;vector<L>el(P.rows*P.m);
  for(int q=0;q<P.n;q++)for(int i=(q<P.rows?P.d0:P.d)+1;i<D1_;i++)c[q*D1_+i]=0;
  for(int q=0;q<P.rows;q++){L dl[4];for(int a=0;a<P.m;a++){L x=L0;for(int i=0;i<=P.d;i++)x+=P.nz_[a][i]*sk(c[q*D1_+i]);int u=q*P.m+a;el[u]=u<P.ne?L{pack(v+16*u),pack(v+16*u+8)}:x;dl[a]=x+el[q*P.m+a];}app(P.I1,dl,&c[q*D1_]);}
  lg("coef",&c[0],2*c.size());lg("elements",&el[0],16*el.size());vector<vector<D>>tr(P.ht+1);Tr T;T.st=sid;if(P.sh)m0.push_back(sa);else sa=0;
  if(!FIX){vector<u16>nv(64*nr,0),w;for(int r=0;r<nr;r++)for(int i=0;i<D1_;i++)nv[i*nr+r]=c[r*D1_+i];
    tr[0].resize(P.N);for(int cs=0;cs*64<P.N;cs++){w=nv;for(int i=5;i>=0;i--)for(int j=0;j<32>>i;j++){const u16*E=SE+SL[ps((cs<<(6-i))+2*j)];u16*x=&w[(j<<(i+1))*nr],*y=x+(nr<<i);for(int e=0;e<nr<<i;e++)x[e]^=E[SL[y[e]]],y[e]^=x[e];}
      for(int e=0;e<64;e++)tr[0][cs*64+e]=leaf2(P,cs*64+e,sid,sa,&w[e*nr]);}
    for(int s=1;s<=P.ht;s++)for(int p=0;p<P.N>>s;p++)tr[s].push_back(node(P,s,p,sid,sa,&tr[s-1][2*p]));
    T.st=rootof(sid,tr[P.ht]);lg("leaf0",&tr[0][0],32);lg("leaf_last",&tr[0][P.N-1],32);lg("tops",&tr[P.ht][0],32*(P.N>>P.ht));}
  sig.clear();T.out=&sig;T.io(&T.st,32);T.io(&sa,8*!!P.sh);Out O;core(R,P,T,m0,pub,&c[0],&el[0],v,O,pubw,mu);if(T.bad)return 0;
  vector<u16>col(nr);for(int p:O.J)column(P,&c[0],p,P.rows,&col[0]),T.io(&col[0],2*P.rows);
  if(!FIX){vector<std::pair<int,int>>sb;sibs(P,O.J,&sb);for(auto s:sb)T.io(&tr[s.first][s.second],s.first<P.sh?24:32);sig.resize(P.len,0);}if(OO)*OO=O;if(cf)*cf=c;return 1;}
static bool sign(const Rel&R,const Par&P,const D&gid,const D&bid,const D&zc,const u8*sec,const u8*pub,const u8*m,const D&req,const D&noise,Bytes&sig,const L*mu=0){
  FMT=P.fmt;Bytes v(R.nw),pb(pub,pub+R.npub);if(!R.wit(sec,&pb[0],&v[0],0))return 0;for(L x:claims(R,&v[0],pub,mu))if(!(x==L0))return 0;vector<K>pw(R.npub/8),w(bid.w,bid.w+4);for(size_t i=0;i<pw.size();i++)pw[i]=pack(pub+8*i);D sid;auto m0=stmt(R,gid,&pw[0],m,sid,mu);
  w.insert(w.end(),m0.begin(),m0.end());w.insert(w.end(),req.w,req.w+4);w.insert(w.end(),noise.w,noise.w+4);w.insert(w.end(),(const K*)sec,(const K*)(sec+R.nsec));Hw tape(T_TAPE,&w[0],8*w.size(),zc);lg("gid",&gid,32);lg("sid",&sid,32);lg("wires",&v[0],R.nw);
  vector<u16>c(32*P.ng_*P.D1,0);for(int i=0;i<P.D1;i++)for(int q=0;q<P.ng_;q++){u32 pl[16];tape.out(4*i+q,pl,64);for(int x=0;x<32;x++)for(int b=0;b<16;b++)c[(32*q+x)*P.D1+i]|=(pl[b]>>x&1)<<b;}   // block 4i + q: planes of coefficient i
  K sa=0;if(P.sh)for(int x=0;x<4;x++)sa|=(K)c[(P.nr+x)*P.D1]<<16*x;c.resize(P.nr*P.D1);return prove(R,P,m0,sid,pub,&v[0],c,sa,sig,&pw[0],mu);}
static bool verify(const Rel&R,const Par&P,const D&gid,const K*pub,const u8*m,const Bytes&sig,const L*mu=0){FMT=P.fmt;if((int)sig.size()!=P.len)return 0;
  D sid,root;K sa=0;auto m0=stmt(R,gid,pub,m,sid,mu);Tr T;T.p=&sig[0];T.end=T.p+sig.size();T.io(&root,32);T.io(&sa,8*!!P.sh);if(P.sh)m0.push_back(sa);T.st=root;Out O;core(R,P,T,m0,0,0,0,0,O,pub,mu);if(T.bad)return 0;
  int n=P.n,e1=P.e+1,r1=P.r+1;vector<u16>w(P.nr);vector<std::pair<int,D>>cur,nx;
  for(int p:O.J){T.io(&w[0],2*P.rows);auto x=basis(p);for(int q=0;q<P.j;q++)w[P.rows+q]=dotS(&O.W[q*P.wl],&x[0],P.wl);
    for(int i=0;i<P.k;i++){u16 z=0;for(int q=0;q<P.rows;q++)z^=sm(O.a[q*P.k+i],w[q]);w[P.rows+i/e1]^=sm(z,x[i%e1]);}
    if(P.r){L s=L0;for(int i=0;i<P.D1;i++)s+=((L*)&O.R[0])[i]*sk(x[i]);for(int q=0;q<n;q++)for(int t=0;t<r1;t++)s+=O.psi[P.rs*q+t]*sk(sm(x[t],w[q]));co(s,&w[n]);}
    else for(int e=0;e<P.eta;e++)w[n+e]=dotS(&O.Rs[e*P.D1],&x[0],P.D1)^dotS(&O.G[e],&w[0],n);
    cur.push_back({p,leaf2(P,p,sid,sa,&w[0])});}
  std::sort(cur.begin(),cur.end(),[](auto&a,auto&b){return a.first<b.first;});
  for(int s=0;s<P.ht;s++,cur=nx){nx.clear();for(size_t i=0;i<cur.size();i++){int p=cur[i].first;D b[2]={};b[p&1]=cur[i].second;
      if(i+1<cur.size()&&cur[i+1].first==(p^1))b[1]=cur[++i].second;else T.io(&b[~p&1],s<P.sh?24:32);nx.push_back({p>>1,node(P,s+1,p>>1,sid,sa,b)});}}
  vector<D>top(P.N>>P.ht);size_t q=0;for(int p=0;p<(int)top.size();p++)if(q<cur.size()&&cur[q].first==p)top[p]=cur[q++].second;else T.io(&top[p],32);
  while(T.p<T.end)if(*T.p++)return 0;return!T.bad&&rootof(sid,top)==root;}
