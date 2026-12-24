// Fields and relation builder. Not constant time (tables are indexed by secrets).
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
static inline __m128i cl(K a,K b){return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);}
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
// ---------- relation ----------
struct Term{int var;u8 c;}; using Form=vector<Term>;     // var < nw: wire byte; nw + i: public byte i; nw + npub: the constant 1
struct Rel{u64 id;int ng,nw,npub,nsec;vector<Form>x,lin;  // ng gates (input x[u], wire u = S(x)+63)
  int ncl=0,nmu=0;vector<int>cl,mu;   // lin: groups of 16 forms; claim c: sum over groups with cl = c of mu * pack16(group) = 0; mu = 1 (-1) or the public element mu[.]
  vector<int>order,secwire;vector<Form>x0,out;vector<int>outpub; // witness recipe over (wires, publics, 1, secrets)
  bool wit(const u8*sec,u8*pub,u8*v,bool fill)const;};
static u8 ev(const Form&f,const u8*val){u8 r=0;for(auto t:f)r^=em(t.c,val[t.var]);return r;}
inline bool Rel::wit(const u8*sec,u8*pub,u8*v,bool fill)const{Bytes a(nw+npub+1+nsec,0);memcpy(&a[nw],pub,npub);a[nw+npub]=1;memcpy(&a[nw+npub+1],sec,nsec);
  for(int i=0;i<nsec;i++)if(secwire[i]>=0)a[secwire[i]]=sec[i];
  for(int u:order)a[u]=SB[ev(x0[u],&a[0])]^0x63;
  bool ok=1;for(size_t i=0;i<out.size();i++){u8 y=ev(out[i],&a[0]);if(fill)pub[outpub[i]]=y;ok&=pub[outpub[i]]==y;}memcpy(v,&a[0],nw);return ok;}
#include <array>
#include <functional>
struct Bld{Rel R;int nv;using F=Bytes;using Blk=std::array<F,16>;std::map<F,int>seen;vector<F>in,eqs;std::function<int(int,int,int)>place;
  Bld(u64 id,int ng,int nw,int npub,int nsec){R.id=id;R.ng=ng;R.nw=nw;R.npub=npub;R.nsec=nsec;nv=nw+npub+1+nsec;in.assign(ng,F(nv,0));R.secwire.assign(nsec,-1);}
  F var(int i,u8 c=1){F f(nv,0);f[i]=c;return f;} F pub(int i){return var(R.nw+i);} F con(u8 c){return var(R.nw+R.npub,c);} F sec(int i){return var(R.secwire[i]>=0?R.secwire[i]:R.nw+R.npub+1+i);}
  static F ad(F a,const F&b,u8 c=1){for(size_t i=0;i<a.size();i++)if(b[i])a[i]^=c==1?b[i]:em(c,b[i]);return a;}
  F sbox(const F&x,int blk,int r,int i){auto q=seen.find(x);int u;if(q!=seen.end())u=q->second;else{u=seen[x]=place(blk,r,i);in[u]=x;R.order.push_back(u);}return ad(var(u),con(0x63));}
  vector<F>keys(vector<F>w,int id){int nk=w.size()/4,q=0;u8 rc=1;for(int i=nk;i<4*(nk+7);i++){F t[4];for(int j=0;j<4;j++)t[j]=w[4*i-4+j];    // key boxes: place(id, 0, q)
      if(i%nk==0){F s[4];for(int j=0;j<4;j++)s[j]=sbox(t[(j+1)%4],id,0,q++);for(int j=0;j<4;j++)t[j]=s[j];t[0]=ad(t[0],con(rc));rc=em(rc,2);}else if(nk>6&&i%nk==4)for(int j=0;j<4;j++)t[j]=sbox(t[j],id,0,q++);
      for(int j=0;j<4;j++)w.push_back(ad(t[j],w[4*(i-nk)+j]));}return w;}
  Blk enc(const vector<F>&w,Blk s,int id){int n=w.size()/16-1;Blk o,p;for(int i=0;i<16;i++)s[i]=ad(s[i],w[i]);
    for(int r=1;r<=n;r++){for(int i=0;i<16;i++)o[i]=sbox(s[i],id,r,i);for(int i=0;i<16;i++)p[i]=o[(i+4*(i%4))%16];
      for(int i=0;i<16;i++){int c=i&12;s[i]=r==n?ad(w[16*r+i],p[i]):ad(ad(ad(ad(w[16*r+i],p[i],2),p[c+(i+1)%4],3),p[c+(i+2)%4]),p[c+(i+3)%4]);}}return s;}
  static Form sp(const F&f){Form o;for(size_t i=0;i<f.size();i++)if(f[i])o.push_back({(int)i,f[i]});return o;}
  void output(const F&f,int p){R.out.push_back(sp(f));R.outpub.push_back(p);eqs.push_back(ad(f,pub(p)));}
  // secrets that are not wires are solved from the first equations that hold them; the other equations stay, in order, as claims
  Rel done(){for(auto&f:in)R.x0.push_back(sp(f));vector<char>used(eqs.size(),0);
    for(int s=R.nw+R.npub+1;s<nv;s++){size_t p=0;while(p<eqs.size()&&(used[p]||!eqs[p][s]))p++;if(p==eqs.size())continue;used[p]=1;F e=ad(F(nv,0),eqs[p],EINV[eqs[p][s]]);
      for(size_t q=0;q<eqs.size();q++)if(q!=p&&eqs[q][s])eqs[q]=ad(eqs[q],e,eqs[q][s]);for(auto&f:in)if(f[s])f=ad(f,e,f[s]);}
    for(auto&f:in)R.x.push_back(sp(f));for(size_t q=0;q<eqs.size();q++)if(!used[q])R.lin.push_back(sp(eqs[q]));while(R.lin.size()%16)R.lin.push_back({});while(16*R.cl.size()<R.lin.size())R.cl.push_back(R.ncl++),R.mu.push_back(-1);
    for(auto*v:{&R.x,&R.lin})for(auto&f:*v)for(auto t:f)if(t.var>R.nw+R.npub){puts("unsolved secret");exit(1);}return R;}};
