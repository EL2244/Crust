// field.h: GF(2^s) (s<=32 toy, or 80..128), GF(2^L) (L<=32), embedding, GF(2)-linear maps
#pragma once
#include "base.h"
typedef u128 F; typedef __m128i X;
static inline X toX(const F&a){return _mm_loadu_si128((const X*)&a);} static inline F toF(X a){F r;_mm_storeu_si128((X*)&r,a);return r;}
#define CL _mm_clmulepi64_si128
static inline u64 cl64(u64 a,u64 b){return _mm_cvtsi128_si64(CL(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0));}
#if defined(__GFNI__)&&defined(__VPCLMULQDQ__)&&!defined(NOGFNI)
#define GFX 1
typedef Z VX;typedef __m512i_u VU;const int VS=4;
#define CZ _mm512_clmulepi64_epi128
static inline X hx(Z a){__m256i b=_mm512_castsi512_si256(a)^_mm512_extracti64x4_epi64(a,1);return _mm256_castsi256_si128(b)^_mm256_extracti128_si256(b,1);}
#else
typedef X VX;typedef __m128i_u VU;const int VS=1;
#endif
#define AT(p,i) (*(VU*)((F*)(p)+(i)))
struct GF{vector<F>beS;
#ifdef GFX
 inline Z red(Z lo,Z m,Z hi)const{Z L=_mm512_broadcast_i32x4(LX);hi^=_mm512_bsrli_epi128(m,8);Z t=CZ(hi,L,1);return X3(lo,_mm512_bslli_epi128(m^t,8),CZ(hi^_mm512_bsrli_epi128(t,8),L,0));}
 __attribute__((noinline)) Z slow(Z a,Z b)const{F x[4],y[4];STO(x,a);STO(y,b);for(int i=0;i<4;i++)x[i]=(F)msm(x[i],y[i]>>SH)<<SH;return LD(x);}
 inline Z mulX(Z a,Z b)const{if(__builtin_expect(small,0))return slow(a,b);return red(CZ(a,b,0),CZ(a,b,1)^CZ(a,b,16),CZ(a,b,17));}
 inline Z mul2X(Z a,Z b,Z c,Z d)const{if(__builtin_expect(small,0))return slow(a,b)^slow(c,d);return red(CZ(a,b,0)^CZ(c,d,0),X3(CZ(a,b,1),CZ(a,b,16),CZ(c,d,1))^CZ(c,d,16),CZ(a,b,17)^CZ(c,d,17));}
 inline void tabm(F w,const F*t,F*o,int n)const{Z a=_mm512_broadcast_i32x4(toX(w));for(int i=0;i<n;i+=4)STO(o+i,mulX(a,LD(t+i)));} // may write 3 extra
#endif
 int s=0,SH;u64 low;F MASK,lowS,hiM;X LX;bool small;vector<F>bs,bsS,FB;
 // "S-form" = element shifted left by SH=128-s.  mulS(normal,S)->S
 inline u64 msm(u64 a,u64 b)const{return rsm(cl64(a,b));}
 inline u64 rsm(u64 p)const{u64 m=MASK;p=(p&m)^cl64(p>>s,low);p=(p&m)^cl64(p>>s,low);return (p&m)^cl64(p>>s,low);}
 inline X red(X lo,X m,X hi)const{hi^=_mm_bsrli_si128(m,8);X t=CL(hi,LX,1);return lo^_mm_bslli_si128(m^t,8)^CL(hi^_mm_bsrli_si128(t,8),LX,0);}
 inline X mulX(X a,X b)const{if(__builtin_expect(small,0))return toX((F)msm(toF(a),toF(b)>>SH)<<SH);return red(CL(a,b,0),CL(a,b,1)^CL(a,b,16),CL(a,b,17));}
 inline X mul2X(X a,X b,X c,X d)const{if(__builtin_expect(small,0))return mulX(a,b)^mulX(c,d);return red(CL(a,b,0)^CL(c,d,0),CL(a,b,1)^CL(a,b,16)^CL(c,d,1)^CL(c,d,16),CL(a,b,17)^CL(c,d,17));}
 inline F mul(F a,F b)const{return toF(mulX(toX(a),toX(b<<SH)))>>SH;}
 inline F xS(F a)const{return (a<<1)^(lowS&-(F)(a>>127));}
 F dot(const F*a,const F*bS,size_t n)const{if(small){F r=0;for(size_t i=0;i<n;i++)r^=msm(a[i],bS[i]>>SH);return r;} // normal . S-form -> normal
  X lo=_mm_setzero_si128(),m=lo,hi=lo;size_t i=0;
#ifdef GFX
  {Z l=_mm512_setzero_si512(),c=l,h=l;for(;i+4<=n;i+=4){Z p=LD(a+i),q=LD(bS+i);l^=CZ(p,q,0);c=X3(c,CZ(p,q,1),CZ(p,q,16));h^=CZ(p,q,17);}lo=hx(l);m=hx(c);hi=hx(h);}
#endif
  for(;i<n;i++){X p=toX(a[i]),q=toX(bS[i]);lo^=CL(p,q,0);m^=CL(p,q,1)^CL(p,q,16);hi^=CL(p,q,17);}return toF(red(lo,m,hi))>>SH;}
 F inv(F a)const{F r=1;for(int i=1;i<s;i++){a=mul(a,a);r=mul(r,a);}return r;}
 F frob(F a,int t)const{t=((t%s)+s)%s;F r=0;for(int h=0;h<2;h++)for(u64 l=a>>(64*h);l;l&=l-1)r^=FB[t*s+64*h+__builtin_ctzll(l)];return r;}
 F rnd(Xof&x)const{return x.get<F>()>>SH;} F rndS(Xof&x)const{return x.get<F>()&hiM;}
 void set(int s_,u64 l){s=s_;SH=128-s;low=l;MASK=~(F)0>>SH;hiM=MASK<<SH;lowS=(F)low<<SH;small=s<=32;LX=toX(lowS);for(int h=0;h<16;h++){T4[h]=h;for(int i=0;i<4;i++)if(h>>i&1)T4[h]^=(u64)lowS<<i;}}
 alignas(64) u64 T4[16];inline Z x4(Z x)const{x=_mm512_shldi_epi64(x,_mm512_shuffle_epi32(x,(_MM_PERM_ENUM)0x4e),4);return x^_mm512_maskz_permutex2var_epi64(0x55,LD(T4),x,LD(T4+8));} // times t^4, S-form
 static int deg(F a){return a>>64?127-__builtin_clzll(a>>64):63-__builtin_clzll((u64)a);}
 bool irr(){F a=2;for(int d=1;d<=s;d++){a=mul(a,a);if(d<s&&s%d==0){F b=a^2;if(!b)return 0;int db=deg(b);if(!db)continue;F r=1;for(int i=s-1;i>=0;i--){r=r<<1|(i<64?low>>i&1:0);if(r>>db&1)r^=b;}
    while(r){while(b&&deg(b)>=deg(r))b^=r<<(deg(b)-deg(r));swap(r,b);}if(b!=1)return 0;}}return a==2;}
 void init(int s_,bool tabs=1){if(s_>128||(s_>32&&s_<80)){puts("field size");exit(2);}for(u64 l=3;;l+=2){set(s_,l);if(irr())break;} // smallest irreducible x^s+low
  if(!tabs)return;FB.resize(s*s+4);for(int i=0;i<s;i++){F a=(F)1<<i;for(int t=0;t<s;t++){FB[t*s+i]=a;a=mul(a,a);}}
  F dp=(s&1)?(F)1<<(s-1):0;for(int i=1;i<64;i+=2)if(low>>i&1)dp^=(F)1<<(i-1);bs.resize(s);bsS.resize(s+4);beS.resize(s+4);prim(1,beS.data());bs[s-1]=inv(dp);dual(1,bsS.data());for(int i=0;i<s;i++)bs[i]=bsS[i]>>SH;}
 inline void dual(F w,F*o)const{F w0=mul(w,bs[s-1])<<SH,a=w0;int i=s-1;for(;i>16;i--){o[i]=a;a=xS(a);}for(;i>=0;i--){o[i]=a;a=xS(a);if(low>>i&1)a^=w0;}} // o[i]=w*b*_i (S-form), trace-dual of t^i
 inline void prim(F w,F*o)const{F a=w<<SH;for(int i=0;i<s;i++){o[i]=a;a=xS(a);}}
 u64 thr(int lam,double numer)const{int e=64+s-lam;if(e>=100)return 0;u128 t=((u128)15<<(e-4))/(u64)numer;return t>>64?0:(u64)t;}};
static recursive_mutex cmx;static GF& field(int s){lock_guard<recursive_mutex>g(cmx);static map<int,GF>c;auto&f=c[s];if(!f.s)f.init(s);return f;}
// GF(2)-linear map on the bits [sh,sh+n) of a 128-bit word
static inline void gmat(const F*t,int nb,Z*M){static const struct PT{alignas(64) u8 a[2][64];PT(){for(int h=0;h<2;h++)for(int o=0;o<8;o++)for(int k=0;k<8;k++)a[h][o*8+7-k]=k*16+8*h+o;}}pt;for(int i=0;i<nb;i++)for(int h=0;h<2;h++)M[2*i+h]=_mm512_gf2p8affine_epi64_epi8(_mm512_set1_epi64(0x0102040810204080ULL),_mm512_permutex2var_epi8(LD(t+8*i),LD(pt.a[h]),LD(t+8*i+4)),0);}
struct Map{int b0=0,b1=0;vector<F>T;void build(const F*im,int n,int sh){b0=sh/8;b1=(sh+n+7)/8;T.assign((b1-b0)*256,0);for(int i=b0;i<b1;i++){F*t=&T[(i-b0)*256];for(int k=0;k<8;k++){int c=8*i+k-sh;F v=(c>=0&&c<n)?im[c]:0;for(int j=0;j<(1<<k);j++)t[j|1<<k]=t[j]^v;}}gm=0;}
 bool gm=0;alignas(64) u64 GM[16][16];void gfni(){gm=1;F t[128]={};for(int i=8*b0;i<8*b1;i++)t[i]=T[(i/8-b0)*256+(1<<i%8)];gmat(t,16,(Z*)GM);}
 inline X ap(const F&a)const{const u8*p=(const u8*)&a+b0;const X*t=(const X*)T.data();int n=b1-b0;X r=_mm_setzero_si128(),q=r;int i=0;for(;i+1<n;i+=2){r^=t[i*256+p[i]];q^=t[i*256+256+p[i+1]];}if(i<n)r^=t[i*256+p[i]];return r^q;}
 inline F operator()(F a)const{return toF(ap(a));}
 template<int n> void manyT(const F*a,F*o,size_t m)const{const X*t=(const X*)T.data();for(size_t j=0;j<m;j++){const u8*p=(const u8*)(a+j)+16-n;X r=t[p[0]],q=t[256+p[1]];_Pragma("GCC unroll 16") for(int i=2;i<n;i++){if(i&1)q^=t[i*256+p[i]];else r^=t[i*256+p[i]];}_mm_storeu_si128((X*)(o+j),r^q);}}
 void many(const F*a,F*o,size_t m)const{ // may read and write up to 7 extra elements
#ifdef GFX
  if(gm){static const struct PT{alignas(64) u8 a[4][64];PT(){for(int j=0;j<8;j++)for(int e=0;e<8;e++)a[0][j*8+e]=e*16+j,a[1][j*8+e]=e*16+8+j;for(int e=0;e<4;e++)for(int j=0;j<16;j++)a[2][e*16+j]=j*8+e,a[3][e*16+j]=j*8+e+4;}}pt;Z I0=LD(pt.a[0]),I1=LD(pt.a[1]),O0=LD(pt.a[2]),O1=LD(pt.a[3]);alignas(64) u64 t[64];
   for(size_t b=0;b<m;b+=32){int ne=min<size_t>(4,(m-b+7)/8);for(int e=0;e<ne;e++){Z x=LD(a+b+8*e),y=LD(a+b+8*e+4);STO(t+16*e,_mm512_permutex2var_epi8(x,I0,y));STO(t+16*e+8,_mm512_permutex2var_epi8(x,I1,y));}
    Z r[8];for(auto&x:r)x=_mm512_setzero_si512();for(int i=b0&~1;i<16;i+=2){Z m0=LD(GM[i]),m1=LD(GM[i]+8),n0=LD(GM[i+1]),n1=LD(GM[i+1]+8);_Pragma("GCC unroll 4") for(int e=0;e<4;e++){Z p=_mm512_set1_epi64(t[16*e+i]),q=_mm512_set1_epi64(t[16*e+i+1]);
      r[2*e]=X3(r[2*e],_mm512_gf2p8affine_epi64_epi8(p,m0,0),_mm512_gf2p8affine_epi64_epi8(q,n0,0));r[2*e+1]=X3(r[2*e+1],_mm512_gf2p8affine_epi64_epi8(p,m1,0),_mm512_gf2p8affine_epi64_epi8(q,n1,0));}}
    for(int e=0;e<ne;e++){STO(o+b+8*e,_mm512_permutex2var_epi8(r[2*e],O0,r[2*e+1]));STO(o+b+8*e+4,_mm512_permutex2var_epi8(r[2*e],O1,r[2*e+1]));}}return;}
#endif
  if(b1==16)switch(b1-b0){case 13:return manyT<13>(a,o,m);case 14:return manyT<14>(a,o,m);case 15:return manyT<15>(a,o,m);case 16:return manyT<16>(a,o,m);}for(size_t j=0;j<m;j++)o[j]=(*this)(a[j]);}};
typedef vector<u64> Poly; // over the small field, one element per u64
static inline u64 dot64(const u64*a,const u64*b,int n){X r=_mm_setzero_si128(),q=r;int i=0;
#ifdef GFX
 {Z s=_mm512_setzero_si512();for(;i+8<=n;i+=8){Z x=LD(a+i),y=LD(b+i);s=X3(s,CZ(x,y,0),CZ(x,y,17));}__mmask8 k=(1<<(n-i))-1;Z x=_mm512_maskz_loadu_epi64(k,a+i),y=_mm512_maskz_loadu_epi64(k,b+i);return _mm_cvtsi128_si64(hx(X3(s,CZ(x,y,0),CZ(x,y,17))));}
#endif
 for(;i+1<n;i+=2){X x=_mm_loadu_si128((const X*)(a+i)),y=_mm_loadu_si128((const X*)(b+i));r^=CL(x,y,0);q^=CL(x,y,17);}u64 t=_mm_cvtsi128_si64(r^q);if(i<n)t^=cl64(a[i],b[i]);return t;}
static Poly pmul(const GF&f,const Poly&a,const Poly&b){if(a.empty()||b.empty())return {};Poly c(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)c[i+j]^=cl64(a[i],b[j]);for(auto&x:c)x=f.rsm(x);return c;}
static Poly pdiv(const GF&f,Poly&a,const Poly&m){int d=m.size()-1,n=a.size();Poly q(max(0,n-d));for(int i=n-1;i>=d;i--){u64 c=q[i-d]=a[i];if(c)for(int j=0;j<d;j++)a[i-d+j]^=f.msm(c,m[j]);}a.resize(d);return q;} // m monic; a<-remainder
static void padd(Poly&a,const Poly&b){if(a.size()<b.size())a.resize(b.size(),0);for(size_t i=0;i<b.size();i++)a[i]^=b[i];}
static u64 pev(const GF&f,const u64*a,int n,u64 x){u64 r=0;while(n--)r=f.msm(r,x)^a[n];return r;}
static Poly pzero(const GF&f,const vector<u64>&x){Poly z{1};for(u64 a:x)z=pmul(f,z,{a,1});return z;}
static Poly pinterp(const GF&f,const vector<u64>&x,const vector<u64>&y){Poly z=pzero(f,x),r(x.size(),0);for(size_t i=0;i<x.size();i++){Poly t=z,q=pdiv(f,t,{x[i],1});u64 c=f.msm(y[i],f.inv(pev(f,q.data(),q.size(),x[i])));for(size_t j=0;j<q.size();j++)r[j]^=f.msm(c,q[j]);}return r;}
// K/F of degree D, zeta=t, zeta_j=zeta+j, k/D evaluation points
struct Ext{const GF*f,*K;int L,D,k,nj;Map emb,crd;Poly M0,M,M1;vector<F>iw,Ss; // iw[j]=1/M'_j(zeta_j); M1=M/M_0; Ss[t]=sum_j zeta_j^t
 void coords(F a,u64*o)const{F c=crd(a);for(int d=0;d<D;d++)o[d]=(u64)(c>>(d*L))&(u64)f->MASK;}
 F evK(const Poly&p,F z)const{F r=0;for(int i=p.size()-1;i>=0;i--)r=K->mul(r,z)^emb(p[i]);return r;}
 Poly shift(const Poly&p,u64 a)const{Poly r{0};for(int i=p.size()-1;i>=0;i--){r=pmul(*f,r,{a,1});r[0]^=p[i];}r.resize(p.size());return r;}
 void init(int L_,int D_,int k_){L=L_;D=D_;k=k_;nj=k/D;f=&field(L);K=&field(L*D);int s=L*D;
  vector<F>P(L+1);for(int i=0;i<L;i++)P[i]=f->low>>i&1;P[L]=1;F be=1; // root of f's modulus in K by trace splitting
  while(P.size()>2){be=K->mul(be,2);vector<F>T(L,0);F b=be;u64 xp=2;for(int i=0;i<s;i++){for(int c=0;c<L;c++)if(xp>>c&1)T[c]^=b;b=K->mul(b,b);xp=f->msm(xp,xp);}
   vector<F>a=T,c=P;for(;;){while(a.size()&&!a.back())a.pop_back();if(a.size()<c.size())swap(a,c);if(c.empty())break;F m=K->mul(a.back(),K->inv(c.back()));size_t o=a.size()-c.size();for(size_t i=0;i<c.size();i++)a[o+i]^=K->mul(m,c[i]);}
   if(a.size()>1&&a.size()<P.size())P=a;}
  F al=K->mul(P[0],K->inv(P[1]));vector<F>B(s),I(s);F p=1;for(int a=0;a<L;a++){for(int d=0;d<D;d++)B[d*L+a]=K->mul(p,(F)1<<d);p=K->mul(p,al);}emb.build(B.data(),L,0);
  for(int i=0;i<s;i++)I[i]=(F)1<<i;for(int c=0;c<s;c++){int q=c;while(q<s&&!(B[q]>>c&1))q++;if(q==s){puts("ext");exit(2);}swap(B[q],B[c]);swap(I[q],I[c]);for(int i=0;i<s;i++)if(i!=c&&(B[i]>>c&1))B[i]^=B[c],I[i]^=I[c];}crd.build(I.data(),s,0);
  M0.resize(D+1);coords((F)1<<D,M0.data());M0[D]=1;M1={1};for(int j=1;j<nj;j++)M1=pmul(*f,M1,shift(M0,j));M=pmul(*f,M1,M0);
  int t2=1;while(t2<nj)t2*=2;if(t2>(1LL<<L)){puts("k too large");exit(2);}vector<F>mv(t2);for(int a=1;a<t2;a++)mv[a]=evK(M0,2^emb(a));
  iw.resize(nj);Ss.assign(2*k,0);for(int j=0;j<nj;j++){F w=1;for(int i=0;i<nj;i++)if(i!=j)w=K->mul(w,mv[i^j]);if(!w){puts("conjugate zeta");exit(2);}iw[j]=K->inv(w);F z=2^emb(j),a=1;for(int t=0;t<2*k;t++)Ss[t]^=a,a=K->mul(a,z);}}
 vector<u64>Bm;void basis(){lock_guard<recursive_mutex>g(cmx);if(Bm.size())return;Bm.resize((size_t)k*k);_Pragma("omp parallel for") for(int j=0;j<nj;j++){Poly t=M,q=pdiv(*f,t,shift(M0,j)),c(D);for(int d=0;d<D;d++){coords(K->mul(iw[j],(F)1<<d),c.data());Poly b=pmul(*f,q,shift(c,j));for(int t=0;t<k;t++)Bm[(size_t)t*k+j*D+d]=b[t];}}}
 void interp(const F*s,u64*o)const{Poly c(k);for(int j=0;j<nj;j++)coords(s[j],&c[j*D]);for(int t=0;t<k;t++)o[t]=f->rsm(dot64(c.data(),&Bm[(size_t)t*k],k));}
 F sumchk(const Poly&z)const{F r=0;for(size_t t=0;t<z.size();t++)r^=K->mul(emb(z[t]),Ss[t]);return r;}};
static Ext& ext(int L,int D,int k){lock_guard<recursive_mutex>g(cmx);static map<array<int,3>,Ext>c;auto it=c.find({L,D,k});if(it!=c.end())return it->second;auto&e=c[{L,D,k}];e.init(L,D,k);return e;}
