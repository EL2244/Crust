#include <immintrin.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <ctime>
#include <vector>
#include <complex>
using namespace std;
#include "../keccakf.h"
typedef __m512d V; typedef unsigned __int128 u128; typedef int64_t i64; typedef uint64_t u64; typedef int8_t i8; typedef uint8_t u8;
static const u64 Q=QQ; static const int D=162,LN=LOGN,NJ=1<<LN,KA=KAPPA; static const size_t NS=NJ+64,CS=(size_t)D*NS,CN=(size_t)D*NJ;
static double now(){timespec t;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t);return t.tv_sec*1e3+1e-6*t.tv_nsec;}
static u64 s0=88172645463325252ULL; static u64 rnd(){s0^=s0<<13;s0^=s0>>7;s0^=s0<<17;return s0;}
template<class T>T*al(size_t n){n=(n*sizeof(T)+63)/64*64;void*p=aligned_alloc(64,n);memset(p,0,n);return(T*)p;}
static inline u64 md(i64 x){x%=(i64)Q;return x<0?x+Q:x;} static inline double cen(u64 a){return a>Q/2?-(double)(Q-a):(double)a;}
struct K{u64 a[4];K(i64 x=0){a[0]=(u64)x<Q?x:md(x);a[1]=a[2]=a[3]=0;}bool operator==(const K&o)const{return !memcmp(a,o.a,32);}};
static inline u64 r128(u128 x){const u64 c=(1ULL<<36)-Q,m=(1ULL<<36)-1;u64 y=((u64)x&m)+(u64)(x>>36)*c;y=(y&m)+(y>>36)*c;return y>=Q?y-Q:y;}
static inline K operator+(K x,const K&y){for(int i=0;i<4;i++){x.a[i]+=y.a[i];if(x.a[i]>=Q)x.a[i]-=Q;}return x;}
static inline K operator-(K x,const K&y){for(int i=0;i<4;i++){x.a[i]+=Q-y.a[i];if(x.a[i]>=Q)x.a[i]-=Q;}return x;}
static inline K operator*(const K&x,const K&y){u128 t[7]={0};for(int i=0;i<4;i++)for(int j=0;j<4;j++)t[i+j]+=(u128)x.a[i]*y.a[j];K r;for(int i=0;i<4;i++)r.a[i]=r128(t[i]+(i<3?t[i+4]*NR:0));return r;}
static K finv(i64 x){u64 a=md(x),r=1,e=Q-2;for(;e;e>>=1,a=r128((u128)a*a))if(e&1)r=r128((u128)r*a);return K(r);}
static K eq1(K a,K b){return a*b+(K(1)-a)*(K(1)-b);}
static vector<K> eqt(const K*r,int n){vector<K>e(1,K(1));for(int b=0;b<n;b++){size_t m=e.size();e.resize(2*m);for(size_t i=0;i<m;i++){e[i+m]=e[i]*r[b];e[i]=e[i]-e[i+m];}}return e;}
#define S(x) _mm512_set1_pd(x)
#define FMA _mm512_fmadd_pd
static inline V red(V h){V mg=S(0x1.8p52),t=FMA(h,S(1.0/Q),mg)-mg;return _mm512_fnmadd_pd(t,S((double)Q),h);}
struct W{V a[4];}; // 8 K elements, centred doubles, inputs up to 2^38
static inline W operator+(const W&x,const W&y){return W{{x.a[0]+y.a[0],x.a[1]+y.a[1],x.a[2]+y.a[2],x.a[3]+y.a[3]}};}
static inline W operator-(const W&x,const W&y){return W{{x.a[0]-y.a[0],x.a[1]-y.a[1],x.a[2]-y.a[2],x.a[3]-y.a[3]}};}
static inline W rd(const W&x){return W{{red(x.a[0]),red(x.a[1]),red(x.a[2]),red(x.a[3])}};}
static inline W operator*(const W&x,const W&y){const V*a=x.a,*b=y.a;W o;V C=S(0x1.8p+92),nr=S(NR),b1=b[1]*nr,b2=b[2]*nr,b3=b[3]*nr,mg=S(0x1.8p52);
#define MAC(x,y) {V n=FMA(x,y,h);l=l+FMA(x,y,h-n);h=n;}
#define ROW(i,p0,p1,p2,p3) {V h=FMA(a[0],p0,C),l=FMA(a[0],p0,C-h);MAC(a[1],p1)MAC(a[2],p2)MAC(a[3],p3) h=h-C;V t=FMA(h+l,S(1.0/Q),mg)-mg;o.a[i]=_mm512_fnmadd_pd(t,S((double)Q),h)+l;}
ROW(0,b[0],b3,b2,b1)ROW(1,b[1],b[0],b3,b2)ROW(2,b[2],b[1],b[0],b3)ROW(3,b[3],b[2],b[1],b[0]) return o;}
static inline W sq(const W&x){const V*a=x.a;W o;V C=S(0x1.8p+92),mg=S(0x1.8p52),d0=a[0]+a[0],d1=a[1]+a[1],n2=a[2]*S(NR),n3=a[3]*S(NR),h,l;
#define ST(x,y) h=FMA(x,y,C);l=FMA(x,y,C-h);
#define EN(i) {h=h-C;V t=FMA(h+l,S(1.0/Q),mg)-mg;o.a[i]=_mm512_fnmadd_pd(t,S((double)Q),h)+l;}
 ST(a[0],a[0])MAC(d1,n3)MAC(a[2],n2)EN(0) ST(d0,a[1])MAC(a[2]+a[2],n3)EN(1) ST(d0,a[2])MAC(a[1],a[1])MAC(a[3],n3)EN(2) ST(d0,a[3])MAC(d1,a[2])EN(3) return o;}
static inline W bc(const K&k){return W{{S(cen(k.a[0])),S(cen(k.a[1])),S(cen(k.a[2])),S(cen(k.a[3]))}};}
static inline K get(const W*w,size_t i){K k;for(int a=0;a<4;a++)k.a[a]=md((i64)w[i/8].a[a][i%8]);return k;}
static inline void put(W*w,size_t i,const K&k){for(int a=0;a<4;a++)w[i/8].a[a][i%8]=cen(k.a[a]);}
static inline K hsum(const W&w){K k;for(int a=0;a<4;a++)k.a[a]=md((i64)_mm512_reduce_add_pd(red(w.a[a])));return k;}
// GF(2^162)=F2[x]/(x^162+x^81+1)
struct G{u64 a[3]={0,0,0};bool operator==(const G&o)const{return !memcmp(a,o.a,24);}};
static inline G operator+(G x,const G&y){for(int i=0;i<3;i++)x.a[i]^=y.a[i];return x;}
static inline void gmac(u64*t,const G&x,const G&y){for(int i=0;i<3;i++)for(int j=0;j<3;j++){__m128i p=_mm_clmulepi64_si128(_mm_cvtsi64_si128(x.a[i]),_mm_cvtsi64_si128(y.a[j]),0);t[i+j]^=_mm_cvtsi128_si64(p);t[i+j+1]^=_mm_extract_epi64(p,1);}}
static inline G gred(const u64*t){const u128 m=((u128)1<<81)-1;auto f=[&](int o){int w=o/64,s=o%64;u128 v=((u128)t[w+1]<<64|t[w])>>s;if(s)v|=(u128)t[w+2]<<(128-s);return v&m;};
 u128 p0=f(0)^f(243),p1=f(81),p2=f(162);p0^=p2;p1^=p2;G r;r.a[0]=p0;r.a[1]=(u64)(p0>>64)|(u64)p1<<17;r.a[2]=(u64)(p1>>47);return r;}
static inline G operator*(const G&x,const G&y){u64 t[7]={0};gmac(t,x,y);return gred(t);}
static G g1(){G o;o.a[0]=1;return o;}
static vector<G> eqg(const G*r,int n){vector<G>e(1,g1());for(int b=0;b<n;b++){size_t m=e.size();e.resize(2*m);for(size_t i=0;i<m;i++){e[i+m]=e[i]*r[b];e[i]=e[i]+e[i+m];}}return e;}
// Keccak duplex transcript, for Fiat-Shamir
struct Tr{u64 s[25]={0};int p=0;bool sq=0;
 void f(){keccak_f1600(s);}
 void ab(const void*x,size_t n){if(sq){p=0;sq=0;}const u64*w=(const u64*)x;for(size_t i=0;i<n/8;i++){s[p++]^=w[i];if(p==17){f();p=0;}}}
 u64 w(){if(!sq){s[p]^=0x1f;s[16]^=1ULL<<63;f();p=0;sq=1;}if(p==17){f();p=0;}return s[p++];}
 K k(){K r;for(int i=0;i<4;i++)r.a[i]=w()%Q;return r;} G g(){G r;r.a[0]=w();r.a[1]=w();r.a[2]=w()>>30;return r;}};
// Ajtai commit over Z[x]/(x^162+x^81+1): complex FFT at 81 primitive 243rd roots, key in LIMB limbs (one, or two of 18 bits)
typedef complex<double> cd; static cd tw[243]; static double*KEY; static u64*A0;
static inline void fft81(V*re,V*im){
#pragma clang fp contract(fast)
const V h=S(0.5),s3=S(0.86602540378443864676);
 for(int j=0;j<81;j++){V a=re[j]-h*im[j],b=s3*im[j],c=S(tw[j].real()),s=S(tw[j].imag());re[j]=a*c-b*s;im[j]=a*s+b*c;}
 for(int m=27;m>=1;m/=3)for(int b=0;b<81;b+=3*m)for(int j=0;j<m;j++){int x=b+j,y=x+m,z=y+m;V sr=re[y]+re[z],si=im[y]+im[z],dr=(re[y]-re[z])*s3,di=(im[y]-im[z])*s3,tr=re[x]-h*sr,ti=im[x]-h*si;re[x]+=sr;im[x]+=si;
  V ar=tr-di,ai=ti+dr,br=tr+di,bi=ti-dr;if(j){cd u=tw[j*81/m],v=tw[2*j*81/m];re[y]=ar*S(u.real())-ai*S(u.imag());im[y]=ar*S(u.imag())+ai*S(u.real());re[z]=br*S(v.real())-bi*S(v.imag());im[z]=br*S(v.imag())+bi*S(v.real());}else{re[y]=ar;im[y]=ai;re[z]=br;im[z]=bi;}}}
static inline void ifft81(V*re,V*im){const V h=S(0.5),s3=S(0.86602540378443864676);
 for(int m=1;m<=27;m*=3)for(int b=0;b<81;b+=3*m)for(int j=0;j<m;j++){int x=b+j,y=x+m,z=y+m;cd u=tw[j*81/m],v=tw[2*j*81/m];V ar=re[y]*S(u.real())+im[y]*S(u.imag()),ai=im[y]*S(u.real())-re[y]*S(u.imag()),br=re[z]*S(v.real())+im[z]*S(v.imag()),bi=im[z]*S(v.real())-re[z]*S(v.imag());
  V sr=ar+br,si=ai+bi,dr=(ar-br)*s3,di=(ai-bi)*s3,tr=re[x]-h*sr,ti=im[x]-h*si;re[x]+=sr;im[x]+=si;re[y]=tr+di;im[y]=ti-dr;re[z]=tr-di;im[z]=ti+dr;}
 for(int j=0;j<81;j++){V c=S(tw[j].real()/81),s=S(tw[j].imag()/81),a=re[j]*c+im[j]*s,b=(im[j]*c-re[j]*s)/s3;re[j]=a+h*b;im[j]=b;}}
static const int RL=LIMB*KA,JB=16;
static void setup(){for(int i=0;i<243;i++)tw[i]=polar(1.0,2*M_PI*i/243);KEY=al<double>(CS*RL);A0=al<u64>(CS*KA);Tr t;t.ab("key.....",8);for(size_t i=0;i<CS*KA;i++)A0[i]=t.w()%Q;
 V re[81],im[81];for(int r=0;r<RL;r++)for(int j=0;j<NJ;j+=8){for(int c=0;c<D;c++)for(int l=0;l<8;l++){i64 v=cen(A0[((size_t)(r/LIMB)*NJ+j+l)*D+c]),lo=((v+131072)&262143)-131072;(c<81?re[c]:im[c-81])[l]=LIMB==1?v:r&1?(v-lo)>>18:lo;}
  fft81(re,im);for(int s=0;s<81;s++)for(int l=0;l<8;l++){double*o=KEY+(((size_t)((j+l)/JB)*81+s)*JB+(j+l)%JB)*RL*2+r*2;o[0]=re[s][l];o[1]=im[s][l];}}}
template<int R,int N>static inline void gemm(const double*k,const V*x,V*acc){V c[4*R];for(int i=0;i<4*R;i++)c[i]=acc[i];
 for(int j=0;j<JB;j++){V r0=x[j*4],i0=x[j*4+1],r1=x[j*4+2],i1=x[j*4+3];
#pragma GCC unroll 6
 for(int r=0;r<R;r++){V a=S(k[j*RL*2+2*r]),b=S(k[j*RL*2+2*r+1]);c[4*r]=_mm512_fnmadd_pd(b,i0,FMA(a,r0,c[4*r]));c[4*r+1]=FMA(b,r0,FMA(a,i0,c[4*r+1]));if(N==1)continue;c[4*r+2]=_mm512_fnmadd_pd(b,i1,FMA(a,r1,c[4*r+2]));c[4*r+3]=FMA(b,r1,FMA(a,i1,c[4*r+3]));}}
 for(int i=0;i<4*R;i++)acc[i]=c[i];}
static double maxerr=0;
// cols[i]: [coef][j] int8 ; out[i][row][coef]
static void commit(i8*const*cols,int n,u64*out){static V*X=al<V>(81*JB*4),*acc=al<V>(81*RL*4);static i8*zero=al<i8>(CS);alignas(64) static i8 tmp[D*256];
 for(int g=0;g<n;g+=16){memset(acc,0,81*RL*256);int nh=n-g>8?2:1;if(nh==1)memset(X,0,81*JB*256);
  for(int jb=0;jb<NJ;jb+=JB){for(int c=0;c<D;c++){__m128i a[16],b[16];for(int i=0;i<16;i++)a[i]=_mm_load_si128((__m128i*)((g+i<n?cols[g+i]:zero)+c*NS+jb));
    for(int p=0;p<4;p++){for(int i=0;i<8;i++){b[2*i]=_mm_unpacklo_epi8(a[i],a[i+8]);b[2*i+1]=_mm_unpackhi_epi8(a[i],a[i+8]);}memcpy(a,b,256);}memcpy(tmp+c*256,a,256);}
   for(int j=0;j<JB;j++)for(int h=0;h<nh;h++){V re[81],im[81];for(int c=0;c<81;c++){re[c]=_mm512_cvtepi32_pd(_mm256_cvtepi8_epi32(_mm_loadl_epi64((__m128i*)(tmp+c*256+j*16+h*8))));im[c]=_mm512_cvtepi32_pd(_mm256_cvtepi8_epi32(_mm_loadl_epi64((__m128i*)(tmp+(c+81)*256+j*16+h*8))));}
    fft81(re,im);for(int s=0;s<81;s++){X[(s*JB+j)*4+2*h]=re[s];X[(s*JB+j)*4+2*h+1]=im[s];}}
   for(int s=0;s<81;s++){const double*k=KEY+((size_t)(jb/JB)*81+s)*JB*RL*2;constexpr int nb=(RL+5)/6,R1=(RL+nb-1)/nb,R2=RL-R1*(nb-1);for(int b=0;b<nb;b++){int r=b*R1;(b<nb-1?(nh==2?gemm<R1,2>:gemm<R1,1>):(nh==2?gemm<R2,2>:gemm<R2,1>))(k+2*r,X+s*JB*4,acc+(s*RL+r)*4);}}}
  for(int r=0;r<KA;r++)for(int h=0;h<nh;h++){V re[2][81],im[2][81];for(int l=0;l<LIMB;l++){for(int s=0;s<81;s++){re[l][s]=acc[(s*RL+LIMB*r+l)*4+2*h];im[l][s]=acc[(s*RL+LIMB*r+l)*4+2*h+1];}ifft81(re[l],im[l]);}
   for(int c=0;c<D;c++){V lo=c<81?re[0][c]:im[0][c-81],hi=c<81?re[1][c]:im[1][c-81],a=_mm512_roundscale_pd(lo,0),b=_mm512_roundscale_pd(hi,0);maxerr=fmax(maxerr,_mm512_reduce_max_pd(_mm512_abs_pd(lo-a)));if(LIMB>1)maxerr=fmax(maxerr,_mm512_reduce_max_pd(_mm512_abs_pd(hi-b)));V v=LIMB==1?red(a):red(FMA(red(red(b)*S(512)),S(512),a));for(int l=0;l<8;l++)if(g+8*h+l<n)out[((size_t)(g+8*h+l)*KA+r)*D+c]=v[l]<0?(i64)v[l]+Q:(i64)v[l];}}}}
