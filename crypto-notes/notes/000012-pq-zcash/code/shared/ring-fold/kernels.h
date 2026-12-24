#include "arith.h"
// T[j]=sum_coef cf[coef]*s[coef][j]
static void contract(const i8*s,const K*cf,W*T){alignas(64) static double c[D*4];for(int i=0;i<D;i++)for(int a=0;a<4;a++)c[i*4+a]=cen(cf[i].a[a]);
 for(int j=0;j<NJ;j+=32){V a[16];for(int i=0;i<16;i++)a[i]=S(0);for(int i=0;i<D;i++){V x[4];for(int u=0;u<4;u++)x[u]=_mm512_cvtepi32_pd(_mm256_cvtepi8_epi32(_mm_loadl_epi64((__m128i*)(s+i*NS+j+8*u))));
  for(int l=0;l<4;l++){V w=S(c[i*4+l]);for(int u=0;u<4;u++)a[u*4+l]=FMA(w,x[u],a[u*4+l]);}}for(int u=0;u<4;u++)for(int l=0;l<4;l++)T[j/8+u].a[l]=red(a[u*4+l]);}}
static void evalV(const i8*s,const W*e,K*o,int nj=NJ){for(int c=0;c<D;c+=3){W a[3];memset(a,0,sizeof a);for(int j=0;j<nj;j+=8)for(int u=0;u<3;u++){V x=_mm512_cvtepi32_pd(_mm256_cvtepi8_epi32(_mm_loadl_epi64((__m128i*)(s+(c+u)*NS+j))));for(int l=0;l<4;l++)a[u].a[l]=FMA(x,e[j/8].a[l],a[u].a[l]);}for(int u=0;u<3;u++)o[c+u]=hsum(a[u]);}}
static void tr64(u64*rows){static const u64 clear[6]={~0ULL/3,~0ULL/5,~0ULL/17,~0ULL/257,~0ULL/65537,~0ULL>>32};for(int pass=5;pass>=0;pass--)for(int p=0,h=1<<pass;p<32;p++){u64*lo=rows+p+(p&-h),d=(lo[0]>>h^lo[h])&clear[pass];lo[0]^=d<<h;lo[h]^=d;}}
static void parity(const i8*s,G*o,int nj=NJ){for(int j=0;j<nj;j+=64)for(int w=0;w<3;w++){u64 a[64];for(int c=0;c<64;c++)a[c]=w*64+c<D?_mm512_test_epi8_mask(_mm512_load_si512(s+(w*64+c)*NS+j),_mm512_set1_epi8(1)):0;tr64(a);for(int l=0;l<64;l++)o[j+l].a[w]=a[l];}}
static G dotg(const G*x,const G*e,int nj=NJ){__m128i t0={},t1={},t2={},t3={},t4={};for(int j=0;j<nj;j++){__m128i a=_mm_loadu_si128((__m128i*)x[j].a),b=_mm_loadu_si128((__m128i*)e[j].a),c=_mm_cvtsi64_si128(x[j].a[2]),d=_mm_cvtsi64_si128(e[j].a[2]);
#define CM _mm_clmulepi64_si128
 t0^=CM(a,b,0);t1^=CM(a,b,1)^CM(a,b,16);t2^=CM(a,b,17)^CM(a,d,0)^CM(c,b,0);t3^=CM(a,d,1)^CM(c,b,16);t4^=CM(c,d,0);}
 u64 t[7]={(u64)t0[0],(u64)(t0[1]^t1[0]),(u64)(t1[1]^t2[0]),(u64)(t2[1]^t3[0]),(u64)(t3[1]^t4[0]),(u64)t4[1],0};return gred(t);}
// z=sum c_i s_i ; c[i][162] ternary; ck[i] = terms per sign between flushes of the int8 accumulator; columns taken FB at a time (L1)
#ifndef FB
#define FB 2
#endif
static void fold(i8*const*s,int n,const i8*c,int16_t*z,const int*ck=0,const int*nr=0){alignas(64) static __m512i buf[FB*178],lo[324],hi[324];static u8 L[200][2][D],F[200][2][D+1];
 for(int i=0;i<n;i++)for(int g=0;g<2;g++){int m=0;for(int p=0;p<D;p++){F[i][g][p]=m;if(c[i*D+p]==1-2*g)L[i][g][m++]=p;}F[i][g][D]=m;}
 for(int j=0;j<NJ;j+=64){memset(lo,0,sizeof lo);memset(hi,0,sizeof hi);for(int i0=0;i0<n;i0+=FB){int i1=min(n,i0+FB);for(int i=i0;i<i1;i++)if(!nr||j<nr[i])for(int t=0;t<D;t++){buf[(i-i0)*178+8+t]=_mm512_load_si512(s[i]+t*NS+j);_mm_prefetch((char*)(s[i]+t*NS+j+64),_MM_HINT_T1);}
  for(int t=0;t<324;t+=9){__m512i x[9],y[9];for(int u=0;u<9;u++){x[u]=lo[t+u];y[u]=hi[t+u];}int p0=max(0,t-161),p1=min(D,t+9);
   for(int i=i0;i<i1;i++)if(!nr||j<nr[i]){const __m512i*B=buf+(i-i0)*178+8+t;int a0=F[i][0][p0],a1=F[i][0][p1],b0=F[i][1][p0],b1=F[i][1][p1],q=ck?ck[i]:42;
    while(a0<a1||b0<b1){__m512i a[9];for(int u=0;u<9;u++)a[u]=_mm512_setzero_si512();int qa=q,qb=q;if(q<0){qa=min(-q,a1-a0);qb=-q-qa;}
     for(int e=min(a1,a0+qa);a0<e;a0++){const __m512i*b=B-L[i][0][a0];for(int u=0;u<9;u++)a[u]=_mm512_add_epi8(a[u],b[u]);}
     for(int e=min(b1,b0+qb);b0<e;b0++){const __m512i*b=B-L[i][1][b0];for(int u=0;u<9;u++)a[u]=_mm512_sub_epi8(a[u],b[u]);}
     for(int u=0;u<9;u++){x[u]=_mm512_add_epi16(x[u],_mm512_srai_epi16(_mm512_slli_epi16(a[u],8),8));y[u]=_mm512_add_epi16(y[u],_mm512_srai_epi16(a[u],8));}}}
   for(int u=0;u<9;u++){lo[t+u]=x[u];hi[t+u]=y[u];}}}
  for(int t=0;t<D;t++){__m512i a=_mm512_sub_epi16(lo[t],lo[162+t%81]),b=_mm512_sub_epi16(hi[t],hi[162+t%81]);if(t<81){a=_mm512_add_epi16(a,lo[243+t]);b=_mm512_add_epi16(b,hi[243+t]);}
   __m512i l=_mm512_unpacklo_epi16(a,b),h=_mm512_unpackhi_epi16(a,b);_mm512_store_si512(z+t*NS+j,_mm512_permutex2var_epi64(l,_mm512_set_epi64(11,10,3,2,9,8,1,0),h));_mm512_store_si512(z+t*NS+j+32,_mm512_permutex2var_epi64(l,_mm512_set_epi64(15,14,7,6,13,12,5,4),h));}}}
// commit of few columns: FFT lanes over rows j, product lanes over key rows; inverse FFT every 128 rows (keeps the error small for wide digits); rows >= nj are zero
static double maxerr2=0;
template<int N>static void commitT(i8*const*cols,u64*out,int nj){constexpr int nv=(2*RL+7)/8;alignas(64) static V X[N][2][2][81],acc[81][N][2][nv];static V sum[N][(RL+7)/8][D];memset(sum,0,sizeof sum);memset(acc,0,sizeof acc);const __mmask8 lm=(2*RL)%8?(1<<(2*RL)%8)-1:255;
 for(int jb=0;jb<nj;jb+=JB){for(int n=0;n<N;n++)for(int h=0;h<2;h++){V*re=X[n][h][0],*im=X[n][h][1];const i8*p=cols[n]+jb+8*h;for(int c=0;c<81;c++){re[c]=_mm512_cvtepi32_pd(_mm256_cvtepi8_epi32(_mm_loadl_epi64((__m128i*)(p+c*NS))));im[c]=_mm512_cvtepi32_pd(_mm256_cvtepi8_epi32(_mm_loadl_epi64((__m128i*)(p+(c+81)*NS))));}fft81(re,im);}
  for(int s=0;s<81;s++){const double*k=KEY+((size_t)(jb/JB)*81+s)*JB*RL*2;V c[N][2][nv];memcpy(c,acc[s],sizeof c);
   for(int j=0;j<JB;j++){V a[nv];for(int v=0;v<nv;v++)a[v]=_mm512_maskz_loadu_pd(v==nv-1?lm:255,k+j*RL*2+8*v);_mm_prefetch((char*)(k+j*RL*2+JB*RL*8),_MM_HINT_T0);_mm_prefetch((char*)(k+j*RL*2+JB*RL*8+8),_MM_HINT_T0);
    for(int n=0;n<N;n++){V r=S(((double*)&X[n][j/8][0][s])[j%8]),i=S(((double*)&X[n][j/8][1][s])[j%8]);for(int v=0;v<nv;v++){c[n][0][v]=FMA(a[v],r,c[n][0][v]);c[n][1][v]=FMA(a[v],i,c[n][1][v]);}}}
   memcpy(acc[s],c,sizeof c);}
  if((jb+JB)%128==0||jb+JB>=nj){for(int n=0;n<N;n++)for(int g=0;g<(RL+7)/8;g++){V re[81],im[81];const __m512i ev=_mm512_set_epi64(14,12,10,8,6,4,2,0),od=_mm512_set_epi64(15,13,11,9,7,5,3,1);
    for(int s=0;s<81;s++){V*p=acc[s][n][0],*q=acc[s][n][1],p1=2*g+1<nv?p[2*g+1]:S(0),q1=2*g+1<nv?q[2*g+1]:S(0);re[s]=_mm512_permutex2var_pd(p[2*g],ev,p1)-_mm512_permutex2var_pd(q[2*g],od,q1);im[s]=_mm512_permutex2var_pd(p[2*g],od,p1)+_mm512_permutex2var_pd(q[2*g],ev,q1);}
    ifft81(re,im);V er=S(0);for(int c=0;c<D;c++){V l=c<81?re[c]:im[c-81],a=_mm512_roundscale_pd(l,0);er=_mm512_max_pd(er,_mm512_abs_pd(l-a));sum[n][g][c]+=red(a);}maxerr2=fmax(maxerr2,_mm512_reduce_max_pd(er));}memset(acc,0,sizeof acc);}}
 for(int n=0;n<N;n++)for(int r=0;r<KA;r++)for(int c=0;c<D;c++)out[((size_t)n*KA+r)*D+c]=LIMB==1?md((i64)sum[n][r/8][c][r%8]):md((i64)sum[n][r/4][c][2*r%8]+(i64)(md((i64)sum[n][r/4][c][2*r%8+1])<<18));}
// rows = total filled rows over the n columns
static void commitN(i8*const*cols,int n,u64*out,int rows){int full=min(n,rows/NJ),i=0;if(full<n&&(rows%NJ)*2>NJ&&n>1)full++;for(;i<full;){int m=min(3,full-i);(m==3?commitT<3>:m==2?commitT<2>:commitT<1>)(cols+i,out+(size_t)i*KA*D,NJ);i+=m;}
 for(;i<n;i++)commitT<1>(cols+i,out+(size_t)i*KA*D,max(JB,min(NJ,(rows-i*NJ+JB-1)/JB*JB)));}
// 4x4 transposes in both halves: r[i]=(elt i | elt i+4) <-> SoA
static inline W t44(V a,V b,V c,V d){V p=_mm512_unpacklo_pd(a,b),q=_mm512_unpackhi_pd(a,b),r=_mm512_unpacklo_pd(c,d),s=_mm512_unpackhi_pd(c,d);__m512i i=_mm512_set_epi64(13,12,5,4,9,8,1,0),j=_mm512_set_epi64(15,14,7,6,11,10,3,2);
 return W{{_mm512_permutex2var_pd(p,i,r),_mm512_permutex2var_pd(q,i,s),_mm512_permutex2var_pd(p,j,r),_mm512_permutex2var_pd(q,j,s)}};}
static inline W ga8(const u8*x,const __m256d*t){V r[4];for(int i=0;i<4;i++)r[i]=_mm512_insertf64x4(_mm512_castpd256_pd512(t[x[2*i]]),t[x[2*i+8]],1)+_mm512_insertf64x4(_mm512_castpd256_pd512(t[256+x[2*i+1]]),t[256+x[2*i+9]],1);return t44(r[0],r[1],r[2],r[3]);}
// Rng(d)=(d^2-d-1)^2-1 ; g[X]+=w*Rng(a+X(b-a)), X=0..4 from coefficient form
// x=2d-1: 16 Rng=x^4-10x^2+9 ; coefficient 1 is recovered from the running claim
static inline void rng5(const W&a,const W&b,const W&w,W*g){W x=a+a,d=b-a;x.a[0]-=S(1);W P=sq(x),R=sq(d),M=x*d,wR=w*R,u=P,v=P;u.a[0]-=S(5);v=P+P+P;v.a[0]-=S(5);W z=sq(u);z.a[0]-=S(16);
 g[0]=g[0]+w*z;g[2]=g[2]+wR*v;g[3]=g[3]+wR*M;g[4]=g[4]+wR*R;}
static void fin(W*g,K*o){o[0]=hsum(g[0])*finv(16);o[1]=K();o[2]=hsum(g[2])*finv(2);o[3]=hsum(g[3])*K(2);o[4]=hsum(g[4]);}
static K kinv(K x){K c=x;c.a[1]=md(-(i64)x.a[1]);c.a[3]=md(-(i64)x.a[3]);K n=x*c,e=n;e.a[2]=md(-(i64)n.a[2]);return c*e*finv((n*e).a[0]);}
// rows x m array, pairs (r, r+rows/2); weight rw[r]*lw[i]; coefficients out
static void rround(const W*A,int rows,int m,const W*lw,const K*rw,K*o){int h=rows/2;for(int i=0;i<5;i++)o[i]=K();W G6[6];memset(G6,0,sizeof G6);
 for(int r=0;r<h;r++){const W*a=A+(size_t)r*m,*b=a+(size_t)h*m;if(m==1){rng5(*a,*b,lw[0]*bc(rw[r]),G6);continue;}W g[6];memset(g,0,sizeof g);for(int i=0;i<m;i++)rng5(a[i],b[i],lw[i],g);W x=bc(rw[r]);for(int i=0;i<6;i++)G6[i]=G6[i]+rd(g[i])*x;}fin(G6,o);}
static void bnd(W*A,size_t h,K r){W x=bc(r);for(size_t i=0;i<h;i++)A[i]=rd(A[i]+(A[i+h]-A[i])*x);}
static void lround(const W*A,const W*B,size_t h,K*o){W g[3];memset(g,0,sizeof g);for(size_t i=0;i<h;i++){g[0]=g[0]+A[i]*B[i];g[1]=g[1]+A[i+h]*B[i+h];g[2]=g[2]+(A[i+h]-A[i])*(B[i+h]-B[i]);}K a=hsum(g[0]),b=hsum(g[1]),c=hsum(g[2]);o[0]=o[0]+a;o[1]=o[1]+b-a-c;o[2]=o[2]+c;}
static K Rng(K d){K u=d*(d-K(1));return u*(u-K(2));}

#ifdef IFMA
typedef __m512i I;struct Wi{I a[4];};
#define IS(x) _mm512_set1_epi64(x)
#define IM(h,l,x,y) {h=_mm512_madd52hi_epu64(h,x,y);l=_mm512_madd52lo_epu64(l,x,y);}
static inline I ir(I h,I l){I y=_mm512_madd52lo_epu64(_mm512_srli_epi64(l,14),h,IS(1388));return _mm512_madd52lo_epu64(y&IS((1ULL<<36)-1),_mm512_srli_epi64(y,36),IS(347));}
struct Sh{I a[4],n[4];Sh(const Wi&x){for(int i=0;i<4;i++){a[i]=_mm512_slli_epi64(x.a[i],14);n[i]=a[i]+a[i];}}};
static inline void imac(I*h,I*l,const Sh&s,const Wi&y){for(int i=0;i<4;i++)for(int j=0;j<4;j++)IM(h[(i+j)&3],l[(i+j)&3],(i+j>3?s.n[i]:s.a[i]),y.a[j])}
static inline Wi imul(const Sh&s,const Wi&y){I h[4]={},l[4]={};imac(h,l,s,y);return Wi{{ir(h[0],l[0]),ir(h[1],l[1]),ir(h[2],l[2]),ir(h[3],l[3])}};}
static inline Wi isq(const Wi&x){I h[4]={},l[4]={},s[4];const I*a=x.a;for(int i=0;i<4;i++)s[i]=_mm512_slli_epi64(a[i],14);I d1=a[1]+a[1],d2=a[2]+a[2],d3=a[3]+a[3],q3=d3+d3;
 IM(h[0],l[0],s[0],a[0])IM(h[0],l[0],s[1],q3)IM(h[0],l[0],s[2],d2)IM(h[1],l[1],s[0],d1)IM(h[1],l[1],s[2],q3)IM(h[2],l[2],s[0],d2)IM(h[2],l[2],s[1],a[1])IM(h[2],l[2],s[3],d3)IM(h[3],l[3],s[0],d3)IM(h[3],l[3],s[1],d2)return Wi{{ir(h[0],l[0]),ir(h[1],l[1]),ir(h[2],l[2]),ir(h[3],l[3])}};}
static inline I cs(I x){return _mm512_min_epu64(x,x-IS(Q));}
static inline Wi toI(const W&w){Wi o;for(int i=0;i<4;i++){I x=_mm512_cvtpd_epi64(w.a[i]);o.a[i]=_mm512_min_epu64(x,x+IS(Q));}return o;} // |w|<q -> [0,q)
static inline Wi dif(const Wi&a,const Wi&b){Wi d;for(int i=0;i<4;i++){I x=b.a[i]-a.a[i];d.a[i]=_mm512_min_epu64(x,x+IS(Q));}return d;}
static inline void irng(const Wi&a,const Wi&b,const Wi&w,I*h,I*l){Wi d=dif(a,b),x;for(int i=0;i<4;i++)x.a[i]=a.a[i]+a.a[i];x.a[0]+=IS(Q-1);Wi P=isq(x),R=isq(d),M=imul(Sh(d),x);Sh sw(w),wR(imul(sw,R));Wi v;for(int i=0;i<4;i++)v.a[i]=P.a[i]+P.a[i]+P.a[i];v.a[0]+=IS(Q-5);P.a[0]+=IS(Q-5);Wi z=isq(P);z.a[0]+=IS(Q-16);
 imac(h,l,sw,z);imac(h+4,l+4,wR,v);imac(h+8,l+8,wR,M);imac(h+12,l+12,wR,R);}
static inline Wi ibind(const Wi&a,const Wi&b,const Sh&r){Wi o=imul(r,dif(a,b));for(int i=0;i<4;i++)o.a[i]=cs(cs(o.a[i]+a.a[i]));return o;}
template<class F>static void iround(F A,int h,int m,const Wi*lw,const K*rw,K*o){K s[4];for(int r=0;r<h;r++){I H[16]={},L[16]={};for(int i=0;i<m;i++)irng(A((size_t)r*m+i),A((size_t)(r+h)*m+i),lw[i],H,L);
  for(int u=0;u<4;u++){K k;for(int c=0;c<4;c++)k.a[c]=r128((u128)_mm512_reduce_add_epi64(H[u*4+c])*1388+_mm512_reduce_add_epi64(_mm512_srli_epi64(L[u*4+c],14)));s[u]=s[u]+k*rw[r];}}
 o[0]=s[0]*finv(16);o[2]=s[1]*finv(2);o[3]=s[2]*K(2);o[4]=s[3];}
#endif
