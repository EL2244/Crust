// prover.cpp: prover program pin (resident); test and seeded builds: circuit shape witnesses n out [first fresh value], with env PROG, PIN for the check before release. env HUGE: huge pages
extern "C"{
#include "field.h"
}
#include "field8.h"
#include <x86intrin.h>
#include "layout.h"
#include "keccak8.h"
#include "kernels.h"
#include "keccak_search.h"
#include <omp.h>
#include "codec.h"
extern "C" void b3(void*,size_t,const void*,size_t);
#define SS static __attribute__((section("wz,\"aw\",@nobits#"))) // cleared after every proof
extern u8 __start_wz[],__stop_wz[];static u8*AR_[16][2]={__start_wz,__stop_wz};static int na_,try_,why_;static void*arena(size_t n){static u8*p,*e;n=(n+4095&~4095)+192;if(p+n>e||!p){size_t m=std::max(n,(size_t)256<<20);p=(u8*)mmap(0,m+(2<<20),3,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);p+=-(u64)p&(2<<20)-1;e=p+m;if(++na_>15)abort();AR_[na_][0]=p;if(getenv("HUGE"))madvise(p,m,MADV_HUGEPAGE);}return(AR_[na_][1]=p+=n)-n;} // zero pages, touched on first use
#define big arena
#define finv fqi
#define fsn fqn
static int grind(u64*x,int g,u64*y){V t[25],k=_mm512_set1_epi64((1<<g%64)-1);for(int i=0;i<25;i++)t[i]=_mm512_set1_epi64(x[i]);u32 e=g>63?0xfff00000:32<<g,b=e,nx=0; // least nonce; blocks of 2,048 go to all threads
_Pragma("omp parallel if(g>12)")
for(u32 a;(a=__atomic_fetch_add(&nx,2048,0))<__atomic_load_n(&b,0);)for(u32 c=a;c<a+2048;c+=8){V s[25];int z=kn8(t,t[TL]+c+_mm512_setr_epi64(0,1,2,3,4,5,6,7),k,255,s);for(;z&&g>63;z&=z-1){u64 o[25];for(int i=6;i<TL;i++)o[i]=s[i][__builtin_ctz(z)];if(upok(o))break;}if(z){z=__builtin_ctz(z);
_Pragma("omp critical")
if(c+z<b){__atomic_store_n(&b,c+z,0);for(int i=0;i<25;i++)y[i]=s[i][z];}break;}}x[TL]+=b;return b<e;}
static u64 st[4],*MS,*MP,*TR[24],tm_[24],t0,CO[25],CODE[4]={CODEID};static int stp,pc,ng,EO,NP_;static u8*wp;SS F pad[1024],pw[1024],v;static V*TB,*WT,*GP,*BUF;static E*GAM;
#ifdef HOOKS
static int cheat,rk_mode,nof,XF=getenv("X")?atoi(getenv("X")):0;
#else
enum{cheat,rk_mode=0,nof=0,XF=0};
#endif
static u8*po[1024],*rec0;static F e0[4];static int pass1;static int ch1,ch2;static u64 rkc[256][25],*rkr;static int rkn; // test hooks: cheats (env CHEAT, STEP; SELF: through the check before release; X: what the cheat adjusts, 1 h, 2 test row, 4 helper values, 8 second h, 16 inverse hint, 32 one more symbol in B, 64 tags of A and B swapped), FAIL failed tries; rank test (fixed coins, given randomness)
#define LA(i) {u64 q_=nanos();tm_[i]+=q_-t0;t0=q_;}
#define CI(i) (*(F*)(CO+4+2*(i)))
static int step(const void*m,int nb,int g,int out,int lag=0){int n=(nb+7)/8,k=nblk(n)+lag;u64 x[25]__attribute__((aligned(64)));if(out){memmove(wp,m,nb);if(cheat==9&&rkn==ch1)wp[ch2%nb]^=1;m=wp;wp+=nb;}
 for(int j=0;j<k;j++){memcpy(x,st,32);memset(x+4,0,168);memcpy(x+4,(u8*)m+8*ML*j,std::max(0,std::min(8*ML,nb-8*ML*j)));x[TL]=TAG(1,stp++);if(g&&j==k-1){if(rk_mode>g/64||cheat==23&&g==gz())kf(x,CO);else if(!grind(x,g,CO))return 0;memcpy(wp,x+TL,4);wp+=4;}else kf(x,CO);memcpy(st,CO,32);}
 if(rk_mode==2)memcpy(CO,rkc[rkn],200),memcpy(st,CO,32);else memcpy(rkc[rkn],CO,200);rkn++;return 1;}
#define ST(m,n,g) if(!step(m,n,g,1))return 0
// halving on (A; B), lo part h, hi part n; A by x, B by 1/x
static int rH(F*A,F*B,long h,long n,F&x,F&xi){F c[2]={fdot(A,B+h,n)^pad[pc],fdot(A+h,B,n)^pad[pc+1]};po[pc]=wp;po[pc+1]=wp+16;if(cheat==3&&stp==ch1)c[0]^=F1;ST(c,32,gb(2));x=CI(0);if(fz(x))return 0;xi=finv(x);v^=fm(pw[pc]=xi,c[0])^fm(pw[pc+1]=x,c[1]);pc+=2;axpy(A,x,A+h,n);axpy(B,xi,B+h,n);return 1;}
static int rR(F*A,F*B,long u,int b,long n,F*x,F*xi){while(b){if(!ar||b&1){long h=u<<--b;if(!rH(A,B,h,n-h,*x++,*xi++))return 0;n=h;continue;}long h=u<<(b-=2),e[4];F c[7]={};for(int d=0;d<4;d++)e[d]=std::max(0L,std::min(h,n-d*h));for(int d=0;d<16;d++)if(d%5)c[3+d%4-d/4]^=fdot(B+d/4*h,A+d%4*h,std::min(e[d/4],e[d%4]));memmove(c+3,c+4,48);for(int i=0;i<6;i++)c[i]^=pad[pc+i],po[pc+i]=wp+16*i;ST(c,96,gb(6)); // b index bits of unit u, n entries filled
  F*w=pw+pc;if(fz(x[1]=w[3]=CI(0)))return 0;w[5]=fm(x[0]=w[4]=fs(w[3]),w[3]);xi[1]=w[2]=finv(w[3]);w[0]=fm(xi[0]=w[1]=fs(w[2]),w[2]);v^=dot(w,c,6);pc+=6;for(int d=1;d<4;d++)axpy(A,w[2+d],A+d*h,e[d]),axpy(B,w[3-d],B+d*h,e[d]);x+=2;xi+=2;n=h;}return 1;}
static void mono(F*o,const F*x,int k){o[0]=F1;for(int b=0;b<k;b++)memset(o+(1<<b),0,16<<b),axpy(o+(1<<b),x[k-1-b],o,1<<b);} // x[0] on the top bit
AI void bit8(V*a,V w,const u64*M){V x=AF(IDT,PB(w));U_ for(int o=0;o<16;o++)a[o]^=AF(x,_mm512_set1_epi64(M[o]));}AI void m8r(u64*M,const F*g){V a=VL(g+4),b=VL(g);F c[8];VS(c,_mm512_shuffle_i64x2(a,a,0x1b));VS(c+4,_mm512_shuffle_i64x2(b,b,0x1b));m8(c,(V*)M,(V*)M+1);} // a[o] byte z += byte o of sum_i g_i (bit z of word i)
AI void pl2e(E*o,V*a){t8(a);t8(a+8);U_ for(int i=0;i<8;i++)o[i]={PB(a[i]),PB(a[8+i])};}template<int n>AI E apl(const u64*x,const V*M){V l=ZE,h=ZE;U_ for(int y=0;y<n;y+=2){V a=_mm512_set1_epi64(x[y]),b=_mm512_set1_epi64(x[y+1]);l=vx3(l,AF(a,M[2*y]),AF(b,M[2*y+2]));h=vx3(h,AF(a,M[2*y+1]),AF(b,M[2*y+3]));}return{PB(l),PB(h)};} // F2-linear map of n byte planes
#define TBL(t,l,o,c) (TB+((long)(o)*12352+(t)*64+(c)))
AI void em4(V*x,int t,int eo,int ck,int i,int l0,int l1,V*d){V y[4];U_ for(int q=0;q<4;q++)y[q]=PB(AF(IDT,x[q]));for(int l=l0;l<l1;l++){V ix=_mm512_add_epi64(_mm512_setr_epi64(0,4,8,12,0,4,8,12),_mm512_set1_epi64(l)),z=_mm512_mask_blend_epi64(0xf0,_mm512_permutex2var_epi64(y[0],ix,y[1]),_mm512_permutex2var_epi64(y[2],ix,y[3]));if(d)*d=z;else TBL(t,l,eo,ck)[193*i]=z;}}
#define S32(x) _mm512_set1_epi32(x)
#define S64(x) _mm512_set1_epi64(x)
#define SHR(a,b) _mm512_shrdi_epi64(a,b,32)
template<int l>static int trace(int eo,int i){long of[8];int mk=0;for(int e=0;e<8;e++){int I=64*(8*eo+e)+i;mk|=(I<NB)<<e;of[e]=80L*I;}V ix=VL(of),w[NWD],*W=WT+(long)eo*NWD*65+i;for(int j=IO0;j<71;j++)w[j]=l<3?PB(W[j*65]):_mm512_mask_i64gather_epi64(ZE,mk,ix,MS+j,8);
 V lf=w[JLF],one=_mm512_srai_epi64(_mm512_slli_epi64(lf,7),63),a[2]={w[JK],w[JK+1]},b[2]={w[JK+2],w[JK+3]},c[2]={one&S64(IV4[0]|(u64)IV4[1]<<32),one&S64(IV4[2]|(u64)IV4[3]<<32)},d[2]={w[JT],lf&S64(0xff000000ff)},ac[2]={ZE,ZE},t;
 for(int hr=0;hr<14;hr++){V A[12],B[12],C[16],Kk[12];if(hr&1)t=SHR(b[0],b[1]),b[1]=SHR(b[1],b[0]),b[0]=t,std::swap(c[0],c[1]),t=SHR(d[1],d[0]),d[1]=SHR(d[0],d[1]),d[0]=t;
  for(int k=0;k<2;k++){const u8*s=SC[hr/2]+8*(hr&1)+4*k;auto pr=[&](int u,int z){V p=w[JM+u/2],q=w[JM+z/2];return _mm512_mask_blend_epi32(0xaaaa,u&1?_mm512_srli_epi64(p,32):p,z&1?q:_mm512_slli_epi64(q,32));};
   auto ad=[&](int j,V p,V r){V o=_mm512_add_epi32(p,r);if(cheat==1&&hr==ch1&&j==ch2&&i==7&&!k)o^=S64(1<<hr)&one;V q=vx3(o,p,r);j=k+2*j;Kk[j]=q;A[j]=(p^q)&S32(0x7fffffff);B[j]=(r^q)&S32(0x7fffffff);C[j]=_mm512_srli_epi32(q,1);return o;};
   a[k]=ad(1,ad(0,a[k],b[k]),pr(s[0],s[2]));d[k]=_mm512_ror_epi32(d[k]^a[k],16);c[k]=ad(2,c[k],d[k]);b[k]=_mm512_ror_epi32(b[k]^c[k],12);a[k]=ad(4,ad(3,a[k],b[k]),pr(s[1],s[3]));d[k]=_mm512_ror_epi32(d[k]^a[k],8);c[k]=ad(5,c[k],d[k]);t=b[k]^c[k];C[12+k]=_mm512_ror_epi32(t,8)&S32(0x77777777);C[14+k]=ZE;t=b[k]=_mm512_ror_epi32(t,7);
   for(int j=0;j<6;j++)Kk[k+2*j]=Kk[k+2*j]&S32(~1)|_mm512_srli_epi32(t,4*j)&S32(1);ac[k]|=_mm512_slli_epi32(_mm512_srli_epi32(t,24)&S32(1)|_mm512_srli_epi32(t,27)&S32(2),2*hr);}
  for(int u=0;u<3;u++){em4(A+4*u,0,eo,4*hr+u,i,l,l+1,0);em4(B+4*u,1,eo,4*hr+u,i,l,l+1,0);em4(C+4*u,2,eo,4*hr+u,i,l,l+(l<3),0);em4(Kk+4*u,0,0,0,0,0,1,&t);w[3*hr+u]=PB(t);}em4(C+12,2,eo,4*hr+3,i,l,l+(l<3),0);
  if(hr&1)t=SHR(b[1],b[0]),b[1]=SHR(b[0],b[1]),b[0]=t,std::swap(c[0],c[1]),t=SHR(d[0],d[1]),d[1]=SHR(d[1],d[0]),d[0]=t;}
 w[42]=ac[0];w[43]=ac[1];V hi[4]={c[0],c[1],d[0],d[1]},z=ZE;w[JOUT]=a[0]^c[0];w[JOUT+1]=a[1]^c[1];w[JOUT+2]=b[0]^d[0];w[JOUT+3]=b[1]^d[1];if(cheat==2&&i==7&&ch1<4)w[JOUT+ch1]^=S64(1ull<<ch2)&one;
 for(int j=3*!SEL;j<4;j++){V A[4],B[4];for(int u=0;u<4;u++){A[u]=_mm512_srai_epi64(_mm512_slli_epi64(lf,j<3?6-2*j-u/2:0),63),B[u]=j<3?w[JCUR+u]^w[(j?JM+4*j-4:JK)+u]:vx3(w[JCUR+u],w[JK+u],hi[u]);if(j<3)z|=A[u]&B[u];else w[71+u]=A[u]&B[u];}em4(A,0,eo,56+j,i,l,l+1,0);em4(B,1,eo,56+j,i,l,l+1,0);}
 {V x=w[JX],y=w[JY],s=_mm512_add_epi64(_mm512_add_epi64(x,y),_mm512_srli_epi64(w[JCO],1)&S64(1)),q=vx3(s,x,y);w[JC]=q;w[JCO]=w[JCO]&S64(2)|_mm512_srli_epi64(x&y|(x|y)&~s,63);w[JAND]=x&y;if(cheat==2&&i==7&&ch1>3)w[JC+ch1-4]^=S64(1ull<<ch2)&one;V A[4]={x^q,x,ZE,ZE},B[4]={y^q,y,ZE,ZE};em4(A,0,eo,60,i,l,l+1,0);em4(B,1,eo,60,i,l,l+1,0);}
 if(l==3)for(int j=0;j<75;j++){W[j*65]=PB(j/2==32?w[j]^b[j&1]&S32(0x11111111):w[j]);if(j<IO0||j>=JOUT)_mm512_mask_i64scatter_epi64(MS+j,mk,ix,w[j],8);}
return _mm512_test_epi64_mask(z,z);}
enum{SL0=6};static u64 GB_[32][16];static int KE; // general products on plane groups (4 words = 8 symbols)
static void gmx(V*M,F t){u32 c=lm_ap(&CWI,t)[0];V a=ZE,b=ZE;for(;c;c&=c-1)a^=VL(GB_[__builtin_ctz(c)]),b^=VL(GB_[__builtin_ctz(c)]+8);M[0]=_mm512_shuffle_i64x2(a,a,0x44);M[1]=_mm512_shuffle_i64x2(a,a,0xee);M[2]=_mm512_shuffle_i64x2(b,b,0x44);M[3]=_mm512_shuffle_i64x2(b,b,0xee);}
template<int bf>AI void gax(u64*o,const u64*a,u64*b,long n,const V*M){for(long i=0;i<n;i+=8){__mmask8 k=n-i<8?15:255;V x=_mm512_maskz_loadu_epi64(k,b+i),y=vx3(vx3(_mm512_maskz_loadu_epi64(k,a+i),AF(x,M[0]),AF(_mm512_permutex_epi64(x,0x39),M[1])),AF(_mm512_permutex_epi64(x,0x4e),M[2]),AF(_mm512_permutex_epi64(x,0x93),M[3]));_mm512_mask_storeu_epi64(o+i,k,y);if(bf)_mm512_mask_storeu_epi64(b+i,k,x^y);}}
static void shift(u64*a,u32 d){for(int j=0;j<mm;j++){V M[4];gmx(M,om(d>>j));for(int i=0;i+(1<<j)<KE;i+=2<<j)gax<0>(a+(long)i*MW,a+(long)i*MW,a+(long)(i+(1<<j))*MW,(long)std::min(1<<j,KE-i-(1<<j))*MW,M);}}
SS u64 KY[20],SD[4];AI void salt(V*s,V x){U_ for(int w=0;w<25;w++)s[w]=w<4?S64(SD[w]):ZE;s[TL]=_mm512_srli_epi64(x,1)|S64(TAG(11,0));kp8(s,24);} // salts of the points x, x+1
AI void cos8(V*d,const V*s,V x){V y[25];U_ for(int w=0;w<25;w++)y[w]=w>3&&w<4+2*cs_?s[w-4]:ZE;U_ for(int i=0;i<2;i++){Ac a=A0;for(int k=0;k<cs_;k++)mac(&a,{s[2*k],s[2*k+1]},{S64(KY[2*i+2*k]),S64(KY[2*i+2*k+1])});E r=red(a);y[2*i]=vx3(d[2*i],r.l,S64(KY[CK-4+2*i]));y[2*i+1]=vx3(d[2*i+1],r.h,S64(KY[CK-3+2*i]));}y[TL]=x|S64(TAG(13,0));kf8(y);memcpy(d,y,256);}
static V Z4[4];AI void nd8(V*o,const V*a,V tg,int u){kl8(a,a+4,u>1?a+8:Z4,u>1?a+12:Z4,Z4,tg,o);}
static void ndt(u64*o,const u64*a,int h,int u,u32 b){V x[16];for(int c=0;c<8*u;c++)x[c/u+c%u*8]=VL(a+8*c);t8(x);if(u>1)t8(x+8);nd8(x,x,S64(TAG(3,h+tid,b))+_mm512_setr_epi64(0,1,2,3,4,5,6,7),u);t8(x);for(int c=0;c<8;c++)memcpy(o+4*c,x+c,32);}
static u64*MT_;static void commit(){int nG=rk_mode==2?1:npts/4096;static u32 cur[64];memset(cur,-1,256);int nc=KE>2048?KE+511&~511:std::max(KE+63&~63,512);V ln=_mm512_setr_epi64(0,1,2,3,4,5,6,7);
_Pragma("omp parallel for schedule(dynamic,npts>>20?16:4)")
for(int G=0;G<nG;G++){int th=omp_get_thread_num();V*B0=BUF+16640L*th,(*cv)[4]=(V(*)[4])(B0+12352);u64*Ms=MT_+2L*MW*th*nc,*Mt=Ms+MW*nc;if(cur[th]!=G/16){if(cur[th]==~0u)memcpy(Ms,MP,8L*MW*nc),cur[th]=0;if(cur[th]!=G/16)shift(Ms,(cur[th]^G/16)<<16);cur[th]=G/16;F*o=(F*)Mt;for(int w0=0,nw;nw=std::min(w0?(int)ML:TL,MW-w0);w0+=nw)for(int i=0;i<64;i++)for(int w=w0;w<w0+nw;w+=2)for(int c=i;c<nc;c+=64)*o++=*(F*)(Ms+(long)c*MW+w);} // in the order of use
  V Mb[9][4],Mh[8][4],Mu[8][2];for(int j=0;j<8;j++){int lv=j<1?3:j<2?2:j<4;u64 o[4];mtx(o,(8*(G&15)>>lv)+2*(j<2?0:j<4?j-2:j-4));Mu[j][0]=S64(o[0]);Mu[j][1]=S64(o[1]);}for(int c=0;c<8;c++){int b=512*(8*(G&15)+c);u64 o[4];for(int k=0;k<16;k++){F z=F1;for(int j=0;j<3;j++)if(k>>j&1)z=fm(z,WF[b>>9+j]);mtx(o,k<9?b>>k:un16(z));for(int i=0;i<4;i++)((u64*)(k<9?Mb[k]+i:Mh[k-8]+i))[c]=o[i];}}V m6[7][4];for(int j=0;j<28;j++){int q=j/4,lv=q<1?2:q<3;m6[q][j%4]=Mb[6+lv][j%4]^S64(MT[2*(q<1?0:q<3?q-1:q-3)][j%4]);}V tg=_mm512_slli_epi64(S64(8*G)+ln,9);
  for(int j=0,w0=0;w0<MW;j++){int nw=std::min(j?(int)ML:TL,MW-w0);for(int i=0;i<64;i++)for(int w=0;w<nw;w+=2){V a[8][2];if(nc>2048){V*x=a[0];
#define G8(y,m) vx(AF(y,m[0]),AF(_mm512_bsrli_epi128(y,8),m[1]))
U_ for(int h=0;h<2;h++,x+=8){U_ for(int q=0;q<8;q++){x[q]=512*q<nc?VL(Mt+16*q+8*h):ZE;if(512*q+4096<nc)x[q]^=G8(VL(Mt+128+16*q+8*h),Mu[0]);}U_ for(int q=0;q<12;q++){int b=4>>q/4,l=q%4/b*2*b+q%4%b;x[l+b]^=x[l]^=G8(x[l+b],Mu[4/b+l/2/b]);}t8(x);}Mt+=nc/32;}else U_ for(int q=0;q<16;q++)a[q/2][q%2]=S64(*Mt++);for(int u=1,r=nc/64-8;r>0&&nc<2049;u++,r-=8){V m=Mh[u][0],n=Mh[u][1];U_ for(int q=0;q<8;q++)if(q<r){V y=S64(Mt[1]);a[q][0]=vx3(a[q][0],AF(S64(*Mt),m),AF(y,n));a[q][1]^=AF(y,m);Mt+=2;}} // factors in GF(2^8): three products
    U_ for(int q=0;q<4;q++)a[q][0]=vx3(a[q][0],AF(a[q+4][0],m6[0][0]),AF(a[q+4][1],m6[0][1])),a[q][1]^=AF(a[q+4][1],m6[0][0]),a[q+4][0]^=a[q][0],a[q+4][1]^=a[q][1];U_ for(int q=0;q<4;q++)BF(a[q/2*4+q%2],a[q/2*4+q%2+2],m6[1+q/2]) U_ for(int q=0;q<4;q++)BF(a[2*q],a[2*q+1],m6[3+q]) U_ for(int q=0;q<8;q++){V*o=B0+(i+64*q)*nw+w+6*q;o[0]=a[q][0];o[1]=a[q][1];}}
   for(int s=0;s<512;s+=64){V*BUF=B0+s/64*6;r8(BUF,nw,3,s,s+64,Mb);for(int i=s;i<s+64;i++){V*p=BUF+i*nw,*q[5];if(i%8==0)r8(BUF,nw,0,i,i+8,Mb);for(int w=0;w<nw;w++)_mm_prefetch((char*)(p+8*nw+w),_MM_HINT_T0);U_ for(int w=0;w<5;w++)q[w]=4*w<nw?p+4*w:Z4;V t=tg|S64(TAG(2,j+tid,i));if(j)kl8(cv[i],p,q[1],q[2],q[3],t,cv[i]);else kl8(p,q[1],q[2],q[3],q[4],t,cv[i]);}}w0+=nw;}
  if(cs_)for(int i=0;i<512;i+=2){V s[25];salt(s,tg+S64(i));cos8(cv[i],s,tg+S64(i));cos8(cv[i+1],s+2*cs_,tg+S64(i+1));}
  for(int h=0,u;u=lv_(h),(h+=u)<10;)for(int i=0;i<512>>h;i++){V t=_mm512_srli_epi64(tg,h)+S64(i);nd8(cv[i],cv[i<<u],t|S64(TAG(3,h+tid)),u);if(h>=SL0)for(int w=0;w<4;w++)_mm512_i64scatter_epi64(TR[h]+w,_mm512_slli_epi64(t,2),cv[i][w],8);}}
 for(int h=9-(a4>4),u;u=lv_(h),(h+=u)<=dd+1;)for(int b=0;b<npts>>h;b+=8)ndt(TR[h]+4L*b,TR[h-u]+(4L*b<<u),h,u,b);}
// column x (plane form) and its path
static void open4(const u32*x,u64*t){V M[130][4][4];int n=(KE+63)/64;for(int s=0;s<4;s++){F c[130]={F1};for(int h=1;h<n;h++)gmx(M[h][s],c[h]=fm(c[h&h-1],om((x[s]&~63)>>6+__builtin_ctz(h))));}for(int i=0;i<64*MW;i+=8){V a[4];U_ for(int s=0;s<4;s++)a[s]=VL(MP+i);for(int h=1;h<n;h++){V y=VL(MP+64L*h*MW+i),u=_mm512_permutex_epi64(y,0x39),v=_mm512_permutex_epi64(y,0x4e),w=_mm512_permutex_epi64(y,0x93);U_ for(int s=0;s<4;s++)a[s]=vx3(vx3(a[s],AF(y,M[h][s][0]),AF(u,M[h][s][1])),AF(v,M[h][s][2]),AF(w,M[h][s][3]));}U_ for(int s=0;s<4;s++)VS(t+64*s*MW+i,a[s]);}} // rows reduced to the 64 points around x[s]
static void openc(u32 x,int dep,u64*col,u64*pa,u64*t){u32 b=x&~63;V M[4],ln=_mm512_setr_epi64(0,1,2,3,4,5,6,7);for(int k=5;k>=0;k--)for(int s=0;s<64;s+=2<<k)gmx(M,om(b+s>>k)),gax<1>(t+s*MW,t+s*MW,t+(s+(1<<k))*MW,MW<<k,M);memcpy(col,t+(x&63)*MW,8*MW);if(!pa)return;
 u64 d[64][4]__attribute__((aligned(64)));for(int i=0;i<64;i+=8){V y[25],ix=_mm512_mullo_epi64(ln,S64(MW));for(int j=0,w=0;w<MW;j++){for(int l=j?4:0;l<25;l++)y[l]=l<TL&&w<MW?_mm512_i64gather_epi64(ix,t+i*MW+w++,8):ZE;y[TL]=S64(TAG(2,j+tid,b+i))+ln;kf8(y);}if(cs_){V s[25];salt(s,ix=S64(b+i)+ln);for(int w=0;w<2*cs_;w++)s[w]=_mm512_mask_blend_epi64(0xaa,s[w],s[w+2*cs_]);cos8(y,s,ix);if(i==(x&56)){for(int w=0;w<2*cs_;w++)*pa++=s[w][x&7];for(int u=0;u<2;u++){F z=*(__m128i_u*)(KY+CK-4+2*u);for(int k=0;k<cs_;k++)z^=fm(*(__m128i_u*)(KY+2*u+2*k),*(__m128i_u*)(pa-2*cs_+2*k));memcpy(pa+2*u,&z,16);}pa+=4;}}t8(y);for(int c=0;c<8;c++)memcpy(d[i+c],y+c,32);}
 for(int h=0,u;h<dep;h+=u){u=lv_(h);for(int j=1;j<1<<u;j++,pa+=4)memcpy(pa,h<SL0?d[(x&63)>>h^j]:TR[h]+4L*(x>>h^j),32);if(h+u<SL0)for(int i=0;i<64>>h+u;i+=8)ndt(d[i],d[i<<u],h+u,u,(b>>h+u)+i);}}
static LM EJ[3];AI F cell(const u64*p){return lm_ap(&CW,_mm_loadu_si128((F*)p));}AI F l8(const LM*m,u64 w){F r=m->t[0][w&255];U_ for(int b=1;b<8;b++)r^=m->t[b][w>>8*b&255];return r;}
AI F sv(u32 a){return CW.t[0][a&255]^CW.t[1][a>>8&255]^CW.t[2][a>>16&255]^CW.t[3][a>>24];}AI u32 psy(const u64*p,int o){const u8*q=(u8*)p+o/8*32+o%8;return q[0]|q[8]<<8|q[16]<<16|q[24]<<24;}
struct TE{u32 o,j;u64 c;F ec;};static vector<TE>te;static vector<u32>tp;static u64(*GV)[44][3];
AI u64 kred(F a){u64 l=a[0],h=a[1];h^=h>>60^h>>61^h>>63;return l^h^h<<1^h<<3^h<<4;}AI F cl(u64 a,u64 b){return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);}
AI V kr8(V e,V o){V l=UL(e,o),h=UH(e,o);h=vx3(h,_mm512_srli_epi64(h,60),_mm512_srli_epi64(h,61));return vx3(vx3(l,h,_mm512_slli_epi64(h,1)),_mm512_slli_epi64(h,3),_mm512_slli_epi64(h,4));}
static void sqz(u64*o,int n,int k){for(int j=0;SL*j<n;j++){u64 s[25]={};memcpy(s,st,32);s[TL]=TAG(k,j);kp(s,24);memcpy(o+SL*j,s,8*SL);}}
static void ivs(F*o,int m,F z,F*s){F c[16]={z};for(int k=0;k<m;k++)c[k+1]=fs(c[k])^c[k];o[0]=finv(*s=c[m]);for(int k=m;k--;)for(int x=1<<m-k;x-=2,x>=0;){F t=o[x/2];o[x]=(o[x+1]=fm(t,WF[x]^c[k]))^t;}} // 1/(om(x)+z), x<2^m
static u64*WI,*WB,*IN_,*MB,*HB[2];static void msg(u64*o,const u64*W,int u){long bs=MU*MW;for(int c=0;c<Cn;c++){u64*p=IN_+(c/2/MU*4+c%2*2)*bs+c/2%MU*MW;for(int g=0;g<MW;g+=4){V x=PB(VL(W+c*NP_+2*g));memcpy(p+g,&x,32);memcpy(p+bs+g,(u8*)&x+32,32);}}
 if(!u)for(int a=0;a<4;a++){V M[4];gmx(M,uf(MA_[a]));gax<0>(IN_+a*bs,IN_+a*bs,IN_+4*J_*bs,bs,M);}for(int e=0;e<=4*J_;e++){V*d=(V*)(o+e*bs);memset(d,0,8*bs);for(int j:CV[u][e])for(int i=0;i<bs/8;i++)d[i]^=((V*)(IN_+j*bs))[i];}}
AI F gsy(int r,int s){return lm_ap(&CW,_mm_set_epi64x(WI[(2*s+1)*NP_+r],WI[2*s*NP_+r]));}AI void psym(u64*W,int r,int s,F a){W[2*s*NP_+r]=a[0];W[(2*s+1)*NP_+r]=a[1];}
static void atz(F*o,u64*M_,const F*X){long bs=MU*MW;u64*t=HB[0];memset(t,0,32*bs);for(int e=0;e<=4*J_;e++){F z=lm_ap(&CWI,X[e]);for(int a=0;a<4;a++){V M[4];gmx(M,sv(((u32*)&z)[a]));gax<0>(t+a*bs,t+a*bs,M_+e*bs,bs,M);}}for(int i=0;i<2*MW;i++)for(int c=0;c<2*MU;c++){u64*p=t+c*MW;o[(i/4*2*MU+c)*4+i%4]=c<MU?lm_ap(&CW,_mm_setr_epi32(psy(p,i),psy(p+bs,i),psy(p+2*bs,i),psy(p+3*bs,i))):F0;}} // components at zeta
// products of rows over F by transforms in a polynomial basis of GF(2^16): acc[x] += sum of (a)(x) (b)(x), x < 2^m; a, b: na, nb coefficients at stride s, 16 symbols each
static F TG[8193][2];static LM GL;AI V g16(V x,const F*t){return AF(x,bc(t[0]))^AF(_mm512_shuffle_epi32(x,(_MM_PERM_ENUM)0x4e),bc(t[1]));}
static void f16(V*a,const u64*p,long s,int n,int m,int mk){int k=0;while(1<<k<n)k++;for(int i=0;i<1<<k;i++)a[i]=i<n?g16(_mm512_maskz_loadu_epi64(mk,p+i*s),TG[8192]):ZE;for(int i=1<<k;i<1<<m;i+=1<<k)memcpy(a+i,a,64<<k);if(k&1){k--;for(int s=0;s<1<<m;s+=2<<k)for(V*q=a+s;q<a+s+(1<<k);q++)q[1<<k]^=*q^=g16(q[1<<k],TG[s>>k]);}
 for(int h;k;){k-=2;h=1<<k;for(int s=0;s<1<<m;s+=4*h){F*t=TG[s>>k+1],*u=TG[s>>k];for(V*q=a+s;q<a+s+h;q++){V x=q[0]^g16(q[2*h],t),y=q[h]^g16(q[3*h],t),z=q[2*h]^x,w=q[3*h]^y;x^=g16(y,u);z^=g16(w,u+4);q[0]=x;q[h]=y^x;q[2*h]=z;q[3*h]=w^z;}}}}
static void prods(F*o,const u64*a,int na,const u64*b,int nb,long s,int m){V*c=(V*)HB[0];int nt=omp_get_max_threads();memset(c,0,64L*nt<<m);V ix=_mm512_mullo_epi64(_mm512_setr_epi64(0,1,2,3,4,5,6,7),S64(0x0101010101010101))+S64(0x181000000800);
_Pragma("omp parallel for schedule(dynamic)")
for(long i=0;i<s;i+=8){int t=omp_get_thread_num();V*x=BUF+16640L*t,*y=x+(1<<m)+9,*z=c+(t<<m);f16(x,a+i,s,na,m,s-i<8?15:255);f16(y,b+i,s,nb,m,255);for(int j=0;j<1<<m;j++){V r=z[j];U_ for(int u=0;u<2;u++){V k=ix+S64(0x2020202020202020*u),p=_mm512_maskz_permutexvar_epi8(0x3333333333333333,k,x[j]),q=_mm512_maskz_permutexvar_epi8(0x3333333333333333,k,y[j]);r=vx3(r,CL(p,q,0),CL(p,q,0x11));}z[j]=r;}}
 for(int j=0;j<1<<m;j++){for(int t=1;t<nt;t++)c[j]^=c[(t<<m)+j];o[j]=lm_ap(&GL,vh(c[j]));}}
static void g_init(){F q[128],iv[128],g[32]={F1};static LM l;for(int i=1;i<32;i++)g[i]=fm(g[i-1],CB[15]);for(int i=0;i<128;i++)q[i]=fm(g[i%16],uf((K)1<<i/16));if(!lm_inv(q,iv))abort();lm_make(&l,iv);for(int b=0;b<14;b++){u8 c[4][8];for(int k=0;k<16;k++){u16 y=lm_ap(&l,b<13?fm(CB[b],g[k]):CB[k])[0];c[k/8*2][k%8]=y;c[3-k/8*2][k%8]=y>>8;}for(int i=0;i<4;i++)((u64*)TG[1<<b])[i]=mat_cols(c[i]);}for(int t=1;t<8192;t++)for(int i=0;i<2&&t&t-1;i++)TG[t][i]=TG[t&t-1][i]^TG[t&-t][i];for(int i=0;i<128;i++)q[i]=i<32?g[i]:fm(q[i-32],CB[16]);lm_make(&GL,q);}
static void e2f(F*f,const E*S,long n){for(long o=0;o<n;o++){E x=S[o];VS(f+8*o,_mm512_permutex2var_epi64(x.l,IL0,x.h));VS(f+8*o+4,_mm512_permutex2var_epi64(x.l,IL1,x.h));}}
#include "public_rounds.h"
#include "second_table.h"
#include "cauchy.h"
#include "prover_rounds.h"
