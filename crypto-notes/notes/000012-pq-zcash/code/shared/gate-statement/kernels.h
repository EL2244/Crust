// Kernels, the Groestl permutation P and the types of the benchmark statement.
#include "field.h"
typedef uint8_t u8;
extern "C"{int col_init(int,int,int,int);void col_commit(const void*,uint32_t*);void*col_row(int);void*col_b(int);int col_open(uint32_t*);unsigned long*col_tm();void col_cheat(const void*);void col_hash(uint32_t*,const void*,int,int);void col_xof(uint32_t*,void*,int,int);int col_ver(uint32_t*,int,const void*);unsigned char*col_fld(int,int*);}
static const K one={1,0},zero={0,0};static Z TB,TR,SH,RCs[10],C63;
#define PB _mm512_permutexvar_epi8
IN K8 ld8(const K*p){Z a=_mm512_loadu_si512(p),b=_mm512_loadu_si512(p+4);return {_mm512_permutex2var_epi64(a,_mm512_set_epi64(14,12,10,8,6,4,2,0),b),_mm512_permutex2var_epi64(a,_mm512_set_epi64(15,13,11,9,7,5,3,1),b)};}
IN void st8(K*p,K8 x){_mm512_storeu_si512(p,_mm512_permutex2var_epi64(x.l,_mm512_set_epi64(11,3,10,2,9,1,8,0),x.h));_mm512_storeu_si512(p+4,_mm512_permutex2var_epi64(x.l,_mm512_set_epi64(15,7,14,6,13,5,12,4),x.h));}
IN void mkm(K8 u,Z*m){Z I=BQ(0x0102040810204080ULL);m[0]=GA(I,PB(TR,u.l));m[1]=GA(I,PB(TR,u.h));}
// o[p]=sum_i phi_i(x[i*st+p]), n even, np%4==0
static void pass(K8*o,int np,const u64*x,int st,const Z(*m)[2],int n){for(int p=0;p<np;p+=4){Z a[8]={};for(int i=0;i<n;i+=2){const u64*y=x+i*st+p;Z m0=m[i][0],m1=m[i][1],m2=m[i+1][0],m3=m[i+1][1];
 for(int t=0;t<4;t++){Z u=BQ(y[t]),v=BQ(y[st+t]);a[2*t]=X3(a[2*t],GA(u,m0),GA(v,m2));a[2*t+1]=X3(a[2*t+1],GA(u,m1),GA(v,m3));}}for(int t=0;t<4;t++)o[p+t]={PB(TB,a[2*t]),PB(TB,a[2*t+1])};}}
IN void q88(Z*a){Z b[8];for(int i=0;i<8;i+=2)b[i]=_mm512_unpacklo_epi64(a[i],a[i+1]),b[i+1]=_mm512_unpackhi_epi64(a[i],a[i+1]);
 for(int i=0;i<8;i+=4)for(int j=0;j<2;j++)a[i+j]=_mm512_shuffle_i64x2(b[i+j],b[i+j+2],0x88),a[i+j+2]=_mm512_shuffle_i64x2(b[i+j],b[i+j+2],0xdd);
 for(int j=0;j<4;j++)b[j]=_mm512_shuffle_i64x2(a[j],a[j+4],0x88),b[j+4]=_mm512_shuffle_i64x2(a[j],a[j+4],0xdd);for(int i=0;i<8;i++)a[i]=b[i];}
IN void t64(const Z*x,int st,Z*o){for(int i=0;i<8;i++)o[i]=GA(BQ(0x8040201008040201ULL),PB(TR,x[i*st]));q88(o);for(int b=0;b<8;b++)o[b]=PB(TB,o[b]);}
static void t128(const K8*x,K8*o){Z a[8],b[8];for(int h=0;h<2;h++){t64((Z*)x+h,2,a);t64((Z*)(x+8)+h,2,b);for(int i=0;i<8;i++)o[8*h+i]={a[i],b[i]};}}
static u8 gm(u8 a,u8 b){u8 r=0;for(int i=0;i<8;i++){if(b>>i&1)r^=a;a=(a<<1)^((a>>7)*0x1b);}return r;}
static u8 gi(u8 a){for(int b=1;b<256;b++)if(gm(a,b)==1)return b;return 0;}
template<class F>static u64 mat(F f){u64 m=0;for(int o=0;o<8;o++){u8 r=0;for(int i=0;i<8;i++)r|=((f(1<<i)>>o)&1)<<i;m|=(u64)r<<(8*(7-o));}return m;}
static u8 A0f(u8 x){u8 r=x;for(int i=1;i<5;i++)r^=x<<i|x>>(8-i);return r;} static u8 SQ[256],AI[256],WH[6][64];
static const u8 MC[8]={2,2,3,4,5,3,5,7};static u64 ML[8],MI[8],MSQ,MRT,TW[2][5][16];
alignas(64) static K E[256],XP[128];static K8 BP,PS,PQ,EA[2],WHK[5][8],GO[16],XP8[16],CU[8],CV[20],GP[4][16],XV[7],CX[2][11][8];static K NW[6],E2[2][2],c63k;
#define RO _mm512_ror_epi64
IN Z LIN(Z y){return X3(X3(GA(y^RO(y,8),BQ(ML[0])),GA(RO(y,16)^RO(y,40),BQ(ML[2])),GA(RO(y,24),BQ(ML[3]))),GA(RO(y,32)^RO(y,48),BQ(ML[4])),GA(RO(y,56),BQ(ML[7])));}
IN Z LINI(Z y){return X3(X3(GA(y,BQ(MI[0])),GA(RO(y,8),BQ(MI[1])),GA(RO(y,16),BQ(MI[2]))),X3(GA(RO(y,24),BQ(MI[3])),GA(RO(y,32),BQ(MI[4])),GA(RO(y,40),BQ(MI[5]))),GA(RO(y,48),BQ(MI[6]))^GA(RO(y,56),BQ(MI[7])));}
#define INV(x) _mm512_gf2p8affineinv_epi64_epi8(x,BQ(0x0102040810204080ULL),0)
static Z YS[11][32],XS[10][32],S0[32],S1[32];static int fJ=-1,fR,fP,fV;
static const __mmask64 HI=0xffffffff00000000ULL;
template<int n>IN void call(int j,int st){Z s[n];for(int i=0;i<n;i++)s[i]=S0[j+i*st],YS[0][j+i*st]=LINI(s[i]^C63);
 for(int r=0;r<10;r++)for(int i=0;i<n;i++){Z x=PB(SH,s[i]^RCs[r]),y=INV(x);if(fJ==j+i*st&&fR==r)((u8*)&y)[fP]^=fV;if(r==9)y=_mm512_maskz_mov_epi8(HI,y);XS[r][j+i*st]=x;YS[r+1][j+i*st]=y;s[i]=LIN(y)^C63;}for(int i=0;i<n;i++)S1[j+i*st]=s[i];}
static Z Pn(Z s){for(int r=0;r<10;r++)s=LIN(INV(PB(SH,s^RCs[r])))^C63;return s;}
IN void ext(Z*a){
 #pragma unroll
 for(int i=0;i<5;i++){
 #pragma unroll
  for(int b=0;b<32;b++)if(!(b>>i&1)){a[b+(1<<i)]^=a[b];if(b>>(i+1))a[b]^=GA(a[b+(1<<i)],BQ(TW[0][i][b>>(i+1)]));}}
 #pragma unroll
 for(int i=4;i>=0;i--){
 #pragma unroll
  for(int b=0;b<32;b++)if(!(b>>i&1)){a[b]^=GA(a[b+(1<<i)],BQ(TW[1][i][b>>(i+1)]));a[b+(1<<i)]^=a[b];}}}
static __attribute__((noinline)) void extm(const Z*x,u64 m,__mmask64 k,Z*o){Z a[32];for(int i=0;i<32;i++)a[i]=i<31?_mm512_maskz_gf2p8affine_epi64_epi8(k,x[i],BQ(m),0):Z{};ext(a);for(int i=0;i<32;i++)o[i]=a[i];}
IN K pi_(int t,K a){return K{(long long)(t==3?(u64)a[1]>>56:(u64)(((unsigned __int128)(u64)a[1]<<64|(u64)a[0])>>40*t)&0xffffffffffULL),0};}
template<class F>static K8 mk8(F f){K8 r;for(int i=0;i<8;i++)put(r,i,f(i));return r;}
static void init(){alignas(64) u8 a[64],b[64],s[64];for(int i=0;i<64;i++){a[i]=(i%8)*8+i/8;b[i]=(7-i%8)*8+i/8;s[i]=8*((i/8+i%8)%8)+i%8;}TB=*(Z*)a;TR=*(Z*)b;SH=*(Z*)s;
 for(int r=0;r<10;r++){for(int i=0;i<64;i++)a[i]=i%8?0:(i/8*16)^r;RCs[r]=*(Z*)a;}
 for(int i=0;i<256;i++)SQ[gm(i,i)]=i,AI[A0f(i)]=i;u8 c=0;for(int k=0;k<8;k++)c^=gm(MC[k],0x63);C63=_mm512_set1_epi8(c);c63k=_mm_set1_epi8(c);
 u8 p[8]={1},q[8];for(int e=0;e<7;e++){memset(q,0,8);for(int i=0;i<8;i++)for(int j=0;j<8;j++)q[(i+j)%8]^=gm(p[i],MC[j]);memcpy(p,q,8);}u8 n8=0;for(int i=0;i<8;i++)n8^=gm(p[i],MC[(8-i)%8]);n8=gi(n8);
 for(int k=0;k<8;k++){ML[k]=mat([&](u8 x){return gm(MC[k],A0f(x));});MI[k]=mat([&](u8 x){return AI[gm(gm(p[k],n8),x)];});}MSQ=mat([](u8 x){return gm(x,x);});MRT=mat([](u8 x){return SQ[x];});
 K be=zero;for(u64 r=3;!(be[0]|be[1]);r++){K g=one,t={(long long)r,0};for(int i=0;i<16;i++){g=mul(g,t);for(int j=0;j<8;j++)t=mul(t,t);}K w=g;for(int e=1;e<255;e++,w=mul(w,g)){K p2=mul(w,w),p4=mul(p2,p2),z=mul(p4,p4)^p4^mul(p2,w)^w^one;if(!(z[0]|z[1])){be=w;break;}}}
 K bp[8]={one};for(int i=1;i<8;i++)bp[i]=mul(bp[i-1],be);for(int x=0;x<256;x++){E[x]=zero;for(int i=0;i<8;i++)if(x>>i&1)E[x]^=bp[i];}
 for(int i=0;i<128;i++){XP[i]=zero;XP[i][i/64]=1ULL<<(i%64);}
 for(int h=0;h<64;h++)WH[0][h]=h;NW[0]=one;for(int i=0;i<5;i++){u8 w=WH[i][2<<i],n=gi(gm(w,w^1));NW[i+1]=E[n];for(int h=0;h<64;h++)WH[i+1][h]=gm(n,gm(WH[i][h],WH[i][h]^1));}
 for(int i=0;i<5;i++){for(int s=0;s<2;s++)for(int b=0;b<16>>i;b++)TW[s][i][b]=mat([&](u8 x){return gm(x,WH[i][(b<<(i+1))+32*s]);});for(int o=0;o<8;o++)WHK[i][o]=mk8([&](int t){return E[WH[i][8*o+t]^1];});}
 BP=mk8([&](int t){return E[1<<t];});PS=mk8([&](int t){return E[SQ[1<<t]];});PQ=mk8([&](int t){return E[gm(1<<t,1<<t)];});EA[0]=mk8([&](int t){return E[A0f(1<<t)];});EA[1]=mk8([&](int t){return E[SQ[A0f(1<<t)]];});
 E2[0][0]=E[2];E2[0][1]=E[4];E2[1][0]=E[SQ[2]];E2[1][1]=E[SQ[4]];
 for(int o=0;o<16;o++){GO[o]=mk8([&](int t){return _mm512_castsi512_si128(LIN(_mm512_zextsi128_si512(XP[8*o+t])));});XP8[o]=ld8(XP+8*o);for(int s=0;s<4;s++)GP[s][o]=mk8([&](int t){return pi_(s,get(GO[o],t));});if(o<7)XV[o]=mk8([&](int t){return 8*o+t<51?XP[8*o+t]:zero;});if(o<8)CU[o]=mk8([&](int t){return K{(long long)(8*o+t)<<29,0};});}for(int o=0;o<20;o++)CV[o]=mk8([&](int t){return K{(long long)std::min(8*o+t,148)<<21,0};});/*public: logical id of a column; 148..159 = generations of the open column*/
 for(int r=0;r<10;r++){Z x=PB(SH,C63^RCs[r]);for(int o=0;o<8;o++){CX[0][r][o]=mk8([&](int t){return E[((u8*)&x)[8*o+t]];});CX[1][r][o]=mk8([&](int t){return r==9&&o<4?zero:E[SQ[((u8*)&x)[8*o+t]]];});}}}
// pull weights b[64] on emb(x) (s=0) or emb(sqrt x) (s=1) back to the 512 bits of y
#define RL(a,k) K8{_mm512_alignr_epi64(a.l,a.l,(8-k)&7),_mm512_alignr_epi64(a.h,a.h,(8-k)&7)}
static void pull(const K8*b,int s,K8*g){for(int c=0;c<8;c++){K8 u=b[c];for(int i=1;i<8;i++){const K8&w=b[(c-i)&7];u={_mm512_mask_mov_epi64(u.l,1<<i,w.l),_mm512_mask_mov_epi64(u.h,1<<i,w.h)};}
 K8 r1=RL(u,1),r2=RL(u,2)^RL(u,5),r3=RL(u,3),r4=RL(u,4)^RL(u,6),r7=RL(u,7);K8 t=red(wm(u^r1^r2^r7,bc(E2[s][0]))^wm(r3^r4^r7,bc(E2[s][1])))^r2^r4^r7;
 alignas(64) K v[8];st8(v,t);for(int i=0;i<8;i++)g[8*c+i]=mul8(bc(v[i]),EA[s]);}}
struct Pub{K nf[4],cm[4],rk[2],misc,sighash[2],tab[2],par;}; // misc=(fee,era)
struct Wit{K nk[4],ak[2],rho[2],pko[4],r0[4];u64 r1[4],v[4];K blk[2][11][4];int tau[2],pos[2],row[2],col[2];}; // rho: randomiser of rk; blk: masked blocks as stored by the wallet; pos: bit0 side, then (s0,s1) x10
#define NC 1302
static K8 TL[2][20];static struct{K8 t[2];Z y[2];}TT[10][96];IN K8&Tb(int p,int o){return TT[o/2][p].t[o%2];} // rows 0..63 roots, 64..93 slot masks, 94,95 leaf masks (second cell in TL)
