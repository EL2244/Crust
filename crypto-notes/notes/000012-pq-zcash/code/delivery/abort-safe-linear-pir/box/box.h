// the two-half box: packing after Akhavan Mahdavi, Patel, Seo and Yeo (the two keys of InsPIRe, ePrint 2025/1352; the matrix form of ReinsPIRe, ePrint 2026/1934), k blocks a mask, at p = 61,441.  Not constant-time.
#include "table.h"
#ifdef PROBES // RAW: the server's rounding, XZ: exact noise, HD: digits of the levelled switches, NW: squared norm of key 1's dropped part
#define PROBE(...) __VA_ARGS__
#define PD 3
static float*RAW,*XZ;static i32*HD;static double NW;
#else
#define PROBE(...)
#define PD TD
#endif
#define TD 2      // key 1: two digits of 18 bits, 17 dropped, sent as KB bits; ring keys: two digits of 17 bits, 19 dropped, RB bits
#define ZB 18
#define LQ 53
#define DR (LQ-TD*ZB)
#define D2 19
#define KM 8
static int NCK; // 1 (set before view, k = 1): no circular key.  Secrets s_0..s_6, level i switches 4 (last: 2) images of s_i to s_(i+1): 22 keys, none key-dependent
static int NZ[6]={18,17,17,16,16,15},NB[6]={50,47,46,44,43,41},NT=2730;
static const int KB=50,RB=43,MB=29,LB=26;
#define DL ((Q-1)/PP)
#define OF1 (((1LL<<TD*ZB)-1)/((1<<ZB)-1)<<ZB-1<<DR|1<<DR-1)
#define OF2 (1LL<<LQ-1|1LL<<LQ-18|1<<D2-1)
typedef __int128 i128;
IL vd rep(vd x,i64 of){vd y=x+of;return y-((y>=Q)&Q);}
typedef struct{double k1[TD][N][2],k2[2][N][2],ks[2][N][2];u32 seed[8];double kn[44][N][2];}Par;
typedef struct{i32*V;vd*W;double a0[N],a1[N],dA[2][N],dB[2][N],dS[2][N];u64 c[N];}Blk;
typedef struct{Par*p;int m,k,K,lb;const Lin**L;long*off,cols,rows;int nb,*sb,*tm;double*a,(*A)[2];Blk*B;}View; // sb[j]: first ring element of mask j
typedef struct{u32 sd[8];int k;double S[KM][N][2];}Sec;
static double T_h,T_c,T_u,T_k,T_s,T_p,T_f,NV,ZN,ZE,ZM; // times; greatest squared column norm of V; residuals
static Par*par(const u32*seed){init();gini();Par*p=al(sizeof(Par));memcpy(p->seed,seed,32);double t[N];for(int k=0;k<TD+4;k++){uni(t,seed,2,k);double(*o)[2]=p->k1[0]+k*N;for(int i=0;i<N;i++)o[i][0]=t[i],o[i][1]=t[i]/Q;}for(int k=0;k<44;k++){uni(t,seed,3,k);for(int i=0;i<N;i++)p->kn[k][i][0]=t[i],p->kn[k][i][1]=t[i]/Q;}return p;}
static View*view(Par*p,int m,const Lin**L,int k,int srv){View*v=calloc(1,sizeof*v);v->p=p;v->m=m;v->k=k;v->L=L;v->lb=LB;v->off=malloc(8*m+8);v->sb=malloc(4*m+4);
 for(int j=0;j<m;j++){v->off[j]=v->cols;v->sb[j]=v->nb;v->cols+=32L*L[j]->tiles;v->rows+=L[j]->rows;v->nb+=(L[j]->rows+N-1)/N;if(L[j]->rows>60000)v->lb=LB+1;}v->off[m]=v->cols;v->sb[m]=v->nb;v->K=(v->cols+N-1)/N;
 v->a=al(8L*N*(v->nb+VL));memset(v->a,0,8L*N*(v->nb+VL));for(int j=0;j<m;j++)for(int b=v->sb[j];b<v->sb[j+1];b++)uni(v->a+(long)b*N,p->seed,16+j,b-v->sb[j]); // a segment of A a mask: no row twice
 if(srv){v->B=al(sizeof(Blk)*v->K);memset(v->B,0,sizeof(Blk)*v->K);v->A=al(16L*N*v->nb);for(long b=0;b<v->nb;b++)for(int i=0;i<N;i++){double x=v->a[b*N+PS[2*N-EX[i]]];v->A[b*N+i][0]=x;v->A[b*N+i][1]=x/Q;}
  v->tm=malloc(4*64*v->K);for(long t=0,j=0;t<64L*v->K;t++){while(j<m&&32*t>=v->off[j+1])j++;v->tm[t]=j;}}return v;}
static void vfree(View*v){if(v->B){for(int b=0;b<v->K;b++){if(v->B[b].V)free(v->B[b].V);if(v->B[b].W)free(v->B[b].W);}free(v->B);free(v->A);}free(v->a);}
static long b_key(int k){return NCK?1002*2*N/8:TD*N*KB/8+(2*k-1)*2*N*RB/8;} static long b_m1(View*v){long s=b_key(v->k);for(int j=0;j<v->m;j++)s+=((long)v->L[j]->rows*v->lb+7)/8;return s;} static long b_c(View*v){return(v->K+v->k-1)/v->k*(N*MB/8)+(v->cols+3)/4;} static long b_hint(View*v){return v->K*(NCK?16L*NT*N:4L*TD*N*N+sizeof(Blk));}
IL int last(const View*t,int b){int e=b/t->k*t->k+t->k-1;return e<t->K?e:t->K-1;}
#define HS (N+8)
#define GS (N+1)
static void hint(const View*t,int blk,i64*H){static __thread vd*a,*s;if(!a)a=al(N*64),s=al(4*N*64);
 for(int b=0;b<64;b++){int j=t->tm[64*blk+b];memset(s,0,4*N*64);if(j<t->m){const Lin*L=t->L[j];const i16*d=L->base+L->co[64*blk+b-t->off[j]/32];
   for(int u=0;u*N<L->rows;u++){double(*A)[2]=t->A+(long)(t->sb[j]+u)*N;int n=L->rows-u*N;if(n>N)n=N;for(int c=0;c<4;c++){for(int i=0;i<n;i++)a[i]=(vd)_mm512_cvtepi16_epi64(_mm_loadu_si128((void*)(d+L->ro[u*N+i]+8*c)));memset(a+n,0,64*(N-n));
     ntt(a);vd*o=s+c*N;if((u&31)==31)for(int v=0;v<N;v++)o[v]=rd(o[v]+mw(a[v],A[v][0],A[v][1]));else for(int v=0;v<N;v++)o[v]+=mw(a[v],A[v][0],A[v][1]);}}}
  for(int v=0;v<N;v++)for(int c=0;c<4;c++)*(vd*)(H+(size_t)v*HS+32*b+8*c)=rd(mw(rd(s[c*N+v]),NI[0],NI[1]));}}
IL void rot4(i32*restrict o,const i32*restrict t,int r){int s=r>>11&1;r&=N-1;if(s){for(int i=0;i<N-r;i++)o[r+i]=-t[i];memcpy(o,t+N-r,4*r);}else{memcpy(o+r,t,4*(N-r));for(int i=0;i<r;i++)o[i]=-t[N-r+i];}}
#define XS (N+16)
static void dif4(i32*P,int n,i32*restrict t){if(n<2)return;int h=n/2,st=2*N/n;for(int j=0;j<h;j++){i32*restrict a=P+(size_t)j*XS,*restrict b=a+(size_t)h*XS;for(int i=0;i<N;i++){i32 x=a[i],y=b[i];t[i]=x-y;a[i]=x+y;}rot4(b,t,st*j);}dif4(P,h,t);dif4(P+(size_t)h*XS,h,t);}
static short NK[2730],NG[2730]; // key and twist of each switch
static void nsw(const Par*p,vd*a,vd*d,vd*o,int lv,int h,int g,int n){int z=NZ[lv],r=LQ-2*z,k=4*lv+h;i64 of=1LL<<LQ-1|1LL<<r+z-1|1LL<<r-1;NK[n]=k;NG[n]=g;intt(a);for(int i=0;i<N;i++){vd y=rep(a[i],of);PROBE(if(HD)HD[(3L*n+2)*N+i]=(y[0]&(1<<r)-1)-(1<<r-1);)y>>=r;PROBE(if(HD)HD[3L*n*N+i]=(y[0]&(1<<z)-1)-(1<<z-1),HD[(3L*n+1)*N+i]=(y[0]>>z)-(1<<z-1);)d[i]=(y&(1<<z)-1)-(1<<z-1);d[N+i]=(y>>z)-(1<<z-1);}ntt(d);ntt(d+N);
 for(int w=0;w<N;w++){int u=PS[EX[w]*g&2*N-1];d[w]=rd(d[w]);d[N+w]=rd(d[N+w]);o[w]=rd(o[w]+mw(d[w],p->kn[2*k][u][0],p->kn[2*k][u][1])+mw(d[N+w],p->kn[2*k+1][u][0],p->kn[2*k+1][u][1]));}memset(a,0,64*N);}
static void chain(const View*t,int b0,int nb){static __thread vd*AG,*bf,*a,*d;static __thread i32*X[VL];static __thread i64*H;const Par*p=t->p;
 if(!AG){AG=al(64L*N*GS);bf=al(64*8*N);a=al(N*64);d=al(TD*N*64);H=al(8*N*HS);}for(int l=0;l<nb&&!NCK;l++){if(!X[l])X[l]=al(4L*PD*N*XS);}double t0=now();vd*W=0,*ac=0;int n=0;if(NCK){if(!t->B[b0].W)t->B[b0].W=al(128L*N*NT);W=t->B[b0].W;ac=al(64*6*N);memset(ac,0,64*6*N);}
 for(int l=0;l<nb;l++){hint(t,b0+l,H);for(int u=0;u<N;u+=8){for(int c=0;c<N;c++){vd x;for(int z=0;z<8;z++){int e=P5[u+z&1023];x[z]=H[(size_t)PS[u&1024?e:2*N-e]*HS+c];}a[c]=x;}ntt(a);for(int w=0;w<N;w++){vd x=rd(a[w]);i64*o=(i64*)(AG+(size_t)w*GS+u)+l;for(int z=0;z<8;z++)o[8*z]=x[z];}}}double t1=now();
 for(int s=0;s<2;s++){for(int l=1023;l>=0;l--){if((l&7)==7)for(int w=0;w<N;w++){int g=LG[w];const vd*r=AG+(size_t)w*GS+((g^s<<10)&1024);for(int z=0;z<8;z++)bf[z*N+w]=r[g+l-7+z&1023];}
   vd*ag=bf+(l&7)*N;int g=s?2*N-P5[l]:P5[l];if(NCK){for(int v=0;v<5&&!(l&(1<<2*v)-1);v++){int e=P5[l&~((4<<2*v)-1)];nsw(p,v?ac+(v-1)*N:ag,W+2L*N*n,ac+v*N,v,l>>2*v&3,s?2*N-e:e,n);n++;}if(!l)nsw(p,ac+4*N,W+2L*N*n,ac+5*N,5,s,1,n),n++;continue;}
   if(l==1023){memcpy(a,ag,64*N);for(int z=0;z<nb;z++)for(int k=0;k<PD;k++)memset(X[z]+((size_t)k*N+g/2)*XS,0,4*N);continue;}
   intt(a);for(int i=0;i<N;i++){vd y=rep(a[i],OF1);PROBE(for(int z=0;z<nb;z++)X[z][(2L*N+g/2)*XS+i]=(y[z]&(1<<DR)-1)-(1<<DR-1);)y>>=DR;for(int k=0;k<TD;k++)d[k*N+i]=(y>>ZB*k&(1<<ZB)-1)-(1<<ZB-1);}
   for(int k=0;k<TD;k++){for(int z=0;z<nb;z++){i32*o=X[z]+((size_t)k*N+g/2)*XS;const i64*q=(i64*)(d+k*N)+z;for(int i=0;i<N;i++)o[i]=q[8*i];}ntt(d+k*N);}
   for(int w=0;w<N;w++){int z=PS[EX[w]*g&2*N-1];vd x=ag[w];for(int k=0;k<TD;k++)x+=mw(d[k*N+w],p->k1[k][z][0],p->k1[k][z][1]);a[w]=rd(x);}}
  for(int l=0;l<nb;l++){double*o=s?t->B[b0+l].a1:t->B[b0+l].a0;for(int w=0;w<N;w++)o[w]=a[w][l];}}double t2=now();if(NCK){vd*c=ac+5*N;intt(c);for(int i=0;i<N;i++){vd y=rep(c[i],OF2)>>D2;for(int l=0;l<nb;l++)t->B[b0+l].c[i]=y[l];}free(ac);nb=0;}
 for(int l=0;l<nb;l++){Blk*B=t->B+b0+l;if(!B->V)B->V=al(4L*TD*N*N);i32 u[N] __attribute__((aligned(64)));float nu[N]={0};for(int k=0;k<TD;k++){i32*P=X[l]+(size_t)k*N*XS;dif4(P,N,u);for(int i=0;i<N;i++){i32*o=B->V+((size_t)k*N+i)*N;rot4(o,P+(size_t)PS[2*i+1]*XS,i);for(int c=0;c<N;c++)nu[c]+=(float)o[c]*o[c];}}for(int c=1;c<N;c++)*nu=fmaxf(*nu,nu[c]);mxa(&NV,*nu);
  PROBE(i32*P=X[l]+2L*N*XS,o[N];dif4(P,N,u);memset(nu,0,4*N);for(int i=0;i<N;i++){rot4(o,P+(size_t)PS[2*i+1]*XS,i);for(int c=0;c<N;c++)nu[c]+=(float)o[c]*o[c];}for(int c=1;c<N;c++)*nu=fmaxf(*nu,nu[c]);mxa(&NW,*nu);)}
 LK;T_h+=t1-t0;T_c+=t2-t1;T_u+=now()-t2;UL;}
static void dig2(vd*a,vd*d,u64*c){intt(a);for(int i=0;i<N;i++){vd y=rep(a[i],OF2)>>D2;if(c)c[i]=y[0];d[i]=(y&131071)-65536;d[N+i]=(y>>17)-65536;}ntt(d);ntt(d+N);for(int i=0;i<2*N;i++)d[i]=rd(d[i]);}
static void share(View*t){const Par*p=t->p;vd*a=al(64*N),*c=al(64*N),*d=al(128*N);int k=t->k; // after a change of t->k call share again
#define DK(K_,z) (mw(d[w],p->K_[0][z][0],p->K_[0][z][1])+mw(d[N+w],p->K_[1][z][0],p->K_[1][z][1]))
#define ST(o) for(int w=0;w<2*N;w++)B->o[0][w]=d[w][0];
 for(int b=0;b<t->K;b++){Blk*B=t->B+b;if(b%k){ST(dS)for(int w=0;w<N;w++)c[w]=rd(DK(ks,w)),a[w]=S1(B->a0[w])-c[w];dig2(a,d,0);ST(dA)for(int w=0;w<N;w++)a[w]=rd(S1(B->a1[w])+DK(k2,PS[2*N-EX[w]]));}
  else{memset(B->dA,0,16*N);for(int w=0;w<N;w++)c[w]=S1(B->a0[w]),a[w]=S1(B->a1[w]);}
  dig2(a,d,0);ST(dB)for(int w=0;w<N;w++)a[w]=rd(c[w]+DK(k2,w));dig2(a,d,B->c);}free(a);free(c);free(d);}
static struct{View*t;int s;}BJ;static void bj(void*x,int i){int b=BJ.s*i,m=BJ.t->K-b;chain(BJ.t,b,m<BJ.s?m:BJ.s);}
static void prep(View*t,int th){BJ.t=t;BJ.s=8;pfor(th,(t->K+7)/8,bj,0);if(!NCK)share(t);} // core seconds in T_h + T_c + T_u
IL i64 mq(i64 x){return x+(x>>63&Q);}
IL u64 sw(i64 x,int bits){return(u64)((((i128)mq(x)<<bits)+Q/2)/Q)&(1ULL<<bits)-1;}
static u8*keys(const Par*p,Sec*o,const u32*sd,int k,u8*up){static __thread vd*a;if(!a)a=al(N*sizeof(vd));i16 e[VL][N];u64 y[N];o->k=k;memcpy(o->sd,sd,32);memset(e,0,sizeof e);if(NCK)k=7;
 for(int l=0;l<k;l++)gau(e[l],sd,0,l);for(int i=0;i<N;i++){vd x;for(int l=0;l<VL;l++)x[l]=e[l][i];a[i]=x;}ntt(a);for(int i=0;i<N;i++){vd x=rd(a[i]);for(int l=0;l<k;l++)o->S[l][i][0]=x[l],o->S[l][i][1]=(double)x[l]/Q;}
 if(NCK){for(int v=0;v<6;v++){int n=v<5?8:4;for(int l=0;l<n;l++)gau(e[l],sd,1,8*v+l);for(int i=0;i<N;i++){vd x={0},m={0},z={0};for(int l=0;l<n;l++){int g=v<5?P5[l/2<<2*v]:l/2?2*N-1:1;x[l]=p->kn[8*v+l][i][0];m[l]=o->S[v][PS[EX[i]*g&2*N-1]][0];z[l]=1LL<<LQ-(2-l%2)*NZ[v];}a[i]=rd(mv(m,z)-mv(x,S1(o->S[v+1][i][0])));}
   intt(a);for(int l=0;l<n;l++){for(int i=0;i<N;i++)y[i]=sw(a[i][l]+e[l][i],NB[v]);up=put(up,y,N,NB[v]);}}return up;}
 int n=TD+4*k-2;for(int k0=0;k0<n;k0+=VL){for(int l=0;l<VL&&k0+l<n;l++)gau(e[l],sd,1,k0+l); // key 1, key 2, then for j >= 1: shift S_(j-1) -> S_j, zero under S_j
  for(int i=0;i<N;i++){vd x={0},s={0},m={0},z={0};for(int l=0;l<VL&&k0+l<n;l++){int h=k0+l,u=h-TD+2,j=h<TD?0:u/4,g=u&1;s[l]=o->S[j][i][0];
    if(h<TD)x[l]=p->k1[h][i][0],m[l]=o->S[0][PS[EX[i]*5&2*N-1]][0],z[l]=1LL<<DR+ZB*h;else{z[l]=1LL<<D2+17*g;if(u&2)x[l]=p->k2[g][i][0],m[l]=j?0:o->S[0][PS[2*N-EX[i]]][0];else x[l]=p->ks[g][i][0],m[l]=o->S[j-1][i][0];}}
   a[i]=rd(mv(m,z)-mv(x,s));}
  intt(a);for(int l=0;l<VL&&k0+l<n;l++){int b=k0+l<TD?KB:RB;for(int i=0;i<N;i++)y[i]=sw(a[i][l]+e[l][i],b);up=put(up,y,N,b);}}return up;}
// m1 = keys, low parts; r[j][row] = the masks
static void gen(View*t,Sec*o,const u32*sd0,u8*m1,u16**r){static __thread vd*a;if(!a)a=al(N*sizeof(vd));u64*q=al(8L*N*t->nb);i16 e[N];u32 sd[8];memcpy(sd,sd0,32);
 for(int bad=1;bad;sd[7]+=bad){bad=0;u8*up=keys(t->p,o,sd,t->k,m1);
  for(int b=0;b<t->nb;b+=VL){for(int i=0;i<N;i++){vd x;for(int l=0;l<VL;l++)x[l]=t->a[(long)(b+l)*N+i];a[i]=mw(x,o->S[0][i][0],o->S[0][i][1]);}intt(a);
   for(int l=0;l<VL&&b+l<t->nb;l++){gau(e,sd,16,b+l);for(int i=0;i<N;i++)q[(long)(b+l)*N+i]=mq(e[i]-a[i][l]);}}
  for(int j=0;j<t->m;j++){u64*x=q+(long)t->sb[j]*N;for(int i=0;i<t->L[j]->rows;i++){bad|=x[i]==Q-1;u64 u=x[i]+DL/2,h=u/DL;r[j][i]=(PP-h)%PP;x[i]=((u-h*DL)<<t->lb-1)/(DL/2);}up=put(up,x,t->L[j]->rows,t->lb);}}free(q);}
static struct{View*t;i64*k1,*Y;vd*y;u8*lo;u16*top;double(*n)[N][2];}FJ;
static void fj(void*_,int j){View*t=FJ.t;const Blk*B=t->B+j;i64 s[N] __attribute__((aligned(64)))={0};double t0=now();
 for(int i=0;i<TD*N;i+=4){const i32*v=B->V+(size_t)i*N;__m512i y0=_mm512_set1_epi64(FJ.k1[i]),y1=_mm512_set1_epi64(FJ.k1[i+1]),y2=_mm512_set1_epi64(FJ.k1[i+2]),y3=_mm512_set1_epi64(FJ.k1[i+3]);
#define LV(r) _mm512_cvtepi32_epi64(_mm256_load_si256((void*)(v+r*N+h)))
  for(int h=0;h<N;h+=8){if(!(h&8))for(int r=4;r<8;r++)_mm_prefetch((char*)(v+r*N+h),_MM_HINT_T0);__m512i x=_mm512_madd52lo_epu64(*(__m512i*)(s+h),LV(0),y0),z=_mm512_madd52lo_epu64(_mm512_setzero_si512(),LV(1),y1);x=_mm512_madd52lo_epu64(x,LV(2),y2);z=_mm512_madd52lo_epu64(z,LV(3),y3);*(__m512i*)(s+h)=_mm512_add_epi64(x,z);}}
 int lb=t->lb;for(int i=0;i<N;i++)FJ.Y[(long)j*N+i]+=(i128)(s[i]&(1LL<<52)-1)*PP>>51-lb;LK;T_p+=now()-t0;UL;}
static void gj(void*_,int g){View*t=FJ.t;static __thread vd*a;if(!a)a=al(64*N);const vd*y=FJ.y;int lb=t->lb,j0=8*g,nb=t->K-j0<8?t->K-j0:8;i64 M=(i64)PP<<lb+1; // lanes = blocks
#define GL(f,u) ({vd x={0};for(int l=0;l<nb;l++)if(j0+l+u<=last(t,j0+l))x[l]=t->B[j0+l+u].f[i];x;})
 if(NCK){memset(a,0,64*N);const vd*d=t->B[j0].W;for(int n=0;n<NT;n++,d+=2*N){double(*x)[2]=FJ.n[2*NK[n]],(*z)[2]=x+N;int g=NG[n];for(int w=0;w<N;w++){int u=PS[EX[w]*g&2*N-1];a[w]+=mw(d[w],x[u][0],x[u][1])+mw(d[N+w],z[u][0],z[u][1]);}if(n%64==63||n==NT-1)for(int w=0;w<N;w++)a[w]=rd(a[w]);}}
 else for(int i=0;i<N;i++){int f=PS[2*N-EX[i]];vd z=rd(mv(y[i],GL(dB[0],0))+mv(y[N+i],GL(dB[1],0))+mv(y[f],GL(dA[0],0))+mv(y[N+f],GL(dA[1],0)));
  for(int u=1;u<t->k;u++){const vd*x0=y+(4*u-2)*N;z=rd(z+mv(x0[i],GL(dS[0],u))+mv(x0[N+i],GL(dS[1],u))+mv(x0[2*N+i],GL(dB[0],u))+mv(x0[3*N+i],GL(dB[1],u)));}a[i]=z;}
 intt(a);for(int l=0;l<nb;l++)for(int i=0;i<N;i++){long c=(long)(j0+l)*N+i;if(c>=t->cols)break;i64 z=(FJ.Y[c]+llrint(a[i][l]*((double)(2LL<<lb)/DL))+(1LL<<lb-2))%M;z=z<0?z+M:z;PROBE(if(RAW)RAW[c]=((z&(1LL<<lb-1)-1)-(1LL<<lb-2))*(1./(1LL<<lb));)z>>=lb-1;FJ.top[c]=z>>2;FJ.lo[c>>2]|=(z&3)<<2*(c&3);}}
// c = masks, two bits a column; top[col] stays with the server.  ex[j], if given: a clear vector for mask j, folded into top in the same pass (the one-message form without a check)
static void first2(View*t,const u8*m1,u8*c,u16*top,int th,const u16*const*ex){double t0=now();int n=4*t->k-2,m=t->m;u64 z[N];FJ.t=t;FJ.k1=al(8*TD*N);vd*b=al(64*N);FJ.y=al(64L*N*n);
 if(NCK){n=0;if(!FJ.n)FJ.n=al(16*48*N);for(int v=0;v<6;v++){for(int l=0;l<(v<5?8:4);l++){m1=get(m1,z,N,NB[v]);for(int i=0;i<N;i++)b[i][l]=(i128)z[i]*Q>>NB[v];}ntt(b);for(int i=0;i<N;i++){vd x=rd(b[i]);for(int l=0;l<8;l++)FJ.n[8*v+l][i][0]=x[l],FJ.n[8*v+l][i][1]=(double)x[l]/Q;}}}
 else{m1=get(m1,(u64*)FJ.k1,TD*N,KB);for(int i=0;i<TD*N;i++)FJ.k1[i]<<=52-KB;}
 for(int h=0;h<n;h+=8){memset(b,0,64*N);for(int l=0;l<8&&h+l<n;l++){m1=get(m1,z,N,RB);for(int i=0;i<N;i++)b[i][l]=rint(((i64)(z[i]<<64-RB)>>64-RB)*((double)Q/(1LL<<RB)));}ntt(b);for(int i=0;i<N;i++){vd x=rd(b[i]);for(int l=0;l<8&&h+l<n;l++)FJ.y[(long)(h+l)*N+i]=S1(x[l]);}}free(b);
 i32*x[2*m];i64*Y[2*m],*E=ex?al(8*t->cols+64):0;FJ.Y=al(8L*N*t->K);memset(FJ.Y,0,8L*N*t->K);for(int j=0;j<m;j++){int R=t->L[j]->rows;u64*u=al(8L*R);x[j]=al(4L*R);m1=get(m1,u,R,t->lb);for(int i=0;i<R;i++)x[j][i]=2*u[i]+1-(1<<t->lb);free(u);}double t1=now();
 for(int j=0,e;j<m;j=e){const i32*v[2*m];int nv=0;for(e=j;e<m&&t->L[e]==t->L[j];e++){v[nv]=x[e];Y[nv++]=FJ.Y+t->off[e];if(ex&&ex[e]){i32*u=x[m+e]=al(4L*t->L[e]->rows);for(int i=0;i<t->L[e]->rows;i++)u[i]=cen(ex[e][i]);v[nv]=u;Y[nv++]=E+t->off[e];}}mulv(t->L[j],v,nv,Y,th);}double t2=now();
 for(int b=0;b<t->K;b+=t->k){for(int i=0;i<N;i++)z[i]=t->B[last(t,b)].c[i]>>34-MB;c=put(c,z,N,MB);}FJ.lo=c;FJ.top=top;memset(c,0,(t->cols+3)/4);if(!NCK)pfor(th,t->K,fj,0);double t3=now();pfor(th,(t->K+7)/8,gj,0);
 if(ex){for(int j=0;j<m;j++)if(ex[j]){for(long i=t->off[j];i<t->off[j+1];i++)top[i]=mp(top[i]+E[i]);free(x[m+j]);}free(E);}
 for(int j=0;j<m;j++)free(x[j]);free(FJ.k1);free(FJ.y);free(FJ.Y);T_k+=t1-t0;T_s+=t2-t1;T_f+=now()-t3;}
static void first(View*t,const u8*m1,u8*c,u16*top,int th){first2(t,m1,c,top,th,0);}
// w[col]; defined for every string c.  Residuals in units of DL/2 include the rounding to two bits (uniform on +-1/4, variance 1/48): z = zm()
static void dec(View*t,Sec*o,const u8*mk,u16*w){static __thread vd*a;if(!a)a=al(N*sizeof(vd));int k=t->k,nb=t->K,ng=(nb+k-1)/k;u64 z[N];double*c=al(8L*N*(ng+VL));const u8*lo=mk+(size_t)ng*(N*MB/8);
 for(int b=0;b<ng;b+=VL){for(int l=0;l<VL;l++){if(b+l<ng)get(mk+(size_t)(b+l)*(N*MB/8),z,N,MB);for(int i=0;i<N;i++)a[i][l]=(i64)(2*z[i]+1<<LQ-1-MB)-OF2;}for(int i=0;i<N;i++)a[i]=rd(a[i]);ntt(a);for(int i=0;i<N;i++){vd x=rd(a[i]);for(int l=0;l<VL&&b+l<ng;l++)c[(size_t)(b+l)*N+i]=x[l];}}
 for(int b=0;b<nb;b+=VL){for(int i=0;i<N;i++){vd x={0},y={0};for(int l=0;l<VL&&b+l<nb;l++)x[l]=c[(size_t)((b+l)/k)*N+i],y[l]=o->S[NCK?6:last(t,b+l)-b-l][i][0];a[i]=mv(x,y);}intt(a);
  for(int l=0;l<VL&&b+l<nb;l++)for(int i=0;i<N;i++){long h=(long)(b+l)*N+i;if(h>=t->cols)break;u64 x=mq(a[i][l])+(lo[h>>2]>>2*(h&3)&3)*(DL/4)+DL/2,u=x/DL;w[h]=u%PP;PROBE(if(XZ)XZ[h]=(double)(x-u*DL)*(2./DL)-1+RAW[h];)double e=fabs((double)(x-u*DL)*(2./DL)-1);ZE+=e*e;ZM=e>ZM?e:ZM;}}ZN+=t->cols;free(c);}
static double zm(){return.75/sqrt(ZE/ZN-1./48);} // margin in deviations of the noise before the rounding
