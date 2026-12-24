// private read after 2026/1816: any plaintext vector, packing matrix in coefficient form (after 2026/1934), approximate gadget (after 2025/1352)
#include "arith.h"
#include "kernels.h"
#define ZB 8   // key 1: TD digits of ZB bits, DR low bits dropped
#define TD 3
#define DR (32-ZB*TD)
#define AB 16  // bits of a', b'
#define BB 10
typedef struct{u32 seed[8];size_t rows;double(*A)[2];double k1[TD][N][2],k2[2][N][2];i32*a;}Pub; // a = NTT(a_j); A[j][v] = a_j(-v)
typedef struct{u8*D;u32*U;i32 d2[2][N];u32 a[N];}Blk;
static double ND,NU,NW,NR;
#ifndef LU
#define LU 8e10   // limits of the decode-failure lemma
#endif
#define LW 2.9e10
static __thread u32 FM;static __thread int FS; // FM = slots whose online table failed a test
#define BAD (FM|=1u<<FS)
static Pub*pub(const u32*seed,size_t rows,int srv){Pub*p=al(sizeof(Pub));memcpy(p->seed,seed,32);p->rows=rows;p->a=al(4*rows+4*N*VL);memset(p->a+rows,0,4*N*VL);i32 t[N];
 for(size_t j=0;j<rows/N;j++)uni(p->a+j*N,seed,1,j);
 for(int k=0;k<TD+2;k++){uni(t,seed,2,k);double(*o)[2]=k<TD?p->k1[k]:p->k2[k-TD];for(int i=0;i<N;i++)o[i][0]=t[i],o[i][1]=t[i]/(double)Q;}
 if(srv){p->A=al(16*rows);for(size_t j=0;j<rows/N;j++)for(int v=0;v<N;v++){double x=p->a[j*N+PS[2*N-EX[v]]];p->A[j*N+v][0]=x;p->A[j*N+v][1]=x/Q;}}return p;}
#define HS (N+16)
static void hint(const Pub*p,const u8*D,i32*H){static __thread vd*a,*s;if(!a)a=al(N*sizeof(vd)),s=al(N*sizeof(vd)); // H[v][column]
 for(int c=0;c<N;c+=VL){memset(s,0,N*sizeof(vd));vd nd={0};for(size_t j=0;j<p->rows/N;j++){
   for(int i=0;i<N/4;i++){vi w=*(const vi*)(D+dof(j*N+4*i,c))^(i32)0x80808080;a[4*i]=I2D(w<<24>>24);a[4*i+1]=I2D(w<<16>>24);a[4*i+2]=I2D(w<<8>>24);a[4*i+3]=I2D(w>>24);
    nd+=a[4*i]*a[4*i]+a[4*i+1]*a[4*i+1]+(a[4*i+2]*a[4*i+2]+a[4*i+3]*a[4*i+3]);
   }
   ntt(a);double(*A)[2]=p->A+j*N;for(int v=0;v<N;v++)s[v]+=mw(a[v],A[v][0],A[v][1]);}
  for(int l=0;l<VL;l++){mxa(&ND,nd[l]/p->rows);if(nd[l]>6100.*p->rows)BAD;}for(int v=0;v<N;v++)*(viu*)(H+(size_t)v*HS+c)=D2I(mw(s[v],NI[0],NI[1]));}}
IL vi dg(vi*h,int zb){vi d=*h<<(32-zb)>>(32-zb);*h=(*h>>zb)+((*h>>(zb-1))&1);return d;}
#define XS (N+32)
IL void rot(i16*restrict o,const i16*restrict t,int r){int s=r>>11&1;r&=N-1;if(s){for(int i=0;i<N-r;i++)o[r+i]=-t[i];memcpy(o,t+N-r,2*r);}else{memcpy(o+r,t,2*(N-r));for(int i=0;i<r;i++)o[i]=-t[N-r+i];}}
static void dif(i16*P,int n,i16*restrict t){if(n<2)return;int h=n/2,st=2*N/n;for(int j=0;j<h;j++){i16*restrict a=P+(size_t)j*XS,*restrict b=a+(size_t)h*XS;for(int i=0;i<N;i++){i16 x=a[i],y=b[i];t[i]=x-y;a[i]=x+y;}rot(b,t,st*j);}dif(P,h,t);dif(P+(size_t)h*XS,h,t);}
static int UMX;static i64 sq(const i16*P,int n){i64 s=0;for(int j=0;j<n;j++)for(int i=0;i<N;i++)s+=(i32)P[(size_t)j*XS+i]*P[(size_t)j*XS+i];return s;} // the transform is sqrt(n) x an isometry: a wrap shows
// ND, NU, NW, NR: greatest squared column norms seen: D / rows, U, dropped digits, rounding of a'
#define HI(x) (((x)>>DR)+((x)>>(DR-1)&1))
static void compile(const i32*X,u32*U){static __thread i16*P;if(!P)P=al(2*N*XS);i16 t[3][N] __attribute__((aligned(64)));
 float nu[N]={0},nw[N]={0};{for(int j=0;j<N;j++)for(int i=0;i<N;i++)P[(size_t)j*XS+i]=X[(size_t)j*XS+i]<<(32-DR)>>(32-DR);i64 s0=sq(P,N);dif(P,N,t[2]);if(sq(P,N)!=s0*N)UMX=65536,BAD;for(int i=0;i<N;i++){rot(t[0],P+(size_t)PS[2*i+1]*XS,i);for(int c=0;c<N;c++)nw[c]+=(float)t[0][c]*t[0][c];}}
 for(int k=0;k<TD;k++){for(int j=0;j<N;j++)for(int i=0;i<N;i++){i32 h=HI(X[(size_t)j*XS+i]);for(int l=0;l<k;l++)h=(h>>ZB)+(h>>(ZB-1)&1);P[(size_t)j*XS+i]=k<TD-1?h<<(32-ZB)>>(32-ZB):h;}
  i64 s0=sq(P,N);dif(P,N,t[2]);if(sq(P,N)!=s0*N)UMX=65536,BAD;
  for(int i=0;i<N;i+=2){for(int e=0;e<2;e++)rot(t[e],P+(size_t)PS[2*(i+e)+1]*XS,i+e);u16 m=0;
   for(int b=0;b<32;b++){u32*o=U+uof(k*N+i,64*b);for(int c=0;c<64;c++){i16 x=t[0][64*b+c],y=t[1][64*b+c];o[c]=(u16)x|(u32)(u16)y<<16;u16 f=x<0?-x:x,g=y<0?-y:y;m=m>f?m:f;m=m>g?m:g;}}if(m>UMX)UMX=m;if(m>=32768)BAD;
   for(int c=0;c<N;c++)nu[c]+=(float)t[0][c]*t[0][c]+(float)t[1][c]*t[1][c];
  }}
 for(int c=1;c<N;c++)*nu=fmaxf(*nu,nu[c]),*nw=fmaxf(*nw,nw[c]);mxa(&NU,*nu);mxa(&NW,*nw);if(*nu>LU||*nw>LW)BAD;
}
#define GS (N+2)
// chain on up to VL blocks.  U given: store digits, compile (and test).  yk[k][slot] given (lanes = blocks, each its own client): online, bo = key-1 term in NTT form
static void chain(const Pub*p,i32**H,Blk**B,int nb,vd(*yk)[N],vd*bo){static __thread vi*AG,*bf;static __thread vd*a,*d,*a0;static __thread i32*X[VL];
 if(!AG){AG=al(sizeof(vi)*N*GS);bf=al(sizeof(vi)*8*N);a=al(N*sizeof(vd));a0=al(N*sizeof(vd));d=al((TD+2)*N*sizeof(vd));}
 int st=!!B[0]->U;if(st)for(int l=0;l<nb;l++)if(!X[l])X[l]=al(4*N*XS),memset(X[l],0,4*N*XS);
 for(int u=0;u<N;u+=8){for(int t=0;t<8;t++){int e=P5[u+t&1023],v=PS[u&1024?e:2*N-e];for(int c=0;c<N;c++){vi x={0};for(int l=0;l<nb;l++)x[l]=H[l][(size_t)v*HS+c];a[c]=I2D(x);}
   ntt(a);for(int w=0;w<N;w++)bf[w*8+t]=D2I(rd(a[w]));}for(int w=0;w<N;w++)memcpy(AG+(size_t)w*GS+u,bf+w*8,8*sizeof(vi));}
 if(yk)memset(bo,0,N*sizeof(vd));
 for(int s=0;s<2;s++){for(int l=1023;l>=0;l--){if((l&7)==7)for(int w=0;w<N;w++){int g=LG[w];const vi*r=AG+(size_t)w*GS+((g^s<<10)&1024);for(int t=0;t<8;t++)bf[t*N+w]=r[g+l-7+t&1023];}
   const vi*ag=bf+(l&7)*N;if(l==1023){for(int w=0;w<N;w++)a[w]=I2D(ag[w]);continue;}
   intt(a);int g=s?2*N-P5[l]:P5[l];
   for(int i=0;i<N;i++){vi h=D2I(a[i]);if(st)for(int z=0;z<nb;z++)X[z][(size_t)(g/2)*XS+i]=h[z];h=HI(h);for(int k=0;k<TD-1;k++)d[k*N+i]=I2D(dg(&h,ZB));d[(TD-1)*N+i]=I2D(h);}
   for(int k=0;k<TD;k++)ntt(d+k*N);
   for(int w=0;w<N;w++){int z=PS[EX[w]*g&2*N-1];vd x=I2D(ag[w]);for(int k=0;k<TD;k++)x+=mw(d[k*N+w],p->k1[k][z][0],p->k1[k][z][1]);a[w]=x;
    if(yk){vd y=bo[w];for(int k=0;k<TD;k++)y+=mv(d[k*N+w],yk[k][z]);bo[w]=y;}}}
  if(!s)memcpy(a0,a,N*sizeof(vd));}
 intt(a);for(int i=0;i<N;i++){vi h=D2I(a[i]*S1(1.0/1024));d[i]=I2D(dg(&h,11));d[N+i]=I2D(h);}ntt(d);ntt(d+N);
 for(int w=0;w<N;w++){for(int k=0;k<2;k++){vd x=rd(d[k*N+w]);vi y=D2I(x);for(int l=0;l<nb;l++)B[l]->d2[k][w]=y[l];a0[w]+=mw(x,p->k2[k][w][0],p->k2[k][w][1]);}if(yk)bo[w]=rd(bo[w]);}
 intt(a0);vd nr={0};for(int i=0;i<N;i++){vd x=a0[i]*S1((double)(1<<AB)/Q);vi y=D2I(x);x-=I2D(y);nr+=x*x;if(i==N-1)for(int l=0;l<nb;l++){mxa(&NR,nr[l]);if(nr[l]>190)FM|=1u<<l;}for(int l=0;l<nb;l++)B[l]->a[i]=y[l]&(1<<AB)-1;}
 if(st)for(int l=0;l<nb;l++)FS=l,compile(X[l],B[l]->U);}
static void prep(const Pub*p,Blk*B,int nb){static __thread i32*H[VL];for(int b=0;b<nb;b+=VL){int m=nb-b<VL?nb-b:VL;Blk*q[VL];
  for(int l=0;l<m;l++){if(!H[l])H[l]=al(4*N*HS);q[l]=B+b+l;if(!q[l]->U)q[l]->U=al(2*TD*N*N);hint(p,q[l]->D,H[l]);}chain(p,H,q,m,0,0);}}
typedef struct{i8 s[N];double S[N][2];u32 nu[8],y1[TD*N];i32 y2[2][N];}Qry; // sent with the query words: nonce nu, y1, y2 (canonical words mod q)
IL double cn(double x){x+=x<0?Q:0;return x>=Q?x-Q:x;}
IL u32 swd(double x,int bits,u32 u){return (u32)((i64)floor(x*((double)(1LL<<bits)/Q)+(u>>12)*(1./(1<<20))+1./(1<<21))<<(32-bits));} // client rounding with fresh dither: mean zero
#define G1 5   // automorphism of key 1
IL u32 sw(double x,int bits){return (u32)(llrint(x*((double)(1LL<<bits)/Q))<<(32-bits));}
static void enc(const Pub*p,Qry*o,const u32*sd,u32 tag,const u32*sel,int ns,int bits,u32*q){static __thread vd*a;static __thread u8*u;static __thread size_t un;if(!a)a=al(N*sizeof(vd));if(un<p->rows)free(u),u=al(un=p->rows);
 memset(u,0,p->rows);for(int i=0;i<ns;i++)u[sel[i]]=1;i8 e[N];
 for(size_t j=0;j<p->rows/N;j+=VL){for(int i=0;i<N;i++){vi x;for(int l=0;l<VL;l++)x[l]=p->a[(j+l)*N+i];a[i]=mw(I2D(x),o->S[i][0],o->S[i][1]);}intt(a);
  for(int l=0;l<VL&&j+l<p->rows/N;l++){gau(e,sd,tag,j+l);u32 z[N];xof(z,4*N,sd,tag,j+l,2);for(int i=0;i<N;i++)q[(j+l)*N+i]=swd(cn(e[i]-a[i][l]+(double)(Q/256)*u[(j+l)*N+i]),bits,z[i]);}}}
static void keys(const Pub*p,Qry*o,const u32*sd){static __thread vd*a;if(!a)a=al(N*sizeof(vd));i8 e[VL][N];gau(o->s,sd,0,0);
 for(int i=0;i<N;i++)a[i]=S1(o->s[i]);ntt(a);for(int i=0;i<N;i++){double x=rd(a[i])[0];o->S[i][0]=x;o->S[i][1]=x/Q;}
 for(int k0=0;k0<TD+2;k0+=VL){for(int l=0;l<VL;l++)if(k0+l<TD+2)gau(e[l],sd,1,k0+l);else memset(e[l],0,N);
  for(int i=0;i<N;i++){vd x;for(int l=0;l<VL;l++)x[l]=e[l][i];a[i]=x;}ntt(a);vd z={0};for(int l=0;l<VL;l++){int k=k0+l;z[l]=k<TD?1LL<<(DR+ZB*k):k<TD+2?1<<(10+11*(k-TD)):0;}
  for(int i=0;i<N;i++){vd x={0},y={0};for(int l=0;l<VL&&k0+l<TD+2;l++){int k=k0+l;x[l]=k<TD?p->k1[k][i][0]:p->k2[k-TD][i][0];y[l]=o->S[PS[k<TD?EX[i]*G1&2*N-1:2*N-EX[i]]][0];}
   a[i]=rd(a[i]-mw(x,o->S[i][0],o->S[i][1])+mv(y,z));for(int l=0;l<VL&&k0+l<TD+2;l++){int k=k0+l;if(k>=TD)o->y2[k-TD][i]=cn(a[i][l]+Q/2)-Q/2;}}
  intt(a);for(int l=0;l<VL&&k0+l<TD;l++)for(int i=0;i<N;i++)o->y1[(k0+l)*N+i]=cn(a[i][l]);}xof(o->nu,32,sd,4,0,0);}
static Co kco(Qry**R,int C){u32*y=al(4*TD*N*(size_t)C);const u32**v=malloc(8*C);for(int c=0;c<C;c++){u32*z=y+(size_t)c*TD*N;v[c]=z;xof(z,4*TD*N,R[c]->nu,9,0,0);for(int i=0;i<TD*N;i++)z[i]=swd(R[c]->y1[i],32,z[i]);}Co o=cohort(v,C,TD*N,1,32);free(y);free(v);return o;} // the server scales key 1 to 2^32 with dither from PRG(nu)
// out[c][b][N] = b' (BB bits)
static void answer(const Pub*p,const Blk*B,int nb,Qry**R,const u32*const*qv,int C,int bits,u16*out){u32*sm=calloc(C,4),*Y=al(4*(size_t)N*(C+VL));int G=(C+VL-1)/VL;vd*y=al(2*G*N*sizeof(vd)),*a=al(N*sizeof(vd));
 for(int c=0;c<C;c++){u32 s=0;for(size_t i=0;i<p->rows;i++)s+=qv[c][i];sm[c]=s*128;}Co cq=cohort(qv,C,p->rows,0,bits),ck=kco(R,C);
 for(int g=0;g<G;g++)for(int k=0;k<2;k++)for(int i=0;i<N;i++){vd x={0};for(int l=0;l<VL&&g*VL+l<C;l++)x[l]=R[g*VL+l]->y2[k][i];y[(g*2+k)*N+i]=x;}
 for(int b=0;b<nb;b++){memset(Y,0,4*(size_t)N*C);scan(B[b].D,&cq,Y);packk((u8*)B[b].U,&ck,Y);
  for(int g=0;g<G;g++){for(int i=0;i<N;i++)a[i]=mv(y[g*2*N+i],S1(B[b].d2[0][i]))+mv(y[(g*2+1)*N+i],S1(B[b].d2[1][i]));intt(a);
   for(int l=0;l<VL&&g*VL+l<C;l++){int c=g*VL+l;size_t o=((size_t)c*nb+b)*N;for(int i=0;i<N;i++){u32 x=Y[(size_t)c*N+i]-sm[c]+sw(a[i][l],32);out[o+i]=(x+(1u<<(31-BB)))>>(32-BB);}}}
  }cofree(&cq);cofree(&ck);free(sm);free(Y);free(y);free(a);}
static void recover(const Qry*o,const u32*const*ap,const u16*bp,int nb,u8*m){static __thread vd*a;if(!a)a=al(N*sizeof(vd));
 for(int b=0;b<nb;b+=VL){for(int i=0;i<N;i++){vi x={0};for(int l=0;l<VL&&b+l<nb;l++)x[l]=ap[b+l][i];a[i]=I2D(x<<(32-AB)>>(32-AB));}ntt(a);for(int i=0;i<N;i++)a[i]=mw(a[i],o->S[i][0],o->S[i][1]);intt(a);
  for(int l=0;l<VL&&b+l<nb;l++)for(int i=0;i<N;i++){i32 sa=a[i][l];size_t z=(size_t)(b+l)*N+i;u32 v=((u32)bp[z]<<(AB-BB))+sa;m[z]=(v+(1<<(AB-9)))>>(AB-8);}}}
