// sumcheck over calls and the uncommitted Keccak layers. Default: long messages in clear; HIDDEN: handed to an outer proof (outer.h); NODE: prover only, end vectors left to the caller
#include <params.h>
#ifdef HIDDEN
#include "outer.h"
F sb_U[2][1600],sb_S[2][1600],sb_v[2];
#endif
#ifndef CHL
#define CHL ((NCALL+63)/64) // blocks c>>6 in [CHL,CH) are committed data only (no permutation; Uout unused there; s2 sums over c>>6<CHL only)
#endif
#ifndef SHAPE_AT_RUN_TIME
enum{CH_=CH,CL_=CHL,LCP_=LCP};
#endif
#ifndef STOP
#define STOP abort // a challenge lies in the subfield
#endif
#undef KC
#undef L1
#undef L0
#undef PX
#include "layer_kernels.h"
#ifdef NODE
#define LAST(t,u,S) (memcpy(kb_u[1],u,25600),memcpy(kb_s[1],S,25600))
#define CLAIM(t,v)
#else
#define LAST(t,u,S) tr_send(t,S,1600)
#define CLAIM(t,v) tr_pub(t,&v,16)
#endif

// protocol
typedef struct{F tau[4],om[128],r[24],th,kap[15],v,top[16];}St;
static int SK; // the tables repeat along the first SK coordinates, which are kept in top
static int NE,NH,LN_,SP=3; enum{NR=HR,FULL=1}; double sb_tm[12];
#define tm sb_tm
typedef struct Cx{V sum[8][256*6]; F ma[8][2048]; LM lto,lq,lqi; u64 lev[16][32]; F q[16],bw[248]; KT kt; V*bb,*tbl; KW*kw;}Cx; static Cx*cx;
#define BB cx->bb
#define TBL cx->tbl
OWN V ACC[256*6];
#define SUM cx->sum
#ifdef _OPENMP
#include <omp.h>
#else
#define omp_get_max_threads() 1
#endif
// n equal jobs are cut into this many parts each, so that all threads get the same share
static int parts(int n,int per){int t=omp_get_max_threads(),p=t; while(!(p&1)&&n>1)p/=2,n/=2; return p<per?p:per;}
// adds a part's accumulators to those of its job
static void gather(V*to,int n){_mm_sfence(); _Pragma("omp critical(gather)") for(int i=0;i<n;i++)to[i]=vx(to[i],ACC[i]);}
#define MA cx->ma
#define Lev cx->lev
#define Lto cx->lto
#define Lq cx->lq
#define Lqi cx->lqi
#define Q cx->q
#define BW cx->bw
#define FM cx->kt.FM
#define CT cx->kt.CT
#define RM cx->kt.RM
#define IY cx->kt.IY
int sb_fl=-1; size_t sb_fo; u8 sb_fbit;
#define FL sb_fl
#define FO sb_fo
#define FBIT sb_fbit
// fault: layer, byte offset in BB, bit
int sb_s1,sb_chl=-1,sb_chs=0;
#define CH_L sb_chl
#define CH_S sb_chs
// cheating prover: layer, stage
#include <x86intrin.h>
#ifdef NODE
#define TM(i)
#else
#define TM(i) {double t_=now(); tm[i]+=t_-t0; t0=t_;}
#endif
static void eqt(const F*r,int n,F*o){o[0]=F1; for(int t=0;t<n;t++)for(int i=(1<<t)-1;i>=0;i--){F x=fm(o[i],r[t]); o[2*i]=fx(o[i],x); o[2*i+1]=x;}} // first variable = top bit
static void gatew(const St*s,F*u){F p=F1; for(int b=0;b<128;b++){for(int y=0;y<5;y++){u[64*(5*y+(b>>6))+(b&63)]=fm(s->kap[3*y],p); u[64*(5*y+2+(b>>6))+(b&63)]=fm(s->kap[3*y+1],p); if(b<64)u[64*(5*y+4)+b]=fm(s->kap[3*y+2],p);} p=fm(p,s->th);}}
static void kwmk(const St*s,int t0,KW*k,int rows){int n=NE-t0; F*e=malloc(16<<n); eqt(s->r+t0,n,e);
 _Pragma("omp parallel for if(n>5)") for(int i=0;i<(1<<n);i++){if(t0<=NH&&(i&((1<<LCP_)-1))>=CL_)continue; int o=t0<=NH?(i>>LCP_)*CL_+(i&((1<<LCP_)-1)):i; for(int y=0;y<rows;y++){F a=lm_ap(&Lto,fm(e[i],s->kap[3*y])),b=lm_ap(&Lto,fm(e[i],s->kap[3*y+1])),c=lm_ap(&Lto,fm(e[i],s->kap[3*y+2]));
  k[5*o+y]=(KW){a,b,fx(_mm_unpacklo_epi64(a,b),_mm_unpackhi_epi64(a,b)),fx(c,_mm_slli_si128(c,8))};}} free(e);}
static void lagr(F z,int m,F*L){for(int d=0;d<(1<<m);d++)L[d]=fx(z,WF[d]); finvn(L,1<<m); F s=sk(m,z); for(int d=0;d<(1<<m);d++)L[d]=fm(L[d],s);}
static void cjs(const St*s,F*c){F b[4]; for(int i=0;i<4;i++)b[i]=IO[th[i]]; conj8(s->tau,b,4,c);}
static F heval(F*h,F z){F a[512]; memcpy(a,h,16*512); for(int k=8;k>=0;k--){F s=sk(k,z); for(int i=0;i<(1<<k);i++)a[i]=fx(a[i],fm(s,a[i+(1<<k)]));} return a[0];}
static F cub(F t,F*m,F x){F m1=fx(t,fx(m[1],m[2])); return fx(m[0],fm(x,fx(m1,fm(x,fx(m[1],fm(x,m[2]))))));}
static void LT(F al,const F*rz,int rows,F*u){F E[64],c[5][64],ap[25]; eqt(rz,6,E); ap[0]=F1; for(int i=1;i<25;i++)ap[i]=i<5*rows?fm(ap[i-1],al):F0; memset(c,0,sizeof c);
 for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<64;z++){F w=fm(ap[PIx(x,y)],E[(z+RHO[x+5*y])&63]); u[64*(x+5*y)+z]=w; c[x][z]=fx(c[x][z],w);}
 for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<64;z++)u[64*(x+5*y)+z]=fx(u[64*(x+5*y)+z],fx(c[(x+1)%5][z],c[(x+4)%5][(z+1)&63]));}
static void Linv(const F*b,F*a){F c[5][64],d[5][64]; memset(c,0,sizeof c); for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<64;z++){F w=b[64*PIx(x,y)+((z+RHO[x+5*y])&63)]; a[64*(x+5*y)+z]=w; c[x][z]=fx(c[x][z],w);}
 for(int i=0;i<7;i++){int s=i<6?(1<<i)%5:2,r=i<6?1<<i:0; for(int x=0;x<5;x++)for(int z=0;z<64;z++)d[x][z]=fx(c[x][z],fx(c[(x+5-s)%5][z],c[(x+s)%5][(z-r)&63])); memcpy(c,d,sizeof c);}
 for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<64;z++)a[64*(x+5*y)+z]=fx(a[64*(x+5*y)+z],fx(c[(x+4)%5][z],c[(x+1)%5][(z-1)&63]));}
static void laur(St*s,F*u,F*h,F tn){F ti=finv(tn),v=F0,w=F0; for(int i=254;i>=127;i--)v=fx(fm(v,tn),h[i]); for(int i=0;i<127;i++)w=fm(fx(w,h[i]),ti); s->v=fx(v,w);
 F pw[128]; pw[0]=F1; for(int b=1;b<128;b++)pw[b]=fm(pw[b-1],ti);
 for(int p=0;p<15;p++)s->kap[p]=fdot(u+64*(5*(p/3)+2*(p%3)),pw,p%3==2?64:128);
 s->th=tn;}
static void nextw(St*s,F z,F*rho){for(int i=0;i<4;i++)s->tau[i]=IO[rv[i]]; lagr(z,7,s->om); memcpy(s->r,rho,16*NE);}
// a round on a coordinate along which the tables repeat: T[a][j] are the sums of the 2^sp parts
static F flat_round(Tr*t,St*s,int r,int sp,F(*T)[8],F*g,F*m){F ea[8],x=s->top[r]; eqt(s->r,sp,ea); m[0]=m[1]=m[2]=F0;
 for(int j=0;j<8;j++){F a=F0; for(int i=0;i<1<<sp;i++)a=fx(a,fm(ea[i],T[i][j])),ea[i]=fs(ea[i]); m[0]=fx(m[0],fm(fm(g[j],fx(F1,x)),a)); x=fs(x);}
 tr_send(t,m,3); F p=tr_ch(t,2); x=s->top[r]; for(int j=0;j<8;j++)g[j]=fm(g[j],fx(fx(F1,x),p)),x=fs(x); return s->top[r]=p;}
static F rcw(const St*s,int l){F a=F0,p=s->kap[0]; for(int z=0;z<64;z++){if(RC[24-NR+l]>>z&1)a=fx(a,p); p=fm(p,s->th);} F e[1<<LCP_],q=F0; eqt(s->r+NH,LCP_,e); for(int i=0;i<CL_;i++)q=fx(q,e[i]); return fm(a,q);}
#ifdef HIDDEN
// Om(p,beta)=sum_j g_j (kap_p th^beta)^(2^j)
static void omega(const St*s,const F*g,F*Om){static V P[8][32]; F x=F1; for(int b=0;b<128;b++){((F*)P[0])[b]=x; x=fm(x,s->th);} for(int j=1;j<8;j++)for(int i=0;i<32;i++)P[j][i]=vs(P[j-1][i]);
 for(int p=0;p<15;p++){V k[8]; x=s->kap[p]; for(int j=0;j<8;j++){k[j]=_mm512_broadcast_i32x4(fm(g[j],x)); x=fs(x);} for(int i=0;i<(p%3==2?16:32);i++){V l=_mm512_setzero_si512(),h=l,m=l; U() for(int j=0;j<8;j++){V y=P[j][i]; l=vx(l,CL(k[j],y,0)); h=vx(h,CL(k[j],y,0x11)); m=vx3(m,CL(k[j],y,1),CL(k[j],y,0x10));} VS(Om+64*(5*(p/3)+2*(p%3))+4*i,vred(vx(l,_mm512_bslli_epi128(m,8)),vx(h,_mm512_bsrli_epi128(m,8))));}}}
static int hidH(Tr*t,F*h,int n){F m[384]; memcpy(m,h,16*127); memcpy(m+127,h+128,16*(n-127)); return ob_hide(t,m,2*n);}
#ifndef END
#define END 2 // 1: 22 elements in clear; 2: two hidden Laurent rounds + 2 elements
#endif
#ifndef TRI
#define TRI 2 // hidden multivariate groups: the LCP tile bits and TRI-1 triples before them
#endif
#ifdef SBP // the last six rounds, three at a time
#define R0 (NE-6)
#define GS(r) 3
#else
#define R0 (TRI?NH-3*(TRI-1):NE)
#define GS(r) ((r)<NH||LCP_==3?3:2)
#endif
void end_prove(Tr*,const F*,F*,F*,int); int end_verify(Tr*,F*,F*,int,F*),end_hid(Tr*,const F*,F*,F*); extern int(*end_hide)(Tr*,const void*,int),pl_cm; extern void(*end_term)(int,int,const F*,int),(*end_close)(F); extern F pl_dl,end_c;
// pending hidden addend of the running claim: sum pw_j msg_j
static F pw[512]; static int pid,pn;
static F pendH(int id,F z){pw[0]=F1; for(int k=0;k<9;k++){F s=sk(k,z); for(int i=0;i<1<<k;i++)pw[(1<<k)+i]=fm(pw[i],s);} F r=pw[127]; memmove(pw+127,pw+128,16*254); pid=id;pn=381; return r;}
static void flush(F c){for(int i=0;i<pn;i++)pw[i]=fm(pw[i],c); ob_term(pid,0,pw,pn);}
// hidden round on k variables (4^k monomial coefficients, first variable = top digit): cf*pending + sum over the cube = v
static void grp(Tr*t,const St*s,int r,int k,F*m,F cf,F v,F*g,F*rho){int id=ob_hide(t,m,2<<2*k); flush(cf); for(int i=0;i<1<<2*k;i++){int o=1; for(int j=0;j<k;j++)o&=(i>>2*j&3)>0; pw[i]=o?F1:F0;} ob_term(id,0,pw,1<<2*k); ob_close(v); tr_xof(t,0,rho+r,k);
 pw[0]=F1; for(int i=0;i<k;i++){F p=rho[r+i],x=s->r[r+i]; for(int a=(1<<2*i)-1;a>=0;a--){pw[4*a]=pw[a]; for(int e=1;e<4;e++)pw[4*a+e]=fm(pw[4*a+e-1],p);} for(int j=0;j<8;j++){g[j]=fm(g[j],fx(fx(F1,x),p)); x=fs(x);}} pid=id;pn=1<<2*k;}
static void terml(Tr*t,St*s,int id,F tn,F h0){F w[254],ti=finv(tn); w[126]=ti; w[127]=tn; for(int i=1;i<127;i++)w[126-i]=fm(w[127-i],ti),w[127+i]=fm(w[126+i],tn); tr_send(t,&s->v,1); ob_term(id,0,w,254); ob_close(fx(s->v,h0));}
#endif
static int small(F z){return fe(fsn(z,64),z);}
static int verify_layer(Tr*t,St*s,int l,F*s2){int rows=(l==NR-1&&!FULL)?1:5; F y[8],c[8],g[8],h[512],L[128],rho[24],rz[6],m[3],b[25]; static F u[1600];
 F v=fx(s->v,rcw(s,l)); tr_send(t,y,7); y[7]=fsn(v,7); for(int j=0;j<7;j++)y[7]=fx(y[7],fsn(y[j],7-j)); F ga=tr_ch(t,3);
#ifndef HIDDEN
 memset(h,0,sizeof h); tr_send(t,h,127); tr_send(t,h+128,254); F x=F0; for(int j=7;j>=0;j--)x=fx(fm(x,ga),y[j]); h[127]=x; F z=tr_ch(t,9); if(small(z))return 0;
 v=heval(h,z); lagr(z,7,L); conj8(s->om,L,128,g); cjs(s,c); x=F1; for(int j=0;j<8;j++){g[j]=fm(fm(g[j],c[j]),x); x=fm(x,ga);}
 for(int i=0;i<NE;i++){tr_send(t,m,3); rho[i]=tr_ch(t,2); v=cub(v,m,rho[i]); x=s->r[i]; for(int j=0;j<8;j++){g[j]=fm(g[j],fx(fx(F1,x),rho[i])); x=fs(x);}}
 for(int i=0;i<6;i++){tr_send(t,m,3); rz[i]=tr_ch(t,2); v=cub(v,m,rz[i]); x=fsn(s->th,5-i); for(int j=0;j<8;j++){g[j]=fm(g[j],fx(F1,fm(rz[i],fx(F1,x)))); x=fs(x);}}
 tr_send(t,b,5*rows); F t64=fsn(s->th,6),a=F0; for(int i=0;i<5*rows;i++){int xx=i%5,yy=i/5; x=s->kap[3*yy+xx/2]; if(xx&1)x=fm(x,t64); F o=F0; for(int j=0;j<8;j++){o=fx(o,fm(g[j],x)); x=fs(x);} a=fx(a,fm(o,fx(b[i],fm(fx(F1,b[5*yy+(xx+1)%5]),b[5*yy+(xx+2)%5]))));}
 if(!fe(a,v))return 0; F al=tr_ch(t,5); x=F0; for(int i=5*rows-1;i>=0;i--)x=fx(fm(x,al),b[i]); LT(al,rz,rows,u);
 nextw(s,z,rho); if(!l){tr_send(t,s2,1600); return fe(fdot(u,s2,1600),x)&&!t->bad;}
 tr_send(t,h,127); tr_send(t,h+128,127); h[127]=x; F tn=tr_ch(t,8); if(small(tn))return 0; laur(s,u,h,tn); return !t->bad;}
#else
 memset(h,0,sizeof h); int id=hidH(t,h,381); F x=F0,cf=F1; for(int j=7;j>=0;j--)x=fx(fm(x,ga),y[j]); F z=tr_ch(t,9); if(small(z))return 0;
 v=fm(x,pendH(id,z)); lagr(z,7,L); conj8(s->om,L,128,g); cjs(s,c); x=F1; for(int j=0;j<8;j++){g[j]=fm(fm(g[j],c[j]),x); x=fm(x,ga);}
 for(int i=0;i<R0;i++){tr_send(t,m,3); rho[i]=tr_ch(t,2); v=cub(v,m,rho[i]); cf=fm(cf,rho[i]); x=s->r[i]; for(int j=0;j<8;j++){g[j]=fm(g[j],fx(fx(F1,x),rho[i])); x=fs(x);}}
 for(int r=R0;r<NE;r+=GS(r))grp(t,s,r,GS(r),h,cf,v,g,rho),cf=F1,v=F0;
 omega(s,g,u); x=v; if(END==2){flush(cf); if(!end_hid(t,0,u,&x))return 0;} else{if(!end_verify(t,u,&x,1,m))return 0; flush(fm(cf,m[0])); ob_close(m[1]);}
 nextw(s,z,rho); if(!l){memcpy(sb_U[1],u,25600); sb_v[1]=x; return !t->bad;}
 id=hidH(t,h,254); F tn=tr_ch(t,8); if(small(tn))return 0; laur(s,u,h,tn); terml(t,s,id,tn,x); return !t->bad;}
#endif
static void g8ifft(u8*a,int st,int base){for(int k=0;k<4;k++)for(int s=0;s<16;s+=2<<k){u8 t=W8[(base+s)>>k]; for(int i=s;i<s+(1<<k);i++){a[(i+(1<<k))*st]^=a[i*st]; a[i*st]^=GM[t][a[(i+(1<<k))*st]];}}}
// tables that evaluate a polynomial at z by reducing its 128 byte values to a 16-byte syndrome modulo the minimal polynomial of z
static void goppa(F z){F p[17],x=z; p[0]=F1; for(int i=0;i<16;i++){p[i+1]=p[i]; for(int k=i;k>0;k--)p[k]=fx(p[k-1],fm(p[k],x)); p[0]=fm(p[0],x); x=fsn(x,8);}
 u8 m[17],mv[128],c[8],q[256]; for(int i=0;i<17;i++){int f=0; while(!fe(IO[f],p[i]))f++; m[i]=f;} for(int d=0;d<128;d++){u8 a=0; for(int i=16;i>=0;i--)a=GM[a][W8[d]]^m[i]; mv[d]=a;}
 for(int h=0;h<64;h++){u8 a=GI[mv[2*h]],b=GI[mv[2*h+1]],t=W8[2*h]; for(int i=0;i<4;i++){c[i]=GM[rv[i]][a];c[4+i]=GM[rv[i]][b];} FM[2*h]=mat_cols(c); for(int i=0;i<4;i++){c[i]=GM[c[i]][t];c[4+i]=GM[c[4+i]][t^1];} FM[2*h+1]=mat_cols(c);}
 for(int d=0;d<16;d++)for(int y=0;y<16;y++)q[16*d+y]=GM[mv[d]^mv[16+y]][GI[W8[d]^W8[16+y]]]; for(int d=0;d<16;d++)g8ifft(q+16*d,1,16); for(int y=0;y<16;y++)g8ifft(q+y,16,0);
 F X[16],lam=sk(7,z),col[128],inv[128]; X[0]=lam; for(int k=0;k<4;k++){F s=sk(k,z); for(int i=0;i<(1<<k);i++)X[(1<<k)+i]=fm(X[i],s);}
 for(int j=0;j<16;j++){F a=F0; for(int l=0;l<16;l++){CT[j][l]=MM[q[16*j+l]]; a=fx(a,fm(IO[q[16*j+l]],X[l]));} Q[j]=a; for(int u=0;u<8;u++)col[8*j+u]=fm(a,IO[1<<u]);}
 lm_make(&Lq,col); if(!lm_inv(col,inv))STOP(); lm_make(&Lqi,inv);
 u8 o[16],n[16]; memcpy(o,inv,16); for(int l=0;l<16;l++){n[l]=0; for(int j=0;j<16;j++)n[l]^=GM[o[j]][q[16*j+l]];}
 for(int y=0;y<32;y++){u8 a[16]; memcpy(a,n,16); for(int k=3;k>=0;k--)for(int i=0;i<(1<<k);i++)a[i]^=GM[W8[y>>k]][a[i+(1<<k)]]; IY[y]=a[0];}
 F L[32]; lagr(z,5,L); F l2=fs(lam); for(int y=0;y<31;y++){F a=fm(l2,fx(L[y],L[31])); for(int u=0;u<8;u++)BW[8*y+u]=fm(a,IO[1<<u]);}} // deg<=30 => value at 31 = sum of the others
static void lsend(Tr*t,St*s,F*u,const F*S,F v,int lie){F h[256]; static F Sp[15][384]; for(int p=0;p<15;p++)memcpy(Sp[p]+128,S+64*(5*(p/3)+2*(p%3)),p%3==2?1024:2048);
 for(int d=-127;d<128;d++){F a=F0; for(int p=0;p<15;p++){int n=p%3==2?64:128,lo=d<0?(-d)&~3:0,hi=d>0?(n-d+3)&~3:n; if(hi>lo)a=fx(a,fdot(u+64*(5*(p/3)+2*(p%3))+lo,Sp[p]+128+d+lo,hi-lo));} h[127+d]=a;}
#ifndef HIDDEN
 if(lie)h[3]=fx(h[3],F1); h[127]=v; tr_send(t,h,127); tr_send(t,h+128,127); F tn=tr_ch(t,8); laur(s,u,h,tn);}
#else
 if(lie)h[3]=fx(h[3],F1); h[127]=v; int id=hidH(t,h,254); F tn=tr_ch(t,8); laur(s,u,h,tn); terml(t,s,id,tn,v);}
#endif
static void prove_layer(Tr*t,St*s,int l){int rows=(l==NR-1&&!FULL)?1:5,nt=CL_<<NH,sp=SP<NH?SP:NH,nh=nt>>sp; double t0=now(); V*B=BB; KW*kw=cx->kw; KT*kt=&cx->kt; if(l==FL-1)((u8*)B)[FO]^=FBIT;
 F col[256],inv[128],x=F1; for(int i=0;i<256;i++){col[i]=x;x=fm(x,s->th);} ev_make(Lev,col); if(!lm_inv(col,inv))STOP(); lm_make(&Lto,inv); kwmk(s,sp,kw,rows); TM(5)
 int np=parts(1<<sp,nh); memset(SUM,0,sizeof ACC<<sp);
 _Pragma("omp parallel for schedule(dynamic)") for(int j=0;j<np<<sp;j++){int a=j/np,c=j%np; memset(ACC,0,sizeof ACC); for(int e=c*nh/np;e<(c+1)*nh/np;e++){size_t ti=(size_t)a*nh+e; V*Bt=B+ti*1600; p1=rows==5?Bt+1600:Bt; p2=Bt; if(rows==1)p1=p2=ACC; TM(1) on_d(Bt,l<NR-1,RCV[24-NR+l],kw+5*e,ACC,rows); TM(4) for(int y=0;y<rows;y++)skip_row(Bt+5*y,kw+5*e+y,ACC);} TM(1) gather(SUM[a],256*6);}
 _Pragma("omp parallel for") for(int a=0;a<(1<<sp);a++)acc_red(SUM[a],256,Lev,MA[a]); TM(5)
 static F M[2048],bw[2048],u[1600],Bp[1600],Om[1600],S[1600]; static V MJ[2][512],OJ[2][512]; F ea[8],c[8],y[8],h[512],g[8],L[256],T[8][8],I[4][8],rho[24],rz[6],m[3],bas[8];
 eqt(s->r,sp,ea); for(int i=0;i<2048;i+=4){V q=vm(VL(MA[0]+i),_mm512_broadcast_i32x4(ea[0])); for(int a=1;a<(1<<sp);a++)q=vx(q,vm(VL(MA[a]+i),_mm512_broadcast_i32x4(ea[a]))); VS(M+i,q);}
 for(int i=0;i<8;i++)bas[i]=IO[1<<i]; cjs(s,c);
 for(int p=0;p<256;p++){conj8(M+8*p,bas,8,g); MJ[0][p]=VL(g); MJ[1][p]=VL(g+4);} for(int d=0;d<128;d++){x=s->om[d]; for(int j=0;j<8;j++){g[j]=x;x=fs(x);} OJ[0][d]=VL(g); OJ[1][d]=VL(g+4);}
 for(int q=0;q<2;q++){V a=_mm512_setzero_si512(); for(int d=0;d<128;d++)a=vx(a,vm(MJ[q][d],OJ[q][d])); VS(y+4*q,vm(a,VL(c+4*q)));}
 if(l==CH_L&&CH_S==1)y[2]=fx(y[2],F1); tr_send(t,y,7); F ga=tr_ch(t,3); x=F1; for(int j=0;j<8;j++){c[j]=fm(c[j],x);x=fm(x,ga);}
 F tv=F0; if(CH_S==7){y[7]=fsn(fx(s->v,rcw(s,l)),7); for(int j=0;j<7;j++)y[7]=fx(y[7],fsn(y[j],7-j)); for(int j=7;j>=0;j--)tv=fx(fm(tv,ga),y[j]);}
 for(int q=0;q<2;q++){memcpy(MJ[q]+256,MJ[q],64*256); ifft4(MJ[q]+256,8,0); fft4(MJ[q]+256,8,256); memcpy(OJ[q]+128,OJ[q],64*128); ifft4(OJ[q]+128,7,0); memcpy(OJ[q]+256,OJ[q]+128,64*128); memcpy(OJ[q]+384,OJ[q]+128,64*128); for(int k=1;k<4;k++)fft4(OJ[q]+128*k,7,128*k);}
 for(int p=0;p<512;p++)h[p]=vh(vx(vm(vm(MJ[0][p],OJ[0][p]),VL(c)),vm(vm(MJ[1][p],OJ[1][p]),VL(c+4)))); ifft(h,9,0);
#ifndef HIDDEN
 if(l==CH_L&&CH_S==2)h[200]=fx(h[200],F1); tr_send(t,h,127); tr_send(t,h+128,254); F z=tr_ch(t,9); if(CH_S==7){h[127]=tv; tv=heval(h,z);}
#else
 if(l==CH_L&&CH_S==2)h[200]=fx(h[200],F1); int id=hidH(t,h,381); F z=tr_ch(t,9); pendH(id,z); F cf=F1; if(CH_S==7){h[127]=tv; tv=heval(h,z);}
#endif
 lagr(z,7,L); conj8(s->om,L,128,g); for(int j=0;j<8;j++)g[j]=fm(g[j],c[j]); lagr(z,8,L); for(int p=0;p<256;p++){V q=_mm512_broadcast_i32x4(L[p]); VS(bw+8*p,vm(q,VL(bas))); VS(bw+8*p+4,vm(q,VL(bas+4)));}
 _Pragma("omp parallel for") for(int a=0;a<(1<<sp);a++)conj8(MA[a],bw,2048,T[a]); goppa(z); TM(6)
 for(int r=0;r<SK;r++){x=flat_round(t,s,r,sp,T,g,m); if(CH_S==7)tv=cub(tv,m,x);}
 if(NE==0)for(int i=0;i<25;i++)fold_p(kt,B+i,TBL+16*i,L0,ZR);
#ifndef HIDDEN
 for(int r=0;r<NE;r++){int half=r<NH?nt>>(r+1):1<<(NE-r-1); if(r==NH){_mm_sfence(); memmove(TBL+(400<<LCP_),TBL+400*CL_,25600*CL_); memset(TBL+400*CL_,0,25600*((1<<LCP_)-CL_)); memset(TBL+400*((1<<LCP_)+CL_),0,25600*((1<<LCP_)-CL_));} int ns=r<sp?1<<(sp-r-1):1,per=half/ns; F T0[8],T1[8],TI[8],rc[8]; if(r>=sp)kwmk(s,r+1,kw,rows);
#else
 for(int r=0;r<R0;r++){int half=r<NH?nt>>(r+1):1<<(NE-r-1); if(r==NH){_mm_sfence(); memmove(TBL+(400<<LCP_),TBL+400*CL_,25600*CL_); memset(TBL+400*CL_,0,25600*((1<<LCP_)-CL_)); memset(TBL+400*((1<<LCP_)+CL_),0,25600*((1<<LCP_)-CL_));} int ns=r<sp?1<<(sp-r-1):1,per=half/ns; F T0[8],T1[8],TI[8],rc[8]; if(r>=sp)kwmk(s,r+1,kw,rows);
#endif
  np=parts(ns,per); for(int a=0;a<ns;a++)memset(SUM[a],0,64*6*64);
  _Pragma("omp parallel for schedule(dynamic) if(half>1)") for(int j=0;j<ns*np;j++){int a=j/np,c=j%np; memset(ACC,0,64*6*64); for(int e=c*per/np;e<(c+1)*per/np;e++){size_t e0=(size_t)a*per+e,e1=e0+half; V*a0=TBL+e0*400,*a1=TBL+e1*400;
    if(r==0){V*B0=B+e0*1600,*B1=B+e1*1600; p1=B0+1600;p2=B1+1600;
     for(int y=0;y<5;y++){for(int x=0;x<5;x++){int i=5*y+x; fold_s(kt,B0+i,y<rows?0:a0+16*i,L0+16*x,ZR); fold_s(kt,B1+i,y<rows?0:a1+16*i,L1+16*x,L0+16*x);}
      if(y<rows){inf1(kt,L1,kw+5*e+y,ACC,a0+80*y,a1+80*y); if(r>=sp)zero_row(kt,L0,kw+5*e+y,ACC+192);} else for(int i=0;i<30;i++){PF4(p1)PF4(p2)}}}
    else for(int y=0;y<5;y++){for(int i=5*y;i<5*y+5;i++){rho_lane(kt,a0+16*i,a0+16*i+(size_t)half*800,ZR); rho_lane(kt,a1+16*i,a1+16*i+(size_t)half*800,a0+16*i);}
     if(y<rows){inf2(kt,a1+80*y,kw+5*e+y,ACC,a0+400+80*y,a1+400+80*y); if(r>=sp)zero_row(kt,a0+80*y,kw+5*e+y,ACC+192);}}}
   gather(SUM[a],64*6);}
  TM(r?3:2) for(int a=0;a<ns;a++){acc_red(SUM[a],31,Lev,M); conj8(M,BW,248,I[a]); if(r>=sp){acc_red(SUM[a]+192,31,Lev,M); conj8(M,BW,248,T0);}} TM(7)
  x=s->r[r]; for(int j=0;j<8;j++){rc[j]=x;x=fs(x);}
  if(r<sp){eqt(s->r+r+1,sp-r-1,ea); for(int j=0;j<8;j++){T0[j]=T1[j]=TI[j]=F0; for(int a=0;a<ns;a++){T0[j]=fx(T0[j],fm(ea[a],T[a][j])); T1[j]=fx(T1[j],fm(ea[a],T[a+ns][j])); TI[j]=fx(TI[j],fm(ea[a],I[a][j])); ea[a]=fs(ea[a]);}}}
  else{x=finv(s->r[r]); for(int j=0;j<8;j++){TI[j]=I[0][j]; T1[j]=fm(x,fx(T[0][j],fm(fx(F1,rc[j]),T0[j]))); x=fs(x); T[0][j]=T0[j]; T[1][j]=T1[j];}}
  m[0]=m[1]=m[2]=F0; for(int j=0;j<8;j++){F q=fm(g[j],fx(F1,rc[j])); m[0]=fx(m[0],fm(q,T0[j])); m[2]=fx(m[2],fm(g[j],TI[j])); m[1]=fx(m[1],fx(fm(q,TI[j]),fm(g[j],fx(fx(T0[j],T1[j]),TI[j]))));}
#ifndef HIDDEN
  if(l==CH_L&&CH_S==3&&r==NE-1)m[1]=fx(m[1],F1); tr_send(t,m,3); F p=rho[r]=tr_ch(t,2),p2=fx(p,fs(p)); if(CH_S==7)tv=cub(tv,m,p);
#else
  if(l==CH_L&&CH_S==3&&r==NE-1)m[1]=fx(m[1],F1); tr_send(t,m,3); F p=rho[r]=tr_ch(t,2),p2=fx(p,fs(p)); if(CH_S==7)tv=cub(tv,m,p); cf=fm(cf,p);
#endif
  for(int j=0;j<8;j++){g[j]=fm(g[j],fx(fx(F1,rc[j]),p)); for(int a=0;a<ns;a++)T[a][j]=fx(fx(T[a][j],fm(p,fx(T[a][j],T[a+ns][j]))),fm(p2,I[a][j]));}
  for(int j=0;j<16;j++){u8 b[16]; F q=lm_ap(&Lqi,fm(p,Q[j])); memcpy(b,&q,16); for(int k=0;k<16;k++)RM[k][j]=MM[b[k]];} TM(7)}
#ifndef HIDDEN
 _mm_sfence(); if(NE)for(int i=0;i<25;i++)rho_lane(kt,TBL+16*i,TBL+400+16*i,ZR);
#else
 _mm_sfence(); int n=TRI?CL_<<(NH-R0):1; for(int i=0;i<25*n;i++)rho_lane(kt,TBL+16*i,TBL+400*n+16*i,ZR);
 for(int r=R0;r<NE;r+=GS(r)){static V GR[27][80],GC[27][192]; F Tj[27][8]; int k=GS(r),np=k==3?27:9; if(r<=NH&&r+k>NH){n=1<<(NH-r); for(int h=n-1;h>=0;h--)memmove(TBL+(400*h<<LCP_),TBL+400*h*CL_,25600*CL_),memset(TBL+(400*h<<LCP_)+400*CL_,0,25600*((1<<LCP_)-CL_)); n<<=LCP_;} int per=n>>k; kwmk(s,r+k,kw,5); memset(GC,0,sizeof GC);
  for(int e=0;e<per;e++)for(int y=0;y<5;y++)for(int q=0;q<np;q++){int a=0,d=0; for(int i=0,w=1;i<k;i++,w*=3){int c=q/w%3; if(c==2)d=w; a|=c<<i;} if(d){for(int i=0;i<80;i++)GR[q][i]=vx(GR[q-d][i],GR[q-2*d][i]); inf2(kt,GR[q],kw+5*e+y,GC[q],GR[0],GR[0]);} else{memcpy(GR[q],TBL+400*(a*per+e)+80*y,5120); zero_row(kt,GR[q],kw+5*e+y,GC[q]);}}
  TM(3) for(int q=0;q<np;q++){acc_red(GC[q],31,Lev,M); conj8(M,BW,248,Tj[q]);} memset(h,0,1024);
  for(int j=0;j<8;j++){F P[64]; for(int q=0;q<np;q++)P[q%3+q/3%3*4+q/9*16]=fm(g[j],Tj[q][j]); for(int i=0;i<k;i++){int w=1<<2*i; F c=fx(F1,fsn(s->r[r+k-1-i],j)); for(int a=0;a<1<<2*k;a++)if(!(a>>2*i&3)){F t0=P[a],t2=P[a+2*w],t1=fx(fx(t0,t2),P[a+w]); P[a]=fm(c,t0); P[a+w]=fx(fm(c,t1),t0); P[a+2*w]=fx(fm(c,t2),t1); P[a+3*w]=t2;}} for(int a=0;a<1<<2*k;a++)h[a]=fx(h[a],P[a]);}
  if(l==CH_L&&CH_S==3)h[r+7]=fx(h[r+7],F1); if(CH_S==7&&l>CH_L){x=tv; for(int a=0;a<1<<2*k;a++)if((a&3)&&(a&12)&&(k<3||a&48))x=fx(x,h[a]); h[(1<<2*k)-1]=fx(h[(1<<2*k)-1],x);}
  grp(t,s,r,k,h,cf,F0,g,rho); cf=F1; if(CH_S==7)tv=fdot(h,pw,1<<2*k);
  for(int i=0;i<k;i++){n/=2; for(int j=0;j<16;j++){u8 b[16]; F q=lm_ap(&Lqi,fm(rho[r+i],Q[j])); memcpy(b,&q,16); for(int k=0;k<16;k++)RM[k][j]=MM[b[k]];} for(int j=0;j<400*n;j++)TBL[400*n+j]=vx(TBL[400*n+j],TBL[j]); for(int j=0;j<25*n;j++)rho_lane(kt,TBL+16*j,TBL+400*n+16*j,ZR);} TM(7)}
#endif
 for(int i=0;i<25;i++)for(int zz=0;zz<64;zz++){u8 b[16]; for(int j=0;j<16;j++)b[j]=((u8*)(TBL+16*i+j))[zz^7]; F q; memcpy(&q,b,16); Bp[64*i+zz]=lm_ap(&Lq,q);}
#ifndef HIDDEN
 Linv(Bp,S); gatew(s,u); for(int i=0;i<320*rows;i+=4){V w=VL(u+i),o=vm(w,_mm512_broadcast_i32x4(g[0])); for(int j=1;j<8;j++){w=vs(w); o=vx(o,vm(w,_mm512_broadcast_i32x4(g[j])));} VS(Om+i,o);}
 for(int r=0;r<6;r++){int hf=32>>r; m[0]=m[1]=m[2]=F0; for(int i=0;i<5*rows;i++){F*a=Bp+64*i,*b=Bp+64*(i/5*5+(i+1)%5),*d=Bp+64*(i/5*5+(i+2)%5),*o=Om+64*i;
   for(int k=0;k<hf;k++){F p0=fx(a[k],fm(fx(F1,b[k]),d[k])),p1=fx(a[k+hf],fm(fx(F1,b[k+hf]),d[k+hf])),p2=fm(fx(b[k],b[k+hf]),fx(d[k],d[k+hf])),od=fx(o[k],o[k+hf]); m[0]=fx(m[0],fm(o[k],p0)); m[2]=fx(m[2],fm(od,p2)); m[1]=fx(m[1],fx(fm(o[k+hf],p2),fm(od,fx(p0,p1))));}}
  tr_send(t,m,3); F p=rz[r]=tr_ch(t,2); if(CH_S==7)tv=cub(tv,m,p); for(int i=0;i<5*rows;i++)for(int k=0;k<hf;k++){F*a=Bp+64*i+k,*o=Om+64*i+k; *a=fx(*a,fm(p,fx(*a,a[hf]))); *o=fx(*o,fm(p,fx(*o,o[hf])));}}
 F b[25]; for(int i=0;i<5*rows;i++)b[i]=Bp[64*i];
 if(CH_S==7&&l>CH_L){F a=tv; for(int i=0;i<25;i++)a=fx(a,fm(Om[64*i],fx(b[i],fm(fx(F1,b[i/5*5+(i+1)%5]),b[i/5*5+(i+2)%5])))); b[0]=fx(b[0],fm(a,finv(fx(fx(Om[0],fm(Om[192],fx(F1,b[4]))),fm(Om[256],b[1])))));}
 tr_send(t,b,5*rows); F al=tr_ch(t,5); LT(al,rz,rows,u);
 x=F0; for(int i=24;i>=0;i--)x=fx(fm(x,al),b[i]); nextw(s,z,rho);
 if(!l){if(CH_S==7&&CH_L<-1)S[0]=fx(S[0],fm(fx(x,fdot(u,S,1600)),finv(u[0]))); LAST(t,u,S);} else lsend(t,s,u,S,x,l==CH_L&&CH_S==4); TM(8)}
#else
 Linv(Bp,S); omega(s,g,u); pl_dl=x=tv; pl_cm=CH_S==7&&l>CH_L; if(END==2){flush(cf); end_hid(t,Bp,u,&x);} else{end_prove(t,Bp,u,&x,1); flush(fm(cf,end_c)); ob_close(F0);} pl_cm=0; nextw(s,z,rho);
 if(!l){if(CH_S==7&&CH_L<-1)S[0]=fx(S[0],fm(fx(x,fdot(u,S,1600)),finv(u[0]))); memcpy(sb_U[1],u,25600); memcpy(sb_S[1],S,25600);} else lsend(t,s,u,S,x,l==CH_L&&CH_S==4); TM(8)}
#endif

void(*sb_hook)(V*); int sb_why; void(*sb_ufold)(const F*e,F*uin,F*uout); // optional: V's own evaluation of sum_c e[c] U(c,.), no dense tables
#define BC(x) _mm512_broadcast_i32x4(x)
#define VZ _mm512_setzero_si512()
#ifndef HIDDEN
void sb_init(int LN){f_init();k_init(); LN_=LN; NH=LN-3; NE=NH+LCP_; if(NH<1)abort(); size_t nt=(size_t)CH_<<NH,nv=2<<LCP_; cx=big(sizeof(Cx)); cx->bb=big(nt*102400+409600); cx->tbl=big((nt>nv?nt:nv)*25600+65536); cx->kw=big(sizeof(KW)*5*(nt+64));}
#else
void sb_init(int LN){f_init();k_init(); LN_=LN; NH=LN-3; NE=NH+LCP_; if(NH<1||R0<1)abort(); end_hide=ob_hide;end_term=ob_term;end_close=ob_close; size_t nt=(size_t)CH_<<NH,nv=4<<LCP_; cx=big(sizeof(Cx)); cx->bb=big(nt*102400+409600); cx->tbl=big((nt>nv?nt:nv)*25600+65536); cx->kw=big(sizeof(KW)*5*(nt+64));}
#endif
// after sb_init(LN): only the first 2^(LN-skip) instances are given, and the others repeat them
void sb_repeat(int LN,int skip){SK=skip; LN_=LN-skip; NH=LN_-3; NE=NH+LCP_;}
#ifndef IBK
#define IBK 25
#endif
// w: also write the last round's B = chi^-1(Out+RC) (the layers' trace is run backwards from it)
AI void fold1(const V*X,const u64*M,F*S,const int w){const size_t st=CH_*1600; int nh=1<<NH,G=nh<8?nh:8; u8 ib[64]; for(int o=0;o<16;o++)for(int e=0;e<4;e++)ib[16*(3-e)+o]=4*o+e; V IB_=VL(ib); OWN V ac[IBK*16],tb[IBK*8];
 _Pragma("omp parallel"){_Pragma("omp for") for(size_t i0=0;i0<(w?CL_*1600:st);i0+=IBK)for(int h0=0;h0<nh;h0+=G){const V*pn=h0+G<nh?X+(h0+G)*st+i0:X+i0+IBK; const u64*m=M+16*h0;
  if(w)for(int h=0;h<G;h++)for(int i=0;i<IBK;i+=5){const V*p=X+(h0+h)*st+i0+i; V c[5],o[5],*B=BB+(size_t)(h0+h)*CL_*1600+i0+i; U() for(int x=0;x<5;x++)tb[8*(i+x)+h]=c[x]=GT(PB(PERMI,p[x]),SELR); if(i%25==0)c[0]=vx(c[0],RCV[23]);
    V t=CI(c[0],c[1],c[2]); o[3]=CI(c[3],c[4],t); o[1]=CI(c[1],c[2],o[3]); o[4]=CI(c[4],c[0],o[1]); o[2]=CI(c[2],c[3],o[4]); o[0]=CI(c[0],c[1],o[2]); U() for(int x=0;x<5;x++)_mm512_stream_si512(B+x,o[x]);}
  for(int i=0;i<IBK;i++){V a[16]; const V*p=X+h0*st+i0+i; if(h0){U() for(int o=0;o<16;o++)a[o]=ac[16*i+o];} else {U() for(int o=0;o<16;o++)a[o]=VZ;}
   for(int h=0;h<G;h+=2){V x=w?tb[8*i+h]:GT(PB(PERMI,p[h*st]),SELR),y=w?tb[8*i+h+1]:GT(PB(PERMI,p[h*st+st]),SELR); PF1(pn+h*st+i);PF1(pn+h*st+st+i); const u64*q=m+16*h; U() for(int o=0;o<16;o++)a[o]=vx3(a[o],gab(x,q+o),gab(y,q+16+o));}
   if(h0+G<nh){U() for(int o=0;o<16;o++)ac[16*i+o]=a[o];} else {t16(a); F*o=S+64*(i0+i); U() for(int j=0;j<16;j++)_mm512_stream_si512((V*)(o+4*(j^1)),PB(IB_,a[j]));}}} _mm_sfence();}}
void sb_fold(const V*IN,const V*OUT,const F*rcl,F*Sin,F*Sout){double t0=now(); F*e=malloc(16<<LN_); u64*M=malloc(128<<NH); eqt(rcl+SK,LN_,e);
 for(int h=0;h<1<<NH;h++)for(int o=0;o<16;o++){u64 m=0; for(int k=0;k<8;k++)m|=(u64)((u8*)(e+8*h+k))[o]<<(8*(7-k)); M[16*h+o]=_mm_cvtsi128_si64(_mm_gf2p8affine_epi64_epi8(_mm_set1_epi64x(0x0102040810204080ULL),_mm_set1_epi64x(m),0));}
 fold1(IN,M,Sin,0); fold1(OUT,M,Sout,1); free(e);free(M); TM(9)}
#define MAC(c,x,y) {c[0]=vx(c[0],CL(x,y,0)); c[1]=vx(c[1],CL(x,y,0x11)); c[2]=vx3(c[2],CL(x,y,1),CL(x,y,0x10));}
AI V red3(V*c){return vred(vx(c[0],_mm512_bslli_epi128(c[2],8)),vx(c[1],_mm512_bsrli_epi128(c[2],8)));}
// a + r*d with r0=r, r1=r*X^64
AI V fma_(V a,V d,V r0,V r1){V l=vx3(a,CL(d,r0,0),CL(d,r1,1)),h=vx(CL(d,r0,0x10),CL(d,r1,0x11)); return vx3(l,_mm512_bslli_epi128(h,8),CL(h,_mm512_set1_epi64(0x87),1));}
// first two rounds from one pass: c[3k] = sum S(a,b)U(a,b) for the k-th pair (a,b) in the order 00,01,0i,10,1i,i0,i1,ii, a,b in {0,1,inf}, a = low bit; (1,1) follows from v
static void grid0(const F*S,const F*W,int n,V*o){V c[24]; U() for(int k=0;k<24;k++)c[k]=o[k];
 for(int i=0;i<n;i+=4){const F*s=S+1600*i,*u=W+1600*i; for(int j=0;j<1600;j+=4){V a0=VL(s+j),a1=VL(s+1600+j),a2=VL(s+3200+j),a3=VL(s+4800+j),b0=VL(u+j),b1=VL(u+1600+j),b2=VL(u+3200+j),b3=VL(u+4800+j); U() for(int k=0;k<4;k++){PF1(s+6400+4*j+4*k);PF1(u+6400+4*j+4*k);}
  MAC(c,a0,b0) MAC((c+3),a2,b2) MAC((c+9),a1,b1) BAR; a3=vx(a3,a1);b3=vx(b3,b1); MAC((c+12),a3,b3) a1=vx(a1,a0);b1=vx(b1,b0); MAC((c+15),a1,b1) BAR; a0=vx(a0,a2);b0=vx(b0,b2); MAC((c+6),a0,b0) a3=vx(a3,a0);b3=vx(b3,b0); MAC((c+21),a3,b3) BAR; a3=vx(a3,a1);b3=vx(b3,b1); MAC((c+18),a3,b3)}} U() for(int k=0;k<24;k++)o[k]=c[k];}
AI V f4(const F*p,const V*e){V a=VL(p),b=vx(a,VL(p+1600)),c=vx(a,VL(p+3200)),d=vx(a,VL(p+4800)); V l=vx3(vx3(a,CL(b,e[0],0),CL(b,e[1],1)),vx3(CL(c,e[2],0),CL(c,e[3],1),CL(d,e[4],0)),CL(d,e[5],1)),h=vx(vx3(CL(b,e[0],0x10),CL(b,e[1],0x11),CL(c,e[2],0x10)),vx3(CL(c,e[3],0x11),CL(d,e[4],0x10),CL(d,e[5],0x11))); return vx3(l,_mm512_bslli_epi128(h,8),CL(h,_mm512_set1_epi64(0x87),1));}
static void fold4(F*S,F*W,int n,F x,F y,V*c){F q=fm(x,y),w[3]={fx(x,q),fx(y,q),q}; V e[6]; for(int k=0;k<3;k++)e[2*k]=BC(w[k]),e[2*k+1]=BC(fm(w[k],_mm_set_epi64x(1,0)));
 for(int i=0;i<n;i+=8){const F*s=S+1600*i,*u=W+1600*i; F*so=S+400*i,*uo=W+400*i; for(int j=0;j<1600;j+=4){U() for(int k=0;k<8;k++){PF1(s+12800+8*j+4*k);PF1(u+12800+8*j+4*k);} V a=f4(s+j,e),b=f4(u+j,e),d=f4(s+6400+j,e),f=f4(u+6400+j,e); VS(so+j,a);VS(uo+j,b);VS(so+1600+j,d);VS(uo+1600+j,f); MAC(c,a,b) d=vx(d,a);f=vx(f,b); MAC((c+3),d,f)}}}
// fold n rows (zero padded) by r and accumulate the next message
static void foldm(F*S,F*W,int n,F r,V*c){V r0=BC(r),r1=BC(fm(r,_mm_set_epi64x(1,0))); static F z[1600];
 for(int i=0;i<n;i+=4){const F*s[4],*u[4]; for(int k=0;k<4;k++)s[k]=i+k<n?S+1600*(i+k):z,u[k]=i+k<n?W+1600*(i+k):z; F*so=S+800*i,*uo=W+800*i; int two=i+2<n;
  for(int j=0;j<1600;j+=4){V a=VL(s[0]+j),b=VL(u[0]+j),d=VL(s[2]+j),e=VL(u[2]+j); a=fma_(a,vx(a,VL(s[1]+j)),r0,r1); b=fma_(b,vx(b,VL(u[1]+j)),r0,r1); d=fma_(d,vx(d,VL(s[3]+j)),r0,r1); e=fma_(e,vx(e,VL(u[3]+j)),r0,r1);
   VS(so+j,a);VS(uo+j,b); if(two){VS(so+1600+j,d);VS(uo+1600+j,e);} MAC(c,a,b) d=vx(d,a);e=vx(e,b); MAC((c+3),d,e)}}}
#define NB (LCP_+6)
static void setw(const St*s,Wt*w){memset(w->r,0,sizeof w->r); memcpy(w->r,s->top,16*SK); memcpy(w->r+SK,s->r,16*NE); for(int n=0;n<512;n++)w->in[n]=fm(s->tau[n&3],s->om[n>>2]);}
static void topw(St*s,const F*rcl,const F*rc){F q[7]; memcpy(s->top,rcl,16*SK); rcl+=SK; memcpy(s->r,rcl,16*NH); memcpy(s->r+NH,rc,16*LCP_); memcpy(q,rc+LCP_,96); q[6]=rcl[NH]; eqt(q,7,s->om); eqt(rcl+NH+1,2,s->tau);}
// rounds bind the low bit of c first; message (g0,g2), g1=v+g2
void sb_prove(Tr*t,const V*IN,const F*rcl,F*Sin,F*Sout,F*Uin,F*Uout,F v,Wt*w1,Wt*w2){double t0=now(); F rc[NB],m[2]; V c[6]={VZ,VZ,VZ,VZ,VZ,VZ}; int n=64*CH_,no=64*CL_; St s; CLAIM(t,v);
 {V g[24]; F G[8]; memset(g,0,sizeof g); grid0(Sin,Uin,n,g); grid0(Sout,Uout,no,g); for(int k=0;k<8;k++)G[k]=vh(red3(g+3*k)); // G: 00,01,0i,10,1i,i0,i1,ii
  m[0]=fx(G[0],G[1]); m[1]=fx(G[5],G[6]); tr_send(t,m,2); F x=rc[NB-1]=tr_ch(t,1),x2=fx(x,fs(x)); v=fx(m[0],fm(x,fx(fx(v,m[1]),fm(x,m[1]))));
  m[0]=fx(fx(G[0],fm(x,fx(G[0],G[3]))),fm(x2,G[5])); m[1]=fx(fx(G[2],fm(x,fx(G[2],G[4]))),fm(x2,G[7])); tr_send(t,m,2); F y=rc[NB-2]=tr_ch(t,1); v=fx(m[0],fm(y,fx(fx(v,m[1]),fm(y,m[1])))); fold4(Sin,Uin,n,x,y,c); fold4(Sout,Uout,no,x,y,c); n/=4; no/=4;}
 for(int i=NB-3;i>=0;i--){m[0]=vh(red3(c)); m[1]=vh(red3(c+3)); if(CH_S==5&&i==CH_L%NB)m[0]=fx(m[0],F1); tr_send(t,m,2); F r=rc[i]=tr_ch(t,1); v=fx(m[0],fm(r,fx(fx(v,m[1]),fm(r,m[1])))); for(int k=0;k<6;k++)c[k]=VZ; foldm(Sin,Uin,n,r,c); foldm(Sout,Uout,no,r,c); n=(n+1)/2; no=(no+1)/2;}
#ifdef NODE
 memcpy(kb_u[0],Uin,25600); memcpy(kb_s[0],Sin,25600); m[0]=fdot(Uin,Sin,1600); if(kb_ch==1)m[0]=fx(v,fdot(Uout,Sout,1600)); tr_send(t,m,1); v=fx(v,m[0]); topw(&s,rcl,rc); setw(&s,w1); lsend(t,&s,Uout,Sout,v,CH_S==6); TM(10)
#elif !defined HIDDEN
 if(sb_s1){F e=fx(v,fx(fdot(Uin,Sin,1600),fdot(Uout,Sout,1600))); Sin[7]=fx(Sin[7],fm(e,finv(Uin[7])));} // test: move the error into s1
 tr_send(t,Sin,1600); v=fx(v,fdot(Uin,Sin,1600)); topw(&s,rcl,rc); setw(&s,w1); lsend(t,&s,Uout,Sout,v,CH_S==6); TM(10)
#else
 m[0]=sb_s1?fx(v,fdot(Uout,Sout,1600)):fdot(Uin,Sin,1600); tr_send(t,m,1); v=fx(v,m[0]); memcpy(sb_U[0],Uin,25600); memcpy(sb_S[0],Sin,25600); topw(&s,rcl,rc); setw(&s,w1); lsend(t,&s,Uout,Sout,v,CH_S==6); TM(10)
#endif
 for(int l=NR-1;l>=0;l--)prove_layer(t,&s,l); setw(&s,w2);}
#ifndef NODE
static void vfold(const F*W,const F*e,F*o,int n){static V ac[1200]; memset(ac,0,sizeof ac); for(int i=0;i<n;i+=8){V x[8]; U() for(int k=0;k<8;k++)x[k]=BC(e[i+k]); const F*p=W+1600*i;
  for(int j=0;j<400;j++){V c[3]={ac[3*j],ac[3*j+1],ac[3*j+2]}; U() for(int k=0;k<8;k++){V y=VL(p+1600*k+4*j); PF1(p+12800+32*j+4*k); MAC(c,x[k],y)} ac[3*j]=c[0];ac[3*j+1]=c[1];ac[3*j+2]=c[2];}} for(int j=0;j<400;j++)VS(o+4*j,red3(ac+3*j));}
int sb_verify(Tr*t,const F*rcl,F*Uin,F*Uout,F v,Wt*w1,F*s1,Wt*w2,F*s2){F rc[NB],m[2],h[256]; static F e[1<<NB],u[1600],ui[1600]; St s; tr_pub(t,&v,16);
 for(int i=NB-1;i>=0;i--){tr_send(t,m,2); F r=rc[i]=tr_ch(t,1); v=fx(m[0],fm(r,fx(fx(v,m[1]),fm(r,m[1]))));}
#ifndef HIDDEN
 eqt(rc,NB,e); tr_send(t,s1,1600); if(sb_ufold)sb_ufold(e,ui,u); else vfold(Uin,e,ui,64*CH_),vfold(Uout,e,u,64*CL_); v=fx(v,fdot(ui,s1,1600)); topw(&s,rcl,rc); setw(&s,w1);
 tr_send(t,h,127); tr_send(t,h+128,127); h[127]=v; F tn=tr_ch(t,8); if(small(tn))return 0; laur(&s,u,h,tn);
#else
 eqt(rc,NB,e); tr_send(t,sb_v,1); if(sb_ufold)sb_ufold(e,ui,u); else vfold(Uin,e,ui,64*CH_),vfold(Uout,e,u,64*CL_); v=fx(v,sb_v[0]); memcpy(sb_U[0],ui,25600); topw(&s,rcl,rc); setw(&s,w1);
 memset(h,0,sizeof h); int id=hidH(t,h,254); F tn=tr_ch(t,8); if(small(tn))return 0; laur(&s,u,h,tn); terml(t,&s,id,tn,v);
#endif
 for(int l=NR-1;l>=0;l--)if(!verify_layer(t,&s,l,s2)){sb_why=l;return 0;} setw(&s,w2); return !t->bad;}
#endif
