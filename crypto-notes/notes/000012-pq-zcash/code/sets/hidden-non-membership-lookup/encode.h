// The wallet's message for the row z, the tag and the root's digits h0.
#include "ring.h"
static Set*s;static u64*M,*col,*x,*sn,*o,*psi,*cn,*c,*K,*Dv,phi[2][300],tag[U],bq;static i64*se,*f;static u32*h0;static int z[2];static uint8_t*msg;
static u128 bitbuf;static int nb;static uint8_t*wp;
IN void put(u64 y,int n){bitbuf|=(u128)y<<nb;nb+=n;if(nb>=64){memcpy(wp,&bitbuf,8);wp+=8;bitbuf>>=64;nb-=64;}}
static double drop(u64*y,int n,int l){i64 e=0;for(int i=0;i<n;i++){i64 t=(y[i]&((1ULL<<l)-1))-(1ULL<<(l-1));e+=t*t;put(y[i]>>l,51-l);}return sqrt(e);}
#define UP(a) (((a)+127)/128*128)
static long enc(u64 id,int expand){int n=s->n,L=s->L,k=s->k,kw=s->kw,per=d/kw,ext=2*d;i64*e=(i64*)x;
 gauss(x,UP((1+L)*NU+s->nk),id);unif(cn,UP(3*kw),id+1,0);
 for(int i=0;i<k;i++)f[i]=llround(s->sf*sqrt(-2*log((cn[2*i]+.5)/Q))*cos(2*M_PI*cn[2*i+1]/Q));u64*kap=cn+2*kw;
 V w=B(ni),ws=B(sh(ni)),w2=B(2*QC),s2=B(sh(2*QC));
 for(int i=0;i<n;i++){for(int j=0;j<d;j+=8)*(V*)(sn+i*d+j)=mul(*(V*)(x+i*d+j)+B(Q),w,ws);ntt(sn+i*d);for(int j=0;j<d;j++){se[i*ext+d-1-j]=e[i*d+j];se[i*ext+2*d-1-j]=-e[i*d+j];}}
 for(int a=0;a<L*n+s->np;a++){u64*m=M+(size_t)a*NU,*y=a<L*n?c+a*d:psi+(a-L*n)*d;if(expand)unif(m=col,NU,1,(size_t)a*NU);
  for(int j=0;j<d;j+=8){V lo=Z,hi=Z;for(int i=0;i<n;i++){V p=*(V*)(sn+i*d+j),r=*(V*)(m+i*d+j);lo=LO(lo,p,r);hi=HI(hi,p,r);}*(V*)(y+j)=rq(mul(fold(hi),w2,s2)+rq(fold(lo)));}
  intt(y);if(a<L*n){int t=z[a/n]%d;i64 g=z[a/n]<d?bq:-bq,*p=e+a%n*d,*r=e+NU+a*d;for(int j=0;j<d;j++){i64 u=y[j]+r[j]-(j>=t?g*p[j-t]:-g*p[j-t+d]);u+=u>>63&Q;y[j]=u>=Q?u-Q:u;}}}
 for(int u=0;u<k;u+=4){V a[4]={Z,Z,Z,Z};for(int i=0;i<n;i++)for(int j=0;j<d;j+=8){V h=_mm512_cvtepu32_epi64(_mm256_load_si256((void*)(h0+i*d+j)));
   for(int r=0;r<4;r++)a[r]+=_mm512_mul_epi32(h,_mm512_loadu_si512(se+i*ext+d-1-u-r+j));}
  for(int r=0;r<4&&u+r<k;r++)Dv[u+r]=red(((u128)(_mm512_reduce_add_epi64(a[r])+Q)<<s->l0)+Q+f[u+r]);}
 wp=msg;bitbuf=nb=0;int bad=drop(c,L*NU,s->lc)>s->rdc;i64*ek=e+(1+L)*NU;
 {u64 g=ceil(sqrt(Q)),p=1;for(int i=0;i<s->nw/2;i++){phi[0][i]=i<s->C?p:tag[i-s->C+1];phi[1][i]=mm(g,phi[0][i]);p=mm(p,tag[0]);}
  V k0[2],k1[2];for(int t=0;t<16;t++){k0[t/8][t%8]=kap[t];k1[t/8][t%8]=sh(kap[t]);}
  for(int p=0;p<s->nw;p++)for(int t=0;t<2;t++){V y=rq(mul(B(phi[p&1][p/2]),k0[t],k1[t])+_mm512_loadu_si512(psi+p/per*d+p%per*kw+8*t))+_mm512_loadu_si512(ek+p*kw+8*t);_mm512_storeu_si512(K+p*kw+8*t,rq(MIN(y,y+B(Q))));}
  bad|=drop(K,s->nk,s->lk)>s->rdk;for(int t=0;t<k;t++)put(Dv[t],51);}
 long bits=(wp-msg)*8+nb;memcpy(wp,&bitbuf,8);return bad?-1:(bits+7)/8;}
static u64 get(long at,int n){u128 y;memcpy(&y,msg+at/8,16);return y>>at%8&((1ULL<<n)-1);}
// Buffers, and the public matrices of parameter set y in transform form: the columns of B_1,...,B_L, then the mask columns.
static void setup(int y){if(!M){for(int i=0;i<15;i++)key[i]=_mm_set_epi64x(rn(),rn());M=al(40*NU*8);col=al(NU*8);x=al(1<<19);sn=al(NU*8);o=al(NU*8);psi=al(1<<20);cn=al(1<<17);c=al(2*NU*8);K=al(1<<19);Dv=al(1<<15);se=al(2*NU*8);f=al(1<<15);h0=al(NU*4);msg=al(1<<16);}
 s=sets+y;derive(s);d=s->d;mk();table(s->sx);bq=s->b;unif(M,(size_t)(s->L*s->n+s->np)*NU,1,0);}
