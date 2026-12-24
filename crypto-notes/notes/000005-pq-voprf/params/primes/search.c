/* search.c -- first-hit test of the PRF prime over an ordered candidate list (from family.c).  Rule: README.md.
   usage: search LIST lam b0 PMAX SMALL workers start step   stage1 stage2 ...   (stage = curves:B1:B2:minbits)
   Stops once every index below the first hit is decided (STOP=0 in the environment: runs the whole list). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <complex.h>
#include <gmp.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/wait.h>
typedef uint64_t u64; typedef mp_limb_t L;
/* ---- Montgomery arithmetic mod odd n ---- */
#define MX 16
extern L __gmpn_redc_1(L*,L*,const L*,mp_size_t,L);
static int nl; static L N[MX],ninv; static mpz_t Nz;
static void setmod(const mpz_t n){mpz_set(Nz,n);nl=mpz_size(n);memset(N,0,sizeof N);for(int i=0;i<nl;i++)N[i]=mpz_getlimbn(n,i);L x=1;for(int i=0;i<6;i++)x*=2-N[0]*x;ninv=-x;}
static inline void red(L*r,L*t){L c=__gmpn_redc_1(r,t,N,nl,ninv);if(c||mpn_cmp(r,N,nl)>=0)mpn_sub_n(r,r,N,nl);}
static inline void mul(L*r,const L*a,const L*b){L t[2*MX];mpn_mul_n(t,a,b,nl);red(r,t);}
static inline void sqr(L*r,const L*a){L t[2*MX];mpn_sqr(t,a,nl);red(r,t);}
static inline void add(L*r,const L*a,const L*b){L c=mpn_add_n(r,a,b,nl);if(c||mpn_cmp(r,N,nl)>=0)mpn_sub_n(r,r,N,nl);}
static inline void sub(L*r,const L*a,const L*b){if(mpn_sub_n(r,a,b,nl))mpn_add_n(r,r,N,nl);}
static void tom(L*r,const mpz_t a){mpz_t t;mpz_init(t);mpz_mul_2exp(t,a,64*nl);mpz_mod(t,t,Nz);memset(r,0,MX*8);for(size_t i=0;i<mpz_size(t);i++)r[i]=mpz_getlimbn(t,i);mpz_clear(t);}
static void toz(mpz_t z,const L*a){mpz_import(z,nl,-1,8,0,0,a);}
typedef struct{L x[MX],z[MX];}pt; static L a24[MX];
static inline void dbl(pt*r,const pt*p){L a[MX],b[MX],c[MX];add(a,p->x,p->z);sub(b,p->x,p->z);sqr(a,a);sqr(b,b);mul(r->x,a,b);sub(c,a,b);mul(a,c,a24);add(a,a,b);mul(r->z,a,c);}
static inline void dadd(pt*r,const pt*p,const pt*q,const pt*d,int aff){L a[MX],b[MX],c[MX],e[MX];sub(a,p->x,p->z);add(b,q->x,q->z);mul(a,a,b);add(c,p->x,p->z);sub(e,q->x,q->z);mul(c,c,e);add(b,a,c);sub(e,a,c);sqr(b,b);sqr(e,e);
 if(aff){mul(r->z,e,d->x);memcpy(r->x,b,nl*8);}else{mul(a,b,d->z);mul(r->z,e,d->x);memcpy(r->x,a,nl*8);}}
static void ladder(pt*r,const pt*p,const mpz_t k,int aff){pt a=*p,b,d=*p;dbl(&b,p);for(long i=(long)mpz_sizeinbase(k,2)-2;i>=0;i--){if(mpz_tstbit(k,i)){dadd(&a,&a,&b,&d,aff);dbl(&b,&b);}else{dadd(&b,&a,&b,&d,aff);dbl(&a,&a);}}*r=a;}
static void ladder_ui(pt*r,const pt*p,u64 k){mpz_t z;mpz_init_set_ui(z,k);ladder(r,p,z,0);mpz_clear(z);}
#define PM 20000000
static unsigned char*cmp_; /* composite flags */
typedef struct{int nc;u64 B1,B2;double minb;mpz_t k;int D,nb,*bi;u64 j0,j1;unsigned char*use;}stage;
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static void mkstage(stage*s){mpz_init_set_ui(s->k,1);for(u64 p=2;p<=s->B1;p++)if(!cmp_[p]){u64 q=p;while(q*p<=s->B1)q*=p;mpz_mul_ui(s->k,s->k,q);}
 s->D=s->B1<2310?210:2310;s->bi=malloc(sizeof(int)*s->D);s->nb=0;for(int i=1;i<s->D/2;i+=2)if(gcdu(i,s->D)==1)s->bi[s->nb++]=i;
 s->j0=(s->B1+s->D/2)/s->D;if(s->j0<1)s->j0=1;s->j1=(s->B2+s->D/2)/s->D;s->use=calloc((s->j1-s->j0+1)*s->nb,1);
 for(u64 j=s->j0;j<=s->j1;j++)for(int b=0;b<s->nb;b++){u64 u=j*s->D+s->bi[b],v=j*s->D-s->bi[b];
  s->use[(j-s->j0)*s->nb+b]=(u>s->B1&&u<=s->B2&&!cmp_[u])||(v>s->B1&&v<=s->B2&&!cmp_[v]);}}
static pt bab[1200]; static L bx[300][MX],bz[300][MX],bxz[300][MX];
/* one Suyama curve on n (odd); g = gcd(n, Z([k]P) * prod over used (j,i) of (X_jD Z_i - X_i Z_jD)) */
static void curve(mpz_t g,const mpz_t n,u64 sigma,stage*s,int st2){setmod(n);mpz_t u,v,x,z,a,t;mpz_inits(u,v,x,z,a,t,NULL);
 mpz_set_ui(u,sigma);mpz_mul(u,u,u);mpz_sub_ui(u,u,5);mpz_set_ui(v,4*sigma);mpz_pow_ui(x,u,3);mpz_pow_ui(z,v,3);
 mpz_sub(a,v,u);mpz_pow_ui(a,a,3);mpz_mul_ui(t,u,3);mpz_add(t,t,v);mpz_mul(a,a,t); /* a24=(v-u)^3(3u+v)/(16u^3 v) */
 mpz_mul(t,x,v);mpz_mul_ui(t,t,16);mpz_mul(u,t,z);
 if(!mpz_invert(v,u,n)){mpz_gcd(g,u,n);goto out;}
 mpz_mul(a,a,v);mpz_mul(a,a,z);mpz_mod(a,a,n);mpz_mul(x,x,v);mpz_mul(x,x,t);mpz_mod(x,x,n);
 tom(a24,a);pt P,Q;tom(P.x,x);mpz_set_ui(t,1);tom(P.z,t);ladder(&Q,&P,s->k,1);
 L acc[MX];memcpy(acc,Q.z,MX*8);
 if(st2){pt Q2,A,B,C,DQ;dbl(&Q2,&Q);bab[0]=Q;dadd(&bab[1],&Q2,&Q,&Q,0);int D=s->D;
  for(int i=2;2*i+1<D/2;i++)dadd(&bab[i],&bab[i-1],&Q2,&bab[i-2],0);
  for(int b=0;b<s->nb;b++){pt*q=&bab[s->bi[b]/2];memcpy(bx[b],q->x,nl*8);memcpy(bz[b],q->z,nl*8);mul(bxz[b],q->x,q->z);}
  ladder_ui(&DQ,&Q,D);ladder_ui(&A,&Q,s->j0*D);ladder_ui(&B,&Q,(s->j0+1)*D);
  for(u64 j=s->j0;j<=s->j1;j++){L xz[MX],e[MX],f[MX];mul(xz,A.x,A.z);unsigned char*us=s->use+(j-s->j0)*s->nb;
   for(int b=0;b<s->nb;b++)if(us[b]){sub(e,A.x,bx[b]);add(f,A.z,bz[b]);mul(e,e,f);sub(e,e,xz);add(e,e,bxz[b]);mul(acc,acc,e);}
   dadd(&C,&B,&DQ,&A,0);A=B;B=C;}}
 toz(t,acc);mpz_gcd(g,t,n);
out:mpz_clears(u,v,x,z,a,t,NULL);}
static mpz_t fac[64];static int nf;static stage sp[3];
static void split(const mpz_t g){if(mpz_cmp_ui(g,1)==0)return;if(mpz_probab_prime_p(g,25)){for(int i=0;i<nf;i++)if(!mpz_cmp(fac[i],g))return;mpz_set(fac[nf++],g);return;}
 mpz_t h,r;mpz_inits(h,r,NULL);if(mpz_perfect_square_p(g)){mpz_sqrt(h,g);split(h);}
 else for(u64 s=1000003,c=0;;s++,c++){curve(h,g,s,&sp[c<200?0:c<1000?1:2],c>=100&&(c&1));if(mpz_cmp_ui(h,1)&&mpz_cmp(h,g)){mpz_divexact(r,g,h);split(h);split(r);break;}}
 mpz_clears(h,r,NULL);}
static double lg(const mpz_t a){long e;double m=mpz_get_d_2exp(&e,a);return e+log2(m);}
int main(int argc,char**argv){int lam=atoi(argv[2]),b0=atoi(argv[3]),PMX=atoi(argv[4]),SM=atoi(argv[5]),NW=atoi(argv[6]);
 u64 start=strtoull(argv[7],0,10),step=strtoull(argv[8],0,10);int ns=argc-9;stage st[8];int stop=!getenv("STOP")||atoi(getenv("STOP"));
 FILE*fp=fopen(argv[1],"r");u64 nc=0,cap=1<<23;short(*T)[10]=malloc(cap*20);long*K=malloc(cap*8);char ln[256];
 while(nc<cap&&fgets(ln,256,fp)){char*q=ln;K[nc]=strtol(q,&q,10);int m=0;for(;;){char*r;long v=strtol(q,&r,10);if(r==q)break;q=r;T[nc][++m]=v;}T[nc++][0]=m;}
 volatile u64*sh=mmap(0,64,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0);sh[0]=start;sh[1]=~0ULL;
 cmp_=calloc(PM+1,1);cmp_[0]=cmp_[1]=1;for(u64 i=2;i*i<=PM;i++)if(!cmp_[i])for(u64 j=i*i;j<=PM;j+=i)cmp_[j]=1;
 mpz_init(Nz);for(int i=0;i<64;i++)mpz_init(fac[i]);
 for(int i=0;i<ns;i++){sscanf(argv[9+i],"%d:%lu:%lu:%lf",&st[i].nc,&st[i].B1,&st[i].B2,&st[i].minb);mkstage(&st[i]);}
 u64 sb[3]={120,1000,11000};for(int i=0;i<3;i++){sp[i].B1=sb[i];sp[i].B2=50*sb[i];mkstage(&sp[i]);}
 mpz_t prim,p,n,g,sm,M,c[64],e[64],lo,gg,t;mpz_inits(prim,p,n,g,sm,M,lo,gg,t,NULL);mpz_primorial_ui(prim,1<<20);for(int i=0;i<64;i++){mpz_init(c[i]);mpz_init(e[i]);}
 long b4=(long)b0*b0*b0*b0;int w;for(w=0;w<NW;w++)if(!fork())break;
 if(w==NW){while(wait(0)>0);printf("END list %lu next %lu firsthit %ld\n",nc,sh[0],(long)sh[1]);return 0;}
 for(;;){u64 i=__sync_fetch_and_add(&sh[0],step);if(i>=nc||(stop&&i>sh[1]))break;int k=T[i][0],pos[16],sg[16];
  for(int a=0;a<k;a++){int v=T[i][a+1];sg[a]=v<0?-1:1;pos[a]=(abs(v)-1)/4;}
  long f[64]={0},f2[64]={0},f4[64]={0};for(int a=0;a<k;a++)f[pos[a]]=sg[a];
  for(int a=0;a<64;a++)if(f[a])for(int b=0;b<64;b++){if(a+b<64)f2[a+b]+=f[a]*f[b];else f2[a+b-64]-=f[a]*f[b];}
  for(int a=0;a<64;a++)if(f2[a])for(int b=0;b<64;b++){if(a+b<64)f4[a+b]+=f2[a]*f2[b];else f4[a+b-64]-=f2[a]*f2[b];}
  for(int a=0;a<64;a++)mpz_set_si(c[a],a?-f4[a-1]:b4+f4[63]);   /* t64 = b0^4 - W f(W)^4 */
  for(int d=64;d>1;d/=2){int h=d/2;for(int a=0;a<h;a++)mpz_set_ui(e[a],0);
   for(int a=0;a<h;a++)for(int b=0;b<h;b++){if(a+b<h)mpz_addmul(e[a+b],c[2*a],c[2*b]);else mpz_submul(e[a+b-h],c[2*a],c[2*b]);
     if(a+b+1<h)mpz_submul(e[a+b+1],c[2*a+1],c[2*b+1]);else mpz_addmul(e[a+b+1-h],c[2*a+1],c[2*b+1]);}
   for(int a=0;a<h;a++)mpz_swap(c[a],e[a]);}
  mpz_abs(p,c[0]);size_t pb=mpz_sizeinbase(p,2);if(pb<=(size_t)3*lam||pb>(size_t)PMX||!mpz_probab_prime_p(p,1))continue;
  mpz_sub_ui(n,p,1);mpz_set_ui(sm,1);mpz_mod(g,prim,n);mpz_gcd(g,g,n);while(mpz_cmp_ui(g,1)){mpz_divexact(n,n,g);mpz_mul(sm,sm,g);mpz_gcd(g,g,n);}
  if(mpz_sizeinbase(sm,2)>(size_t)SM){printf("s %lu small %.1f\n",i,lg(sm));fflush(stdout);continue;}
  nf=0;mpz_set_ui(M,1);int reach=0,pr=mpz_probab_prime_p(n,1),over=0;u64 sigma=6;double room=lg(p)-2*lam;
  for(int a=0;a<ns&&!pr&&!over;a++){reach=a+1;for(int b=0;b<st[a].nc&&!pr&&!over;b++){curve(g,n,sigma+b,&st[a],1);
     if(mpz_cmp_ui(g,1)){int o=nf;split(g);for(int q=o;q<nf;q++)while(mpz_divisible_p(n,fac[q])){mpz_divexact(n,n,fac[q]);mpz_mul(M,M,fac[q]);}
       pr=mpz_cmp_ui(n,1)==0||mpz_probab_prime_p(n,1);if(lg(M)>room+1)over=1;}}
    sigma+=st[a].nc;if(!pr&&lg(M)<st[a].minb)break;}
  int hit=0;if(pr&&mpz_cmp_ui(n,1)>0&&mpz_sizeinbase(M,2)>(size_t)lam){mpz_mul(gg,sm,n);mpz_mul(t,sm,M);mpz_pow_ui(t,t,3);hit=mpz_sizeinbase(gg,2)>(size_t)2*lam&&mpz_cmp(t,p)>0;}
  if(hit){u64 o;while((o=sh[1])>i&&!__sync_bool_compare_and_swap(&sh[1],o,i));}
  char ob[4096];int o=sprintf(ob,"%s %lu A %ld p %.2f small %.1f stage %d M %.1f prime %d over %d f",hit?"HIT":"c",i,K[i],lg(p),lg(sm),reach,lg(M),pr,over);
  for(int a=0;a<k;a++)o+=sprintf(ob+o," %d",T[i][a+1]);o+=sprintf(ob+o," ;");for(int a=0;a<nf;a++)o+=gmp_sprintf(ob+o," %Zd",fac[a]);ob[o++]='\n';if(write(1,ob,o)<0)return 1;}
 return 0;}
