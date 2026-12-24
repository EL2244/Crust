// gcc -O3 -march=native -DW=16 keyswitch.c   (W = 4, 8 or 16 lanes)
// RNS kernels on 30-bit primes: transforms, multiply-accumulate and key switching with special primes, each checked for correctness.
#include "../../shared/simd-ntt/ntt.h"
u32 pr[64];
// out = sum_i in[i]*c[i]*2^-32 mod q, in [0,4q); na<=8
static void bconv(u32*out,u32**in,u32*c,int na,P*p){int nv=p->n/W;V q=bc(p->q),qn=bc(-p->qinv);
 for(int j=0;j<nv;j++){V64 e={0},o={0};for(int i=0;i<na;i++){V x=((V*)in[i])[j],w=bc(c[i]);e+=MUL(x,w);o+=MUL((V64)x>>32,w);}((V*)out)[j]=mred(e,o,q,qn);}}
static void mac(u32*out,u32**a,u32**b,int na,P*p){int nv=p->n/W;V q=bc(p->q),qn=bc(-p->qinv),q2=q+q;
 for(int j=0;j<nv;j++){V64 e={0},o={0};for(int i=0;i<na;i++){V x=((V*)a[i])[j],w=((V*)b[i])[j];e+=MUL(x,w);o+=MUL((V64)x>>32,(V64)w>>32);}V u=mred(e,o,q,qn);((V*)out)[j]=MIN(u,u-q2);}}
static u32 prodx(int lo,int hi,int ex,u32 q){u64 r=1;for(int i=lo;i<hi;i++)if(i!=ex)r=r*(pr[i]%q)%q;return r;}
static u32 mont(u32 x,u32 q){return ((u64)x<<32)%q;}
P ps[64];u32 *in[64],*co[64],*ex[3],*key[2][3][64],*acc[2][64],*tmp;u32 cu[64][64],ci[64],pi_[64];
int n,L,A,D;
static void ks(){int T=L+A;
 for(int i=0;i<L;i++){memcpy(co[i],in[i],4*n);intt(ps+i,co[i],ci[i]);}
 for(int t=0;t<T;t++){u32*x[3];for(int d=0;d<D;d++){int lo=d*A,hi=lo+A>L?L:lo+A;
   if(t>=lo&&t<hi)x[d]=in[t];else{bconv(ex[d],co+lo,cu[t]+lo,hi-lo,ps+t);ntt(ps+t,ex[d]);x[d]=ex[d];}}
  for(int c=0;c<2;c++){u32*k[3]={key[c][0][t],key[c][1][t],key[c][2][t]};mac(acc[c][t],x,k,D,ps+t);}}
 for(int c=0;c<2;c++){for(int t=L;t<T;t++)intt(ps+t,acc[c][t],ci[t]);
  for(int t=0;t<L;t++){bconv(tmp,acc[c]+L,cu[t]+L,A,ps+t);ntt(ps+t,tmp);V q=bc(pr[t]),w=bc(pi_[t]),ws=bc(sh(pi_[t],pr[t]));
   for(int j=0;j<n/W;j++){V u=shoup(((V*)acc[c][t])[j]-((V*)tmp)[j]+q,w,ws,q);((V*)acc[c][t])[j]=MIN(u,u-q);}}}}
static void small(int*s,int t,u32*o){for(int j=0;j<n;j++)o[j]=s[j]<0?pr[t]+s[j]:s[j];ntt(ps+t,o);}
static void run(int n_,int L_){n=n_;L=L_;A=(L+2)/3;D=(L+A-1)/A;int T=L+A;
 int*s=al(4*n),*s2=al(4*n),*e[3];for(int j=0;j<n;j++){s[j]=(int)(rn()%3)-1;s2[j]=(int)(rn()%3)-1;}
 for(int d=0;d<3;d++){ex[d]=al(4*n);e[d]=al(4*n);for(int j=0;j<n;j++)e[d][j]=__builtin_popcountll(rn()&0xfffff)-__builtin_popcountll(rn()&0xfffff);}
 tmp=al(4*n);u32*S[64],*S2[64];
 for(int t=0;t<T;t++){mk(ps+t,n,pr[t]);u32 q=pr[t];in[t]=al(4*n);co[t]=al(4*n);acc[0][t]=al(4*n);acc[1][t]=al(4*n);S[t]=al(4*n);S2[t]=al(4*n);
  small(s,t,S[t]);small(s2,t,S2[t]);for(int j=0;j<n;j++)in[t][j]=rn()%q;
  u32 Pm=prodx(L,T,-1,q);if(t<L)pi_[t]=pw(Pm,q-2,q);
  for(int i=0;i<T;i++){int lo=i>=L?L:i/A*A,hi=i>=L?T:(lo+A>L?L:lo+A);u32 h=prodx(lo,hi,i,q);cu[t][i]=mont(h,q);if(i==t)ci[t]=(u64)pw(h,q-2,q)*ps[t].ni%q;}
  for(int d=0;d<3;d++){key[0][d][t]=al(4*n);key[1][d][t]=al(4*n);small(e[d],t,tmp);
   for(int j=0;j<n;j++){u64 a=rn()%q,b=(tmp[j]+(q-a)*S[t][j]+((t<L&&t/A==d)?(u64)Pm*S2[t][j]:0))%q;key[0][d][t][j]=mont(b,q);key[1][d][t][j]=mont(a,q);}}}
 u64 c=BEST(12,ks());int mx=0;
 for(int t=0;t<L;t++){u32 q=pr[t];for(int j=0;j<n;j++)tmp[j]=(acc[0][t][j]+(u64)acc[1][t][j]*S[t][j]+(u64)(q-in[t][j])*S2[t][j])%q;
  intt(ps+t,tmp,ps[t].ni);for(int j=0;j<n;j++){int v=tmp[j]>q/2?q-tmp[j]:tmp[j];if(v>mx)mx=v;}}
 printf("W%d keyswitch n=%d L=%d special=%d dnum=%d logQP=%d: %.2fM cycles, max noise %d %s\n",W,n,L,A,D,30*T,c/1e6,mx,mx<(1<<20)?"OK":"BAD");}
int main(){int k=0;for(u32 q=(1u<<30)-65535;k<40;q-=65536)if(isp(q))pr[k++]=q;
 for(int m=256;m<=2048;m*=2){P p;mk(&p,m,pr[0]);u32 q=pr[0],*a=al(4*m),*b=al(4*m),*c=al(4*m),*o=al(4*m);
  for(int i=0;i<m;i++){a[i]=rn()%q;b[i]=rn()%q;}
  for(int i=0;i<m;i++)for(int j=0;j<m;j++){u32 v=(u64)a[i]*b[j]%q;int x=(i+j)%m;c[x]=((u64)c[x]+(i+j>=m?q-v:v))%q;}
  ntt(&p,a);ntt(&p,b);mac(o,&a,&b,1,&p);intt(&p,o,mont(p.ni,q));printf("W%d check n=%d %s\n",W,m,memcmp(o,c,4*m)?"BAD":"OK");}
 int ns[]={1024,2048,4096,16384,32768};
 for(int z=0;z<5;z++){int m=ns[z];P p;mk(&p,m,pr[0]);u32*a=al(4*m*48),*o=al(4*m);for(int i=0;i<48*m;i++)a[i]=rn()%pr[0];
  u64 f=BEST(300,ntt(&p,a)),g=BEST(300,intt(&p,a,p.ni));u64 h=BEST(50,for(int i=0;i<48;i++)ntt(&p,a+i*m));
  u32*x[8],*y[8];for(int i=0;i<8;i++){x[i]=a+i*m;y[i]=a+(8+i)*m;}
  u64 m1=BEST(100,mac(o,x,y,1,&p)),m8=BEST(100,mac(o,x,y,8,&p));
  printf("W%d n=%d ntt %lu intt %lu 48xntt %lu mul+red %.3f c/coef mac8 %.3f c/coef-term\n",W,m,f,g,h,(double)m1/m,(double)m8/m/8);}
 {int m=32768,R=512;P p;mk(&p,m,pr[0]);u32*a=al((size_t)4*m*R*4),*o=al(4*m);for(size_t i=0;i<(size_t)m*R*4;i++)a[i]=i&0xfffffff;
  u64 t=BEST(3,for(int r=0;r<R*4;r+=16){u32*x[8];u32*y[8];for(int i=0;i<8;i++){x[i]=a+(size_t)(r+i)*m;y[i]=a+(size_t)(r+8+i)*m;}mac(o,x,y,8,&p);});
  printf("W%d mac8 streaming over 256 MB %.3f c/coef-term\n",W,(double)t/m/(R*2));free(a);}
 if(W>4){run(4096,2);run(8192,4);run(16384,4);run(16384,8);run(16384,12);run(32768,4);run(32768,8);run(32768,16);run(32768,24);}
}
