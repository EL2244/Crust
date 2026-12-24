// Moulin attempts in the clear, with no code of the implementations.
// Use: cc -O3 -DROW=1 -o attempt _statistics-attempt.c -lm && ./attempt T KEYS BLOCKS SEED [PLANT]
// T parties add noise and round. Each line sums one key. The challenge is drawn at random in place of a hash.
// PLANT 1: two attempts of a block share the digit 2^40 of E. PLANT 2: one entry in 1,024 gets a large outlier.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef int64_t i64; typedef uint64_t u64;
#define Q 8380417
// ROW 0: the lopsided key. ROW 1, 2: a key of FIPS 204's distribution, rows small and large.
#ifndef ROW
#define ROW 0
#endif
static const i64 P = 240LL*Q*8192+1, LO=ROW==0?1101273326709LL:ROW==1?1341888974713LL:1608560234020LL, HI=ROW==0?11154463868027LL:ROW==1?10705314658420LL:10207528307714LL;
static const i64 CAP0=ROW?181888:205062, CAP1=ROW?3184000000LL:2441406250LL, WEIGHT=ROW?16:25; static const double ALPHA=472433829120.0;
static u64 st[4]; static inline u64 rotl(u64 x,int k){return x<<k|x>>(64-k);}
static inline u64 rnd(void){u64 r=rotl(st[0]+st[3],23)+st[0],t=st[1]<<17;st[2]^=st[0];st[3]^=st[1];st[1]^=st[2];st[0]^=st[3];st[2]^=t;st[3]=rotl(st[3],45);return r;}
static inline double uni(void){return (rnd()>>11)*0x1p-53;}
static double gau(void){static int h;static double s;if(h){h=0;return s;}double a,b,r;do{a=2*uni()-1;b=2*uni()-1;r=a*a+b*b;}while(r>=1||r==0);r=sqrt(-2*log(r)/r);s=b*r;h=1;return a*r;}
static inline uint32_t unq(void){uint32_t x;do x=rnd()>>41;while(x>=Q);return x;}
static i64 pw(i64 a,i64 e){i64 r=1;for(;e;e>>=1,a=a*a%Q)if(e&1)r=r*a%Q;return r;}
static i64 ze[256];
static void ntt(i64*a){int k=0;for(int l=128;l;l>>=1)for(int s=0;s<256;s+=2*l){i64 z=ze[++k];for(int j=s;j<s+l;j++){i64 t=z*a[j+l]%Q;a[j+l]=(a[j]-t+Q)%Q;a[j]=(a[j]+t)%Q;}}}
static void intt(i64*a){int k=256;for(int l=1;l<256;l<<=1)for(int s=0;s<256;s+=2*l){i64 z=Q-ze[--k];for(int j=s;j<s+l;j++){i64 t=a[j];a[j]=(t+a[j+l])%Q;a[j+l]=(t-a[j+l]+Q)*z%Q;}}for(int j=0;j<256;j++)a[j]=a[j]*8347681%Q;}
static int H44[44][44]; static int32_t ta[16384],tb[16384]; static i64 th[13];
static const int wt[14]={3619,-315,3996,-16632,12137,-2316,-488,2319,-309,406,-1354,-8323,-446,-3430},wt2[14]={102,745,99,3126,-2489,877,569,242,746,718,851,1997,727,1440};
static inline int rd(i64 w){return (int)(((w<<15)+Q)/(2*Q))&16383;}
static void sparse(const int*pos,const int*sg,const int32_t*s,int32_t*o){memset(o,0,1024);for(int k=0;k<49;k++){int p=pos[k],g=sg[k];for(int j=0;j<256-p;j++)o[j+p]+=g*s[j];for(int j=256-p;j<256;j++)o[j+p-256]-=g*s[j];}}
static void autoc(const int32_t*a,i64*o,i64 f){for(int j=0;j<128;j++){i64 t=0;for(int i=0;i<256;i++)t+=i+j<256?(i64)a[i+j]*a[i]:-(i64)a[i+j-256]*a[i];o[j]+=f*t;}}
static int hb(i64 r,i64*r0){i64 g=2*((Q-1)/32),x=r%g;if(x>g/2)x-=g;if(r-x==Q-1){*r0=x-1;return 0;}*r0=x;return (r-x)/g;}
int main(int c_,char**v_){if(c_<5){fputs("usage: attempt T KEYS BLOCKS SEED [PLANT]\n",stderr);return 2;}int T=atoi(v_[1]),keys=atoi(v_[2]),blocks=atoi(v_[3]),plant=c_>5?atoi(v_[5]):0;u64 z0=strtoull(v_[4],0,10);if(T<0||T>100000){fputs("T out of range\n",stderr);return 2;}
 for(int i=0;i<4;i++){z0+=0x9e3779b97f4a7c15ULL;u64 z=z0;z=(z^z>>30)*0xbf58476d1ce4e5b9ULL;z=(z^z>>27)*0x94d049bb133111ebULL;st[i]=z^z>>31;}
 for(int k=0;k<256;k++){int b=0;for(int i=0;i<8;i++)b|=(k>>i&1)<<(7-i);ze[k]=pw(1753,b);}
 {int chi[43]={0};for(int i=1;i<43;i++)chi[i]=-1;for(int i=1;i<43;i++)chi[i*i%43]=1;for(int i=0;i<44;i++)for(int j=0;j<44;j++)H44[i][j]=i==j?1:!i?1:!j?-1:chi[(j-i+43)%43];
  for(int i=0;i<44;i++)for(int j=0;j<44;j++){int t=0;for(int k=0;k<44;k++)t+=H44[i][k]*H44[j][k];if(t!=(i==j?44:0)){puts("not Hadamard");return 1;}}}
 for(int m=0;m<16384;m++){int a=0,b=0;for(int i=0;i<14;i++){int s=m>>i&1?1:-1;a+=s*wt[i];b+=s*wt2[i];}ta[m]=a/2;tb[m]=b/2;}
 long double nat=6*(long double)ALPHA;for(int i=0;i<11;i++)th[i]=llroundl(0x1p46L/(1+expl(ldexpl(1,31+i)/nat)));{long double w=expl(-0x1p42L/nat);th[11]=llroundl(0x1p46L*(w+w*w)/(1+w+w*w));th[12]=llroundl(0x1p46L*w*w/(1+w+w*w));}
 static i64 A[6][5][256],Ah[6][5][256],t[6][256],tmp[5][256],w[6][256];static int32_t s[11][256],t0[6][256],x[11264],e[11264],cs[11][256],ct0[6][256],y[11][256];
 static int16_t R[2][6][1024],wt_[6][256],u[1536];const double sx[2]={ROW<2?11432.1:10730.7,ROW<2?1810.0:1544.3},lam[2]={4+ROW,ROW<2?20:24};long tried=0;
 for(int key=0;key<keys;key++){
  for(;;){tried++;i64 G[128]={0};for(int i=0;i<11;i++){for(int j=0;j<256;j++){u64 r=rnd();
#define S(k) ((r>>k&1)?1:-1)
     s[i][j]=ROW?(int)((r>>11)%9)-4:i<5?(S(0)+2*S(1)+4*S(2)+8*S(3)+15*S(4))/2:(S(0)+S(1)+2*S(2)+2*S(3))/2;}autoc(s[i],G,i<5?1:WEIGHT);}
   i64 g=0;for(int j=1;j<128;j++)g+=G[j]*G[j];if(G[0]<=CAP0&&g<=CAP1)break;}
  for(int i=0;i<6;i++)for(int j=0;j<5;j++){for(int k=0;k<256;k++)A[i][j][k]=Ah[i][j][k]=unq();intt(A[i][j]);}
  for(int j=0;j<5;j++){for(int k=0;k<256;k++)tmp[j][k]=(s[j][k]+Q)%Q;ntt(tmp[j]);}
  double n0=0;for(int i=0;i<6;i++){for(int k=0;k<256;k++){i64 a=0;for(int j=0;j<5;j++)a+=Ah[i][j][k]*tmp[j][k]%Q;t[i][k]=a%Q;}intt(t[i]);for(int k=0;k<256;k++){t[i][k]=(t[i][k]+s[5+i][k]+Q)%Q;int r=t[i][k]&8191;if(r>4096)r-=8192;t0[i][k]=r;n0+=(double)(r-s[5+i][k])*(r-s[5+i][k]);}}
  // R[col][row][512+k-a] = rd of coefficient k of A[row][col] X^a: a table over the 512 signed rotations, doubled
  for(int c=0;c<2;c++)for(int i=0;i<6;i++)for(int m=0;m<1024;m++){int k=m&511;i64 a=A[i][c][k&255];R[c][i][m]=rd(k<256?a:(Q-a)%Q);}
  long n=0,vo=0,np=0,ac=0,sg=0,nf=0,uf=0,whole=0,miss4=0,idx[3]={0},b0=0,b1=0;double hs=0,hq=0,pa[6]={0},ps[6]={0},ph[6]={0},pe[6]={0},sa=0,ss=0,sh=0,se=0,shq=0,seq=0,th2=0;long hn=0;
  for(int b=0;b<blocks;b++){
   for(int j=0;j<11264;j++){u64 r=rnd();int m=r&16383;e[j]=ta[m]+tb[m]*__builtin_popcountll(r>>14&127);if(plant==2)e[j]+=(r>>40&1023)?0:((r>>50&1)?400000:-400000);}
   for(int r=0;r<44;r++){int32_t*p=e+256*r;for(int l=1;l<256;l<<=1)for(int i=0;i<256;i+=2*l)for(int j=i;j<i+l;j++){int32_t a=p[j],c=p[j+l];p[j]=a+c;p[j+l]=a-c;}}
   memset(x,0,sizeof x);for(int r=0;r<44;r++)for(int k=0;k<44;k++){int h=H44[r][k];for(int j=0;j<256;j++)x[256*r+j]+=h*e[256*k+j];}
   for(int j=0;j<11264;j+=64){u64 r=rnd();for(int k=0;k<64;k++)if(r>>k&1)x[j+k]=-x[j+k];}
   int oa[4],os[4],live=0;double oh[4],oe[4];u64 share=rnd()>>18;
   for(int a=0;a<4;a++){int32_t*X=x+2816*a;
    i64 r1=rnd()>>20,r2=rnd()>>20,r=r1<P?r1:r2;b0+=r1>=P;b1+=r2>=P;if(r>=P){vo++;continue;}
    i64 eps=0;for(int i=0;i<11;i++){u64 q=(plant==1&&i==9&&a<2)?share:rnd()>>18;eps+=(i64)((i64)q<th[i])<<(31+i);}{i64 q=rnd()>>18;eps+=(i64)((q<th[11])+(q<th[12]))<<42;}for(int i=0;i<4;i++)eps+=rnd()>>33;
    for(int i=0;i<11;i++){int p=i>=5;double sd=sqrt(T*sx[p]*sx[p]+T/12.0);for(int k=0;k<256;k++)y[i][k]=(int32_t)llround(X[256*i+k]/(2*lam[p])+sd*gau());}
    for(int j=0;j<5;j++){for(int k=0;k<256;k++)tmp[j][k]=(y[j][k]%Q+Q)%Q;ntt(tmp[j]);}
    for(int i=0;i<6;i++){for(int k=0;k<256;k++){i64 q=0;for(int j=0;j<5;j++)q+=Ah[i][j][k]*tmp[j][k]%Q;w[i][k]=q%Q;}intt(w[i]);
     for(int k=0;k<256;k++){i64 rest=(w[i][k]+y[5+i][k]+Q)%Q;int acc=0;for(int m=0;m<T;m++){i64 p=unq();acc+=rd(p);rest=(rest-p+Q)%Q;}wt_[i][k]=(acc+rd(rest))&16383;}}
    int64_t best[16];int bj[16];for(int i=0;i<16;i++)best[i]=INT64_MAX,bj[i]=-1;
    for(int hi=0;hi<16;hi++){for(int i=0;i<6;i++)for(int k=0;k<256;k++)u[256*i+k]=wt_[i][k]+R[1][i][512+k-hi]+512;
     for(int lo=0;lo<512;lo++){int32_t sc=0;for(int i=0;i<6&&sc<best[15];i++){const int16_t*p=&R[0][i][512-lo],*q=u+256*i;int32_t z=0;for(int k=0;k<256;k++){int16_t d=((int16_t)(q[k]+p[k])&1023)-512;d=d<0?-d:d;d-=390;d=d<0?0:d;z+=(int32_t)d*d;}sc+=z;}
      if(sc<best[15]){int i=15;for(;i&&best[i-1]>sc;i--)best[i]=best[i-1],bj[i]=bj[i-1];best[i]=sc;bj[i]=512*hi+lo;}}}
    int pos[49],sgn[49],pick=-1;for(int i=0;i<16&&pick<0;i++){int32_t c[256]={0};for(int k=207;k<256;k++){int j;do j=rnd()>>56;while(j>k);c[k]=c[j];c[j]=rnd()>>63?1:-1;}
      int m=0;for(int k=0;k<256;k++)if(c[k])pos[m]=k,sgn[m++]=c[k];int cc[256]={0};for(int p=0;p<49;p++)for(int q=0;q<p;q++){int d=pos[p]-pos[q],g=sgn[p]*sgn[q];if(d<128)cc[d]+=g;else if(d>128)cc[256-d]-=g;}
      int f=0;for(int k=1;k<128;k++)f+=cc[k]*cc[k];if(f<=1250)pick=i;}
    n++;if(pick<0){np++;oa[live]=os[live]=0;oh[live]=43;oe[live++]=1;continue;}idx[pick>2?2:pick]++;
    i64 ip=0,vv=0;for(int i=0;i<11;i++){sparse(pos,sgn,s[i],cs[i]);i64 f=2*(i64)lam[i>=5];for(int k=0;k<256;k++){i64 v=f*cs[i][k];ip+=v*X[256*i+k];vv+=v*v;}}
    i64 tilt=-3*(2*ip+vv),l=((tilt+eps+r)%P+P)%P,c0=r>>37<<37,c1=c0+(1LL<<37);if(c1>P)c1=P;i64 up=((l-c0)%P+P)%P,dn=((l-(c1-1))%P+P)%P;int acc=dn<=up&&dn>=LO&&up<HI;
    double theta=tilt/(6*ALPHA);th2+=theta*theta;
    int lo=bj[pick]&511,hi=bj[pick]>>9,bad=0,hints=0,unfit=0;y[0][lo&255]+=lo<256?1:-1;y[1][hi]+=1;
    for(int i=0;i<5;i++)for(int k=0;k<256;k++){int z=y[i][k]+cs[i][k];if(z>=524092||z<=-524092)bad=1;}
    for(int i=0;i<6;i++){sparse(pos,sgn,t0[i],ct0[i]);for(int k=0;k<256;k++){int m0=(512+k-lo)&511,m1=(512+k-hi)&511;i64 a0=A[i][0][m0&255],a1=A[i][1][m1&255];
      i64 wp=w[i][k]+(m0<256?a0:Q-a0)+(m1<256?a1:Q-a1)-cs[5+i][k]+ct0[i][k]+Q,r0;wp%=Q;int h=hb(wp,&r0),w1=((wt_[i][k]+R[0][i][512+k-lo]+R[1][i][512+k-hi]+512)&16383)>>10;
      if(h!=w1){hints++;if(((r0>0?h+1:h+15)&15)!=w1)unfit=1;}}}
    int ok=acc&&!bad&&!unfit&&hints<=55;ac+=acc;sg+=ok;nf+=bad;uf+=unfit;if(acc){hs+=hints;hq+=(double)hints*hints;hn++;}
    oa[live]=acc;os[live]=ok;oh[live]=hints;oe[live++]=exp(theta);}
   if(live==4){whole++;miss4+=!(os[0]|os[1]|os[2]|os[3]);int k=0;for(int a=0;a<4;a++){sa+=oa[a];ss+=os[a];sh+=oh[a];se+=oe[a];shq+=oh[a]*oh[a];seq+=oe[a]*oe[a];for(int c=a+1;c<4;c++,k++)pa[k]+=oa[a]*oa[c],ps[k]+=os[a]*os[c],ph[k]+=oh[a]*oh[c],pe[k]+=oe[a]*oe[c];}}}
  printf("key %d T %d tried %ld t0sq %.0f live %ld void %ld zeros %ld %ld nopick %ld idx %ld %ld %ld acc %ld sign %ld norm %ld unfit %ld hints %ld %.0f %.0f theta2 %.6f whole %ld miss4 %ld sums %.0f %.0f %.0f %.0f %.9f %.9f pairs",key,T,tried,n0,n,vo,b0,b1,np,idx[0],idx[1],idx[2],ac,sg,nf,uf,hn,hs,hq,th2,whole,miss4,sa,ss,sh,shq,se,seq);
  for(int k=0;k<6;k++)printf(" %.0f %.0f %.0f %.9f",pa[k],ps[k],ph[k],pe[k]);puts("");fflush(stdout);tried=0;}
}
