// products in Z[X]/(X^256+1) by a double-precision transform of length 128, with the same access pattern in every stage
#include <math.h>
typedef struct{double re[128],im[128];}P;
static double wr[8][128],wi[8][128];
static void fft_init(void){for(int s=0;s<7;s++)for(int i=0;i<64;i++){long double a=2*acosl(-1)*(i>>s<<s)/128;wr[s][i]=cosl(a);wi[s][i]=sinl(a);}
 for(int i=0;i<128;i++){long double a=acosl(-1)*i/256;wr[7][i]=cosl(a);wi[7][i]=sinl(a);}}
// coefficients i and i+128 are re[i] and im[i]; the values come out in bit-reversed order
static void fft(P*x){P y,*a=&y,*b=x;
 for(int i=0;i<128;i++){double r=x->re[i],m=x->im[i];y.re[i]=r*wr[7][i]-m*wi[7][i];y.im[i]=r*wi[7][i]+m*wr[7][i];}
 for(int s=0;s<7;s++){for(int i=0;i<64;i++){double ar=a->re[i],ai=a->im[i],br=a->re[i+64],bi=a->im[i+64],dr=ar-br,di=ai-bi;
   b->re[2*i]=ar+br;b->im[2*i]=ai+bi;b->re[2*i+1]=dr*wr[s][i]-di*wi[s][i];b->im[2*i+1]=dr*wi[s][i]+di*wr[s][i];}P*t=a;a=b;b=t;}}
static void ifft(P*x){P y,*a=x,*b=&y;
 for(int s=6;s>=0;s--){for(int i=0;i<64;i++){double ar=a->re[2*i],ai=a->im[2*i],cr=a->re[2*i+1],ci=a->im[2*i+1],dr=cr*wr[s][i]+ci*wi[s][i],di=ci*wr[s][i]-cr*wi[s][i];
   b->re[i]=ar+dr;b->im[i]=ai+di;b->re[i+64]=ar-dr;b->im[i+64]=ai-di;}P*t=a;a=b;b=t;}
 for(int i=0;i<128;i++){double r=y.re[i]/128,m=y.im[i]/128;x->re[i]=r*wr[7][i]+m*wi[7][i];x->im[i]=m*wr[7][i]-r*wi[7][i];}}
// o += the inner product of n transformed elements
static inline void mac(P*restrict o,const P*restrict a,const P*restrict b,int n){for(int j=0;j<n;j++)for(int i=0;i<128;i++){o->re[i]+=a[j].re[i]*b[j].re[i]-a[j].im[i]*b[j].im[i];o->im[i]+=a[j].re[i]*b[j].im[i]+a[j].im[i]*b[j].re[i];}}
static void load(P*o,const int32_t*a,double scale){for(int i=0;i<256;i++)((double*)o)[i]=a[i]*scale;fft(o);}
// o += a b, on integers
static void school(int64_t*o,const int32_t*a,const int32_t*b){for(int i=0;i<256;i++)for(int j=0;j<256;j++){int64_t v=(int64_t)a[i]*b[j];if(i+j<256)o[i+j]+=v;else o[i+j-256]-=v;}}
