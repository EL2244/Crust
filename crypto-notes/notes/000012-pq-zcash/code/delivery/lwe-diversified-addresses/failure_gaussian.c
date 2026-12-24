// Failure bound of the Gaussian sets (Lemma 9): union over all patterns of four signed coefficients; s and e+eps_b integrated (subgaussian), blocks r and e1+eps_u tilted
// args q k kp sd BK BU BV eta; k, kp are the ranks of s and r, eta the binomial parameter, sd^2 = sigma^2 + 1/12
// Output: c, ek are the bytes of a ciphertext and of b. In log2: log2d is the bound, worst its largest single pattern,
// flat the sum if every pattern had the same size at all complex roots, uncoded the bound without the Reed-Muller code
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define NT 12
#define O 200
static double C[512],P[2][2*O+1];
static void tilt(double*p,double th,double*lz,double*vp){double z=0,m[40]={0};for(int i=-O;i<=O;i++){double w=p[i+O];if(w==0)continue;w*=exp(th*i*i/2);z+=w;double t=1;for(int j=1;j<30;j++){t*=(double)i*i;m[j]+=w*t;}}
 double b=0,df=1;for(int j=1;j<30;j++){df*=2*j-1;double t=pow(m[j]/z/df,1./j);if(t>b)b=t;}*lz=log(z);*vp=b*(1+1e-9);}
int main(int c,char**a){if(c!=9)return fputs("args: q k kp sd BK BU BV eta\n",stderr),2;
 double q=atof(a[1]),k=atof(a[2]),kp=atof(a[3]),sg=atof(a[4]);int BK=atoi(a[5]),BU=atoi(a[6]),BV=atoi(a[7]),eta=atoi(a[8]);
 if(eta<0||eta>8||q/pow(2,BU+1)>O-10)return fputs("eta or q / 2^BU out of range\n",stderr),2;
 for(int i=0;i<512;i++)C[i]=cos(M_PI*i/256);
 P[0][O-eta]=1;for(int t=0;t<2*eta;t++)for(int i=2*O;i>0;i--)P[0][i]=(P[0][i]+P[0][i-1])/2;
 double E[2*O+1]={0};long h=(q-1)/2;for(long w=-h;w<=h;w++){double x=w/pow(2,BU),f=floor(x);E[O+(int)f]+=(1-(x-f))/q;E[O+(int)f+1]+=(x-f)/q;}
 for(int i=0;i<=2*O;i++)if(E[i]>0)for(int j=-8;j<=8;j++)P[1][i+j]+=E[i]*P[0][O+j];
 double Dk=q/pow(2,BK),ve=sg*sg+(Dk>1?Dk*Dk/12+.25:0),cx[2]={ve/q/q,sg*sg/q/q},cnt[2]={kp,k},pv=pow(2,BV),var=0,vx[2];
 for(int j=0;j<2;j++){vx[j]=0;for(int i=-O;i<=O;i++)vx[j]+=P[j][i+O]*i*i;var+=cnt[j]*256*cx[j]*vx[j];}
 double b1=0;for(double th=10;th<2e4;th*=1.02){double G=-th/2*0.5+th/q+th*th*vx[0]/q/q/2+log(sinh(th/2/pv)/(th/2/pv));for(int j=0;j<2;j++){double lz,vp;tilt(P[j],th*th*cx[j],&lz,&vp);G+=cnt[j]*256*lz;}if(G<b1)b1=G;}
 double th0=(0.25-0.4/pv)/var,base[NT],gg[NT][2];
 for(int t=0;t<NT;t++){double th=th0*(0.4+0.055*t);base[t]=4*(-th/4+th/q+th*th*vx[0]/q/q/2+log(sinh(th/2/pv)/(th/2/pv)));for(int j=0;j<2;j++){double T=th*th*cx[j]*4,lz,vp;tilt(P[j],T,&lz,&vp);base[t]+=cnt[j]*256*lz;gg[t][j]=T*vp;}}
 double tot=0,worst=-1e9;
 #pragma omp parallel for schedule(dynamic) reduction(+:tot) reduction(max:worst)
 for(int x=1;x<256;x++)for(int y=x+1;y<256;y++)for(int z=y+1;z<256;z++){double p[6][128];int d[6]={x,y,z,y-x,z-x,z-y};
  for(int i=0;i<6;i++)for(int o=0;o<128;o++)p[i][o]=C[d[i]*(2*o+1)&511];
  for(int s=0;s<8;s++){double e1=s&1?-1:1,e2=s&2?-1:1,e3=s&4?-1:1,nu[128],mx=-9;for(int o=0;o<128;o++){nu[o]=.5*(e1*p[0][o]+e2*p[1][o]+e3*p[2][o]+e1*e2*p[3][o]+e1*e3*p[4][o]+e2*e3*p[5][o]);mx=nu[o]>mx?nu[o]:mx;}
   double best=0;for(int t=0;t<NT;t++){double G=base[t];int ok=1;for(int j=0;j<2;j++){double u=gg[t][j];if(u*mx>=0.98){ok=0;break;}double pr=1;
    #pragma omp simd reduction(*:pr)
    for(int o=0;o<128;o++)pr*=1-u*nu[o];G-=cnt[j]*log(pr);}if(ok&&G<best)best=G;}
   tot+=exp(best+200);if(best>worst)worst=best;}}
 double mb=0;for(int t=0;t<NT;t++)if(base[t]<mb)mb=base[t];
 printf("q %.0f n %.0f m %.0f sig %.2f BK %d BU %d BV %d eta %d: c %.0f ek %.0f sd/q %.4f log2d %.2f worst %.1f flat %.1f uncoded %.1f\n",q,k*256,kp*256,sg,BK,BU,BV,eta,k*32*BU+32*BV+16,kp*32*BK,sqrt(var),(log(tot*128)-200)/log(2)+.03,worst/log(2),mb/log(2)+31.4,b1/log(2)+9);}
