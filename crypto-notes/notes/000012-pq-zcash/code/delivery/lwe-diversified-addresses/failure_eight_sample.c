// Failure bound of D87 (Lemma 15): union over all choices of four signed coefficients, layered by the largest size of the key at a complex root
// args 2^BK 2^BU 2^BV v1 sqrt(v2) offset; offset bounds the rounding offsets, 7169 for this set
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define NL 4
#define NT 8
#define K (NL*NT)
#define G 128
static double C[512]; static float F[16*G+2][K] __attribute__((aligned(64))),R[16*G+2][K];
int main(int c,char**a){if(c!=7)return fputs("args: 2^BK 2^BU 2^BV v1 sqrt(v2) offset\n",stderr),2;
 double q=8380417,pk=atof(a[1]),pu=atof(a[2]),pv=atof(a[3]),s1=atof(a[4]),s2=atof(a[5]);
 double vk=q*q/pk/pk/12,vu=q*q/pu/pu/12+2,W=q/pv,off=4*atof(a[6]),X[NL+1]={0,50,80,110,140},base[K];
 double var=3584*(s1*7168+s2*s2+vk+vu),l0=(q-1.2*W)/(4*var);
 for(int i=0;i<512;i++)C[i]=cos(M_PI*i/256);
 for(int l=0;l<NL;l++)for(int t=0;t<NT;t++){int k=l*NT+t;double la=l0*(l==0?0.58+0.055*t:0.40+0.065*t);
  base[k]=-la*(q-off)+4*(log(sinh(la*W/2)/(la*W/2))+la*la);
  for(int g=0;g<16*G+2;g++){double y=g/(double)G,a0=2*la*la*y*(s2*s2+vk),a1=2*la*la*y*s1*512,be=2*la*la*y*vu,Xh=X[l+1];
   F[g][k]=1e6;R[g][k]=0; if(a0+a1*Xh>=0.999)continue; double c0=-7*log(1-a0),al=(-7*log(1-a0-a1*Xh)-c0)/Xh; if(al+be>=0.999)continue;
   F[g][k]=c0-7*log(1-al)-7*log(1-al-be)+1e-6;
   if(l){double b=0;for(double tt=0;tt<1-al-be;tt+=0.002){double r=log(128)-tt*X[l]+7*(log(1-al)-log(1-al-tt))+7*(log(1-al-be)-log(1-al-be-tt));if(r<b)b=r;}R[g][k]=b;}}}
 double tot[NL]={0},worst=-1e9;
 #pragma omp parallel for schedule(dynamic) reduction(+:tot[:NL]) reduction(max:worst)
 for(int x=1;x<256;x++)for(int y=x+1;y<256;y++)for(int z=y+1;z<256;z++){double p[6][128];
  for(int o=0;o<128;o++){int m=2*o+1;p[0][o]=C[x*m&511];p[1][o]=C[y*m&511];p[2][o]=C[z*m&511];p[3][o]=C[(y-x)*m&511];p[4][o]=C[(z-x)*m&511];p[5][o]=C[(z-y)*m&511];}
  for(int s=0;s<8;s++){double e1=s&1?-1:1,e2=s&2?-1:1,e3=s&4?-1:1;float S[K]={0};int mx=0;
   for(int o=0;o<128;o++){double v=4+2*(e1*p[0][o]+e2*p[1][o]+e3*p[2][o]+e1*e2*p[3][o]+e1*e3*p[4][o]+e2*e3*p[5][o]);int g=(int)(v*G)+1;if(g>mx)mx=g;for(int k=0;k<K;k++)S[k]+=F[g][k];}
   for(int l=0;l<NL;l++){double b=0;for(int t=0;t<NT;t++){int k=l*NT+t;double v=base[k]+S[k]+R[mx][k]+0.01;if(v<b)b=v;}tot[l]+=exp(b+200);if(b>worst)worst=b;}}}
 double T=0;printf("offset %.0f ",off/4);printf("pk %s pu %s pv %s s1sq %s s2 %s sd/q %.4f layers",a[1],a[2],a[3],a[4],a[5],sqrt(var+W*W/12)/q);for(int l=0;l<NL;l++){T+=tot[l];printf(" %.1f",(log(tot[l]*128)-200)/log(2));}
 printf(" : log2 delta <= %.3f worst %.1f\n",(log(T*128)-200)/log(2),worst/log(2));}
