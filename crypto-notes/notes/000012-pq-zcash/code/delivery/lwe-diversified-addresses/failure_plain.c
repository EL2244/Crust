// Plainer failure bound of the Gaussian sets: union over all signed 4-sets, both factors of each product subgaussian, no tilting
// args q k kp sd BK BU BV eta, as in failure_gaussian.c
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define NT 16
int main(int c,char**a){if(c!=9)return fputs("args: q k kp sd BK BU BV eta\n",stderr),2;
 double q=atof(a[1]),k=atof(a[2]),kp=atof(a[3]),vs=pow(atof(a[4]),2),eta=atoi(a[8]),W=q/pow(2,atoi(a[7])),C[512],T[NT],B[NT],tot=0;
 double vk=pow(q/pow(2,atoi(a[5])),2)/12+.25,vu=pow(q/pow(2,atoi(a[6])),2)/12+.25,Pk=eta/2*(vs+vk),Pu=vs*(eta/2+vu),l0=(q-1.6*W)/(1024*(kp*Pk+k*Pu));
 for(int i=0;i<512;i++)C[i]=cos(M_PI*i/256);
 for(int t=0;t<NT;t++){double l=T[t]=l0*(0.35+0.045*t);B[t]=-l*(q-4)+eta*l*l+4*log(sinh(l*W/2)/(l*W/2));}
 #pragma omp parallel for schedule(dynamic) reduction(+:tot)
 for(int x=1;x<256;x++)for(int y=x+1;y<256;y++)for(int z=y+1;z<256;z++){double p[6][128];int d[6]={x,y,z,y-x,z-x,z-y};
  for(int i=0;i<6;i++)for(int o=0;o<128;o++)p[i][o]=C[d[i]*(2*o+1)&511];
  for(int s=0;s<8;s++){double e1=s&1?-1:1,e2=s&2?-1:1,e3=s&4?-1:1,n[128],mx=0,best=0; // n = |c(omega)|^2
   for(int o=0;o<128;o++){n[o]=4+2*(e1*p[0][o]+e2*p[1][o]+e3*p[2][o]+e1*e2*p[3][o]+e1*e3*p[4][o]+e2*e3*p[5][o]);mx=n[o]>mx?n[o]:mx;}
   for(int t=0;t<NT;t++){double u=T[t]*T[t]*Pu,v=T[t]*T[t]*Pk,pu=1,pk=1;if(u*mx>=.99||v*mx>=.99)break;
    #pragma omp simd reduction(*:pu,pk)
    for(int o=0;o<128;o++){pu*=1-u*n[o];pk*=1-v*n[o];}
    double G=B[t]-k*log(pu)-kp*log(pk);if(G<best)best=G;}
   tot+=exp(best+200);}}
 printf("log2d %.2f\n",(log(tot*128)-200)/log(2)+.03);}
