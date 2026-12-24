// upper bound on the mean failure rate; unit q = 1; doubles; all signed 4-sets (128 x 21.8M normal forms)
// args: vs(=vr) Ve(integer units) BK BU BV [extra key variance]; offset o per coordinate = 2^15.1 + 2^10 (halves of the rounding errors, decoder floor)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define NT 6
static double cr[256][128],ci[256][128];
int main(int n,char**a){if(n<6)return fputs("args: vs Ve BK BU BV [extra key variance]\n",stderr),2;int k=4;double vs=atof(a[1]),ve=atof(a[2])/pow(2,64);int BK=atoi(a[3]),BU=atoi(a[4]),BV=atoi(a[5]);
 double Pu=vs*(ve+pow(2,-2*BU)/12),Pk=vs*(ve+(n>6?atof(a[6])/pow(2,64):0)+pow(2,-2*BK)/12),p=pow(2,BV),o=(pow(2,15.1)+1024)/pow(2,32);
 for(int i=0;i<256;i++)for(int w=0;w<128;w++){double th=M_PI*(((2*w+1)*i)%512)/256;cr[i][w]=cos(th);ci[i][w]=sin(th);}
 double Pm=Pu>Pk?Pu:Pk,tm=1/sqrt(16*Pm),fr[NT]={.6,.72,.82,.9,.95,.985},base[NT],au[NT],ak[NT];
 for(int j=0;j<NT;j++){double t=fr[j]*tm,x=t/(2*p);base[j]=-t*(1-4*o)+4*log(sinh(x)/x)+2*t*t*ve;au[j]=t*t*Pu;ak[j]=t*t*Pk;}
 double tot=0,mx=-1e300,S=150;long cnt=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:tot,cnt) reduction(max:mx)
 for(int i=1;i<254;i++)for(int j=i+1;j<255;j++)for(int l=j+1;l<256;l++)for(int s=0;s<8;s++){
  double s1=s&1?-1:1,s2=s&2?-1:1,s3=s&4?-1:1,L[128],best=1e300;
  for(int w=0;w<128;w++){double x=1+s1*cr[i][w]+s2*cr[j][w]+s3*cr[l][w],y=s1*ci[i][w]+s2*ci[j][w]+s3*ci[l][w];L[w]=(x*x+y*y)*(1+1e-12)+1e-12;} // upper bound on |c(w)|^2
  for(int u=0;u<NT;u++){double q[8]={1,1,1,1,1,1,1,1};
   for(int w=0;w<128;w+=8)for(int z=0;z<8;z++)q[z]*=(1-au[u]*L[w+z])*(1-ak[u]*L[w+z]);
   double g=base[u]-k*(log(q[0]*q[1]*q[2]*q[3])+log(q[4]*q[5]*q[6]*q[7]));if(g<best)best=g;}
  tot+=exp(best+S);cnt++;if(best>mx)mx=best;}
 printf("vs %.2f lg sd_e %.3f bits %d %d %d: noise sd/q %.5f (uv) %d B ek %d B patterns %ld lg delta <= %.2f (worst pattern %.2f)%s\n",vs,log2(ve)/2+32,BK,BU,BV,sqrt(1024*(Pu+Pk)+ve+1/(12*p*p)),128*BU+32*BV,128*BK,cnt,(log(tot)-S)/log(2)+7+.01,mx/log(2),n>6?", with extra key variance":"");}
