#define HOOKS
// shape_search circuit id pm a4 l [ns] : shapes by time (model with assumed unit costs: ns a call; words = committed words); prints wire bytes
extern "C"{
#include "field.h"
}
#include "layout.h"
int main(int c,char**a){if(c<6||strlen(a[2])>9)return fputs("shape_search circuit id pm a4 l [ns]\n",stderr),2;f_init();consts();{char s[99];sprintf(s,"24,12,4,16,300,3000,20,%s,4,7,1,0,0",a[2]);setenv("TOY","1",1);load(a[1],s);}rho=0;long W=WG_;printf("NB %d NI %d words %.2f\n",NB,NI,1.*W/NB);pm=atoi(a[3]);UM_=3;int A4=atoi(a[4]);cs_=atoi(a[5]);CK=cs_?2*cs_+6:0;gp=7;double ns=c>6?atof(a[6]):55,T[]={60,100,150,200,300,450,600,1000,1500,3000};struct R{long L;double t;char s[120];}b[10];for(auto&x:b)x.L=1e9;
 for(dd=12;dd<21;dd++)for(int S=6;S<54;S++)for(tq=S/2+1;tq<=S&&tq<28;tq++)for(mb=4+(tq>15);mb<6;mb++)for(J_=(tq+7)/4;J_<=64;J_++){tx=S-tq;MU=1<<mb;Cn=2*MU*J_;CB_=0;while(1<<CB_<Cn)CB_++;RD=(W+Cn-1)/Cn+4;rp=(2*npad()+Cn-1)/Cn;NS=RD+rp+1;if(NS>1000||NS<24||4*MU*J_>4000)continue;MW=(NS+7)/8*4;NH=8*J_;int cc=1+(MW>TL?nblk(MW-TL):0);
  for(gq=10;gq<25;gq++){K1=4*MU*J_+tq+1;npts=S<<dd;double t=npts*((cc+(A4?.34+.67/(1<<2*A4):1)+1.6*!!cs_)*ns+MW*.75)*1e-6+exp2(gq)*ns*1.05e-6+NB*.028+4;AS=(tq<<dd)*exp2((tx-(128.01+XB_-gq))/tq)+1;if(t>3000||AS<K1*1.2||AS>K1*2.6)continue;K2=K1-1;a4=std::min(A4,dd/2);long L0=wirelen();int i=0;while(t>T[i])i++;if(L0+K1*1.6>b[i].L)continue;
   int p=K1/5;double x;for(int u=0;u<2&&(x=pin_bits(npts,K1,AS,(NS+3)/4,121+XB_,p));u++)p=std::max(2.,p+(128+XB_-x)/117);if(!x||L0+16*p-32>b[i].L)continue;p-=2;while(pin_bits(npts,K1,AS,(NS+3)/4,121+XB_,p)<128.3+XB_)p++;if(2*p<=K1-tq)for(;i<10;i++)if(L0+16*p<b[i].L||L0+16*p==b[i].L&&t<b[i].t)b[i].L=L0+16*p,b[i].t=t,sprintf(b[i].s,"%d,%d,%d,%d,%d,%d,%d,%s,%d,7,%d,%d,%d k %d NS %d cc %d a/k %.2f",J_,tq,tx,dd,p,AS,gq,a[2],mb,pm,a4,cs_,K1,NS,cc,1.*AS/K1);}}
 for(int i=0;i<10;i++)printf("%g: %ld %.0f %s\n",T[i],b[i].L,b[i].t,b[i].s);}
