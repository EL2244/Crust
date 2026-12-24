#define HOOKS
// shape_search circuit id l wire [rows] : shapes by time, with the unit costs of ../one-tree/shape_search.cpp; the shortest record (wire 0) or encoding (wire 1). rows: data rows at 576 slots a row, in place of the circuit's
extern "C"{
#include "field.h"
}
#include "layout.h"
int main(int c,char**a){if(c<5||strlen(a[2])>9)return fputs("shape_search circuit id l wire [rows]\n",stderr),2;f_init();consts();{char s[99];sprintf(s,"24,12,4,16,300,3000,20,%s,4,0,0",a[2]);setenv("TOY","1",1);load(a[1],s);}long W=c>5?576*atoi(a[5]):WG_;printf("NB %d NI %d words %.2f\n",NB,NI,1.*W/NB);cs_=atoi(a[3]);CK=cs_?2*cs_+6:0;int wi=atoi(a[4]);double ns=55,T[]={60,100,150,200,250,320,450,600,1150,1500};struct R{long L;double t;char s[160];}b[10];for(auto&x:b)x.L=1e9,x.t=x.s[0]=0;
 for(dd=12;dd<21;dd++)for(int S=6;S<54;S++)for(tq=S/2+1;tq<=S&&tq<=28;tq++)for(mb=4+(tq>15);mb<6;mb++)for(J_=(tq+7)/4;J_<=64;J_++){tx=S-tq;MU=1<<mb;Cn=2*MU*J_;CB_=0;while(1<<CB_<Cn)CB_++;RD=(W+Cn-1)/Cn+4;kd=4*MU*J_;K1=kd+tq+1;NH=8*J_;rho=0;dims();if(NS>1000||NS<24||kd>3000)continue;int cc=1+(MW>TL?nblk(MW-TL):0);
  for(gq=10;gq<25;gq++){double t=npts*((cc+1+1.6*!!cs_)*ns+MW*.75)*1e-6+exp2(gq)*ns*1.05e-6+NB*.028+4;AS=(tq<<dd)*exp2((tx-(128.01+XB_-gq))/tq)+1;if(t>1500||AS<K1+3*MU)continue;int lo=MU,hi=std::min((AS-K1)/3,AS-K2);if(hi<lo||seed_bits(npts,K1,AS,NS,hi)<128.1+XB_)continue;
   while(lo<hi){int m=(lo+hi)/2;if(seed_bits(npts,K1,AS,NS,m)<128.1+XB_)lo=m+1;else hi=m;}rho=lo;dims();long L=wi?wirelen():reclen();if(mm<13)for(int i=9;i>=0&&t<=T[i];i--)if(L<b[i].L||L==b[i].L&&t<b[i].t)b[i].L=L,b[i].t=t,sprintf(b[i].s,"%d,%d,%d,%d,%d,%d,%d,%s,%d,0,%d %d k %d record %ld wire %ld a/k %.2f",J_,tq,tx,dd,rho,AS,gq,a[2],mb,cs_,NS,K1,reclen()-32,wirelen(),1.*AS/K1);}}
 for(int i=0;i<10;i++)printf("%g: %.0f %s\n",T[i],b[i].t,b[i].s);}
