// parameters from the environment (defaults: main set): TS TH (opened seeded and plain points) HB (mask bytes) GB (grinding bits) XC (0 or 1 further coset) TO (path digests) ARH ARS (tree arities)
#include <math.h>
enum{kd=112,mu=64,D=kd+mu,sl=1}; // top coefficients, seeded points, row dimension, salt cells
static int ng,R2,nH,NC,th,ts,hB,gb,xc,E_,TO,R,hs,hf,hb,nh,NW,nl[2],ar[2][8],oU,oH,oY,oS,oC,oN,cB,tot;
#define EV(s,d) (getenv(s)?atoi(getenv(s)):d)
static void par(int n){NC=n;th=EV("TH",45);hB=EV("HB",84);gb=EV("GB",7);xc=EV("XC",1);TO=EV("TO",168);ts=EV("TS",mu-th);E_=mu-ts-th;R=(n+kd-2)/(kd-1)+6&~3;R2=R/4;nH=2*R2+4;hs=(hB+15)/16;hf=hB/16;hb=hB%16;ng=64+8*xc;nh=512+64*xc;NW=2*(sl+R+hs);
 const char*s[2]={getenv("ARH")?getenv("ARH"):xc?"22233":"444",getenv("ARS")?getenv("ARS"):"24"};for(int k=0;k<2;k++)for(nl[k]=0;s[k][nl[k]];nl[k]++)ar[k][nl[k]]=s[k][nl[k]]-'0';
 oU=132;oH=oU+(kd+E_)*hB;oY=oH+16*nH;oS=oY+16*(kd+E_);oC=oS+32*ts;cB=16*(sl+R)+hB;oN=oC+th*cB;tot=oN+32*TO;if(R-3>kd||NW>100||hB%2||hs>8||ts<0||ts>64||xc>1)abort();}
static void parw(uint8_t*p){int q[12]={NC&255,NC>>8,kd,th,ts,hB,gb,xc,mu,sl,TO&255,TO>>8};memset(p,0,32);for(int i=0;i<12;i++)p[i]=q[i];for(int k=0;k<2;k++)for(int i=0;i<nl[k];i++)p[16+8*k+i]=ar[k][i];}
