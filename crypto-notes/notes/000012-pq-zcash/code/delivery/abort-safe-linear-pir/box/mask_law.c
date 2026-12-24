// lattice box: the mask r is uniform and independent of the low part that is sent; chi-square tests on 2 x 10^7 rows
#include "box.h"
int main(){u32 s[8]={1};Par*p=par(s);Sec*S=al(sizeof(Sec));
 Lin Z={0,0,0,51200,1};const Lin*Zs[1]={&Z};View*G=view(p,1,Zs,1,0);u8*mz=al(b_m1(G)+64);u16*rz=al(2*51200);u64*x=al(8*51200);static double c1[3][16][16],cr[PP];long n=0;
 for(int it=0;it<400;it++){s[1]++;gen(G,S,s,mz,&rz);get(mz+b_key(1),x,51200,26);for(int i=0;i<51200;i++)c1[0][rz[i]*16/PP][x[i]>>22]++,c1[1][rz[i]&15][x[i]&15]++,c1[2][rz[i]&15][x[i]>>22]++,cr[rz[i]]++,n++;}
 for(int k=0;k<3;k++){double a[16]={0},b[16]={0},q=0,u=0;for(int i=0;i<256;i++)a[i/16]+=c1[k][i/16][i%16],b[i%16]+=c1[k][i/16][i%16];for(int i=0;i<256;i++){double e=a[i/16]*b[i%16]/n,z=c1[k][i/16][i%16]-e;q+=z*z/e;}for(int i=0;i<16;i++)u+=(b[i]-n/16.)*(b[i]-n/16.)/(n/16.);printf("chi2 %d: independence %.0f on 225; low part uniform %.0f on 15\n",k,q,u);}
 double q=0;for(int i=0;i<PP;i++)q+=(cr[i]-n/(double)PP)*(cr[i]-n/(double)PP)/(n/(double)PP);printf("r uniform: chi2 %.0f on %d (sd 351), r = 0 seen %.0f of %.0f; rows %ld\n",q,PP-1,cr[0],n/(double)PP,n);}
