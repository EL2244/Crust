// simulate beta N out [seed [faults]]: N x (Rec | body), random coins and weights, bodies as the simulator samples them. Test data only
// With faults, record n fails one test and no other: 0 y1 = 0, 1 read-out of z, 2 gate test, 3 and 5 links, 4 first sum, 6 g fits, 7 z fits, 8 to 10 names, then the digests, 18 the last word of g; with pins 19 the top bits of vx, 20 cm, 21 id, 22 pid
// The count "bad" covers Check on the first two fault-free records only. run.sh then runs Check on all of them.
#include "common.h"
struct Rn{u64 s; u64 operator()(){u64 z=s+=0x9E3779B97F4A7C15;z=(z^z>>30)*0xBF58476D1CE4E5B9;z=(z^z>>27)*0x94D049BB133111EB;return z^z>>31;} void fill(void*p,long n){R(i,n)((u8*)p)[i]=(*this)()>>23;}};
static void put(u8*B,long o,long i,F x){pw_unphi(kw(B,o,i)^x,B+o+16*i);}
int main(int c,char**a){pw_init(); int be=atoi(a[1]),N=atoi(a[2]),M=m3(be),bad=0; long st=stride(be); u8*o=(u8*)aligned_alloc(64,st*N+63&-64);
#pragma omp parallel for schedule(dynamic) reduction(+:bad)
 for(int n=0;n<N;n++){int ft=c>5?n:-1; Rn g={(u64)(c>4?atol(a[4]):1)<<32|n}; g.s=g(); Rec*r=(Rec*)(o+st*n); u8*B=(u8*)(r+1); memset(r,0,st); r->beta=be;r->M3=M;r->p=ft==9||n%3==1; g.fill(r->r,(u8*)(r->aw+NWD)-(u8*)r->r); memset(r->AL,0,256); memset(r->al+C_MM+1,0,16*(NJ-C_MM-1)); R(q,TQ)r->x[q]=1024*q+g()%1024; g.fill(B,blen(be)); memset(B+B_P1-4,0,4); if(ft==18)B[B_P1-1]=128;
  if(!r->p)memset(B+B_PORT+128,0,128); if(!ft)B[B_PORT+255]=128; g.fill(r->idw,63); if(ROUTE>1)R(j,2)B[B_O+288*j+286]&=7,B[B_O+288*j+287]=0; if(ft==19)B[B_O+574]|=8; tieall(r,B); if(ft==8)r->nf[0][1][31]^=64; if(ft==9)r->nf[1][1][0]^=2; if(ft==10)r->a[16]^=1; if(ft==20)r->cm[1][C_OM-1]^=128; if(ft==21)r->idw[31]^=1; if(ft==22)r->pid[30]^=1; static __thread F P[9216]; static __thread u16 Rr[96*4096],val[3][TQ]; pw_pub(r,P);
  if(ft!=1)put(B,B_V(M),0,rdz(r,B,P)); if(ft!=2)put(B,B_P3,0,kd(B,B_P3,P+PX3,n3(M))^gate(r,B,P)); if(ft!=3)put(B,B_P2,0,kw(B,B_P3,M-1)^kd(B,B_P2,P+PX2,156)); if(ft!=4)put(B,B_P1,63,kw(B,B_P1,63)^r->y0^kd(B,B_PORT,r->la,NPORT)); if(ft!=5)put(B,B_P1,0,kw(B,B_P2,31)^kd(B,B_P1,P+PX1,316));
  pw_big(r,Rr); vals(r,B,val); R(q,TQ){u16 x[32][64]; col(r,B,q,x); for(int p=2;p>=0;p--){u16 s=val[p][q]; R(k,be+1)for(int j=k?0:16;j<(k?64:37+(p<2));j++)s^=pw_b16(x[k][j],Rr[3*(4096*k+64*q+j)+p]); if(p==2&&!q&&ft==7)s^=1; if(p<2)x[0][38+p]=s; else x[0][37]=pw_b16(s,pw_bi(Rr[192*q+113]));} if(q==TQ-1&&ft==6)x[0][37+2]^=1<<15; memcpy(B+B_C(be,q),x,C0);}
  u8 d[7][64]; digests(r,B,d); R(i,7)memcpy(r->d[i],d[i],C_WD); if(ft>10&&ft<18)r->d[ft-11][C_WD-1]^=128; Sp s; s.add(r,sizeof*r); s.end(PAD(0,0),d); memcpy(r->item,d,32); if(n<2&&ft<0)bad+=!!check(r,B);}
 FILE*f=fopen(a[3],"wb"); fwrite(o,st,N,f); fclose(f); printf("stride %ld bad %d\n",st,bad); return bad;}
