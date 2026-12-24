// Enc and Addr for Cortex-M4 in little RAM: integer products (Toeplitz splitting, 3 levels), one stream at a time.
// Keccak: keccak_asm.h (assembly). FULL=0: branch-free search in an SRAM table (no data cache assumed); FULL=1: full scans. Input and output lie in port memory, outside the RAM count.
#include <stdint.h>
typedef uint8_t u8;typedef int8_t i8;typedef int16_t i16;typedef uint32_t u32;typedef uint64_t u64;typedef int32_t i32;typedef int64_t i64;
#define AL
#include "tables.h"
#include "id.h"
#include "dither.h"
#include "keccak_asm.h"
#define NI static __attribute__((noinline))
void*memset(void*p,int c,unsigned n){for(volatile u8*q=p;n--;)*q++=c;return p;}void*memcpy(void*p,const void*s,unsigned n){const u8*t=s;for(volatile u8*q=p;n--;)*q++=*t++;return p;}
static struct{i8 r[4][256];u32 acc[5][256],s[52],s0[52],q[34];union{struct{u32 A[2][256],b[2][256];i16 T[960];};struct{i32 C[256],f[17];u64 y[2][48];u8 e[2][384],EB[1536];};};}G;static int pos,ln;
static void cp(u32*a,const u32*b,int n){while(n--)*a++=*b++;}static void z(u32*a,int n){while(n--)*a++=0;}
NI void beg(const char*t,int m,const u8*in,int l){u8*b=(u8*)G.q;z(G.q,34);z(G.s0,50);int n=8*(43+m);b[0]=1;b[1]=136;b[2]=1;b[4]=2;b[5]=n>>8;b[6]=n;memcpy(b+7,NET "/K/",10);memcpy(b+17,t,m);b[17+m]='/';memcpy(b+18+m,ID,32);il(G.s0,G.q,17);kfo(G.s0,G.s0,25);
 for(;l>=136;l-=136,in+=136)il(G.s0,(u32*)in,17),kfo(G.s0,G.s0,25);if(l)il(G.s0,(u32*)in,l/8);ln=l/4;G.s0[33]^=1u<<31;} // lengths are multiples of 8
NI void str(u32 d){cp(G.s,G.s0,50);il(G.s+ln,(u32[]){d,0},1);pos=34;}
static inline u32*nx(void){if(pos==34)kfo(G.s,G.s,25),ul(G.q,G.s,17),pos=0;pos+=2;return G.q+pos-2;}
NI void H(u8*o,int n,const char*t,int m,const u8*in,int l){beg(t,m,in,l);str(4);memcpy(o,nx(),n);}
static inline i32 draw(u32 x,const i32*C,const int n,u8*e,int k){i32 v=x>>1,m=0,s=-(x&1),es=(C[n-1]-1-v)>>31;
 if(FULL)for(int j=0;j<n;j++)m-=(C[j]-1-v)>>31;else _Pragma("unroll")for(int h=n/2;h;h/=2)m+=h&(C[m+h-1]-1-v)>>31;e[k]=(es&1)|(s&2);return ((m^s)-s)&~es;}
NI void resid(const u64*y,const i64(*C)[3],int n){for(int i=0;i<16;i++){u64 a=y[i]>>1,b=y[16+i]>>1,c=y[32+i]>>1;i32 s=0;for(int j=0;j<n;j++)s+=(C[j][0]-a-((C[j][1]-b-((C[j][2]-c)>>63))>>63))>>63;G.f[i]=s;}G.f[16]=0;}
static inline i32 late(u32 e,i32*k){i32 v=0,s=-(e>>1&1);if(FULL)for(int j=0;j<16;j++)v|=G.f[j]&((*k^j)-1)>>31;else v=G.f[*k];e&=1;*k+=e&(*k-16)>>31;return ((v^s)-s)&-e;}
static inline u32*at(int p){return p<1024?&G.acc[p&3][p>>2]:&G.acc[4][p-1024];}
#define EB G.EB // two bits a draw, by column
NI void coins(int nn,int l){int R=l/16;cp((u32*)G.C,(u32*)W1,256);z(*G.acc,1280);
 for(int s=0;s<8;s++){str(s|0x400);u8*e0=G.e[0],*e1=G.e[1];int k=0;
  if(nn){for(int w=0;w<64;w++,k++){u32*x=nx();int p=16*w+2*s;i32 m0=0,m1=0,a=x[0]>>1,b=x[1]>>1,s0=-(x[0]&1),s1=-(x[1]&1);for(int j=0;j<26;j++)m0-=(N1[j]-1-a)>>31,m1-=(N1[j]-1-b)>>31;a=(25-m0)>>31;b=(25-m1)>>31;e0[k]=(a&1)|(s0&2);e1[k]=(b&1)|(s1&2);G.r[p&3][p>>2]=((m0^s0)-s0)&~a;G.r[(p&3)+1][p>>2]=((m1^s1)-s1)&~b;}
   for(int w=0;w<6;w++)cp((u32*)&G.y[0][8*w+s],nx(),2);}
  if(l){for(int b=0;b<16;b+=4)for(int w=0;w<R;w++,k++){u32*x=nx();int p=16*w+2*s;*at(p)+=(u32)draw(x[0],G.C,256,e0,k)<<b;*at(p+1)+=(u32)draw(x[1],G.C,256,e1,k)<<b;}
   for(int w=0;w<6;w++)cp((u32*)&G.y[1][8*w+s],nx(),2);}
  for(int h=0;h<2;h++)for(int i=0;i<k;i+=4){u8*e=G.e[h]+i;EB[(2*s+h)*96+i/4]=e[0]|e[1]<<2|e[2]<<4|e[3]<<6;}}
 if(nn){i32 k=0;resid(G.y[0],N2,68);for(int c=0;c<16;c++)for(int w=0;w<64;w++)G.r[c&3][4*w+c/4]+=late(EB[c*96+w/4]>>w%4*2,&k);}
 if(l){i32 k=0;resid(G.y[1],W2,769);for(int c=0;c<16;c++){u8*e=EB+c*96+16*nn;for(int b=0;b<16;b+=4,e+=R/4)for(int w=0;w<R;w++)*at(16*w+c)+=(u32)late(e[w/4]>>w%4*2,&k)<<b;}}}
// o[i] += sum_j T[i - j] a[j]; T points at index 0 of -(n-1)..n-1
NI void base(u32*o,const i16*T,const u32*a){for(int i=0;i<32;i+=4,o+=4,T+=4){u32 p=o[0],q=o[1],r=o[2],s=o[3];i32 t1=T[1],t2=T[2],t3=T[3],t0;const i16*t=T;
 for(const u32*x=a;x<a+32;x+=4,t-=4){u32 y=x[0];t0=t[0];p+=y*t0;q+=y*t1;r+=y*t2;s+=y*t3;y=x[1];t3=t[-1];p+=y*t3;q+=y*t0;r+=y*t1;s+=y*t2;y=x[2];t2=t[-2];p+=y*t2;q+=y*t3;r+=y*t0;s+=y*t1;y=x[3];t1=t[-3];p+=y*t1;q+=y*t2;r+=y*t3;s+=y*t0;}o[0]=p;o[1]=q;o[2]=r;o[3]=s;}}
NI void dif(u32*d,const u32*a,const u32*b,int n){_Pragma("unroll 4")while(n--)*d++=__builtin_arm_ssub16(*a++,*b++);}
NI void ad(u32*d,const u32*a,int n,int s){_Pragma("unroll 4")while(n--)*d+++=*a++*s;}
NI void tm(u32*o,const i16*T,u32*a,int n,i16*w){if(n==32){base(o,T,a);return;}int h=n/2;
 dif((u32*)w,(u32*)(T-n),(u32*)(T-h),h);tm(o,w+h,a+h,h,w+n);dif((u32*)w,(u32*)T,(u32*)(T-h),h);tm(o+h,w+h,a,h,w+n);ad(o+h,o,h,-1);ad(a,a+h,h,1);tm(o,T,a,h,w);ad(o+h,o,h,1);ad(a,a+h,h,-1);}
NI void mul(u32*o,const i8*r,u32*a){for(int i=0;i<256;i++)G.T[256+i]=r[i],G.T[i]=-r[i];tm(o,G.T+256,a,256,G.T+512);}
static u8*op;static u32 oa,on;static inline void put(u32 v,int B){oa|=v<<on;for(on+=B;on>7;on-=8,oa>>=8)*op++=oa;}
static void ldA(void){for(int i=0;i<256;i++){u32*x=nx();G.A[0][i]=x[0];G.A[1][i]=x[1];}}
NI void addr(u8*o,const u8*in){u32 t[20];memcpy(t,in,48);H((u8*)(t+12),32,"sg",2,(u8*)t,48);memcpy(o,t+8,48);beg("S",1,(u8*)t,32);coins(1,0);beg("E",1,(u8*)t,80);coins(0,1024);beg("X",1,(u8*)(t+8),48);
 for(int s=0;s<8;s++){str(s|0x400);ldA();for(int h=0;h<2;h++)mul(G.acc[s/2],G.r[s%2*2+h],G.A[h]);for(int w=0;w<64;w++){u32*x=nx();*at(16*w+2*s)+=x[0]&0xfffff;*at(16*w+2*s+1)+=x[1]&0xfffff;}}
 op=o+48;for(int i=0;i<1024;i++)put(*at(i)>>20,12);}
NI void enc(u8*c,const u8*in){u32 P[36];const u8*a=in+64;memcpy(P,in,112);H((u8*)(P+28),32,"Hb",2,a+48,1536);H(c+1584,32,"K",1,(u8*)P,144);H(c+1568,16,"M",1,in,64);for(int i=0;i<16;i++)c[1568+i]^=a[i];beg("Gc",2,(u8*)P,144);coins(1,1280);beg("X",1,a,48);
 for(int g=0;g<8;g++){int s=g%4*2+g/4;str(s|0x400);ldA();for(int h=0;h<2;h++)mul(G.acc[s%2*2+h],G.r[s/2],G.A[h]);
  for(int w=0;w<64;w++){u32*x=nx();const u8*b=a+48+24*w+3*s;u32 y=b[0]|b[1]<<8|b[2]<<16;G.b[0][4*w+s/2]=(y<<20)+(1<<19)-(x[0]&0xfffff);G.b[1][4*w+s/2]=(y>>12<<20)+(1<<19)-(x[1]&0xfffff);}
  if(g%4==3)for(int h=0;h<2;h++)mul(G.acc[4],G.r[s%2*2+h],G.b[h]);}
 u8*w=(u8*)G.T;int p=1;for(int i=0;i<4;i++)w[i]=in[0]&1;for(int L=4;L<256;L*=2){u8 r=0;for(int i=0;i<L-1;i++,p++)r^=w[L+i]=in[p>>3]>>(p&7)&1;w[2*L-1]=r;for(int i=0;i<L;i++)w[i]^=w[L+i];}
 op=c;for(int i=0;i<1024;i++)put((*at(i)+TT[i])>>21,11);for(int i=0;i<256;i++)put((G.acc[4][i]+TT[1024+i])>>27^w[i]<<4,5);}
void _start(int m){if(m)enc((u8*)0x50000000,(u8*)0x60000000);else addr((u8*)0x50000000,(u8*)0x60000000);}
