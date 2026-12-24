// prints the vectors of reference.py from the C code
#define NOZERO
#include "kem.c"
#include <stdio.h>
static void hx(const char*n,const void*p,int l){printf("%s ",n);for(int i=0;i<l;i++)printf("%02x",((u8*)p)[i]);puts("");}
static void run(i32*o,u32*x,int l){if(l==1024)nar(o,x);else chiw(o,x,l);}
int main(){dk_init();hx("id",ID,32);printf("T %u %u %u %u\n",Tu[0],Tu[1023],Tv[0],Tv[255]);static Key k;
 for(int n=0;n<4;n++){u8 z[144],b=n,mu[32],a[1584],c[LC],y[LC],P[144],K[32];O(tK,z,144,&b,1);memcpy(mu,z+48,32);mu[30]&=127;mu[31]=0;dk_key(&k,z);dk_addr(a,&k,z+32);dk_seal(c,K,a,mu,z+80,n%2?z+112:0);
  hx("dk",z,32);hx("mu",mu,32);hx("ad",z+80,32);hx("cx",z+112,32*(n%2));hx("addr",a,1584);hx("c",c,LC);hx("K",K,32);
  for(int j=0;j<4;j++){memset(y,j==2?255:0,LC);char s[32];sprintf(s,"%s %d",(char*[]){"dec","dec.zero","dec.ones","dec.addr"}[j],dk_dec(P,&k,j==0?c:j==3?a:y,z+80));hx(s,P,144);}}
 for(int t=0;t<3;t++){int l=t?3072+1024*t:1024,V=t?2048:16,n1=t?256:32,n2=t?769:68;const i32*C1=t?W1:N1;const i64(*C2)[3]=t?W2:N2;static u32 w[5216] AL,x[5216] AL;static i32 o[5120] AL;u8 b=l/1024,h[32];char s[64];O8(tE,w,4*l+384,&b,1);
  for(int e=0;e<5;e++){int ne=(int[]){0,5,16,17,40}[e];memcpy(x,w,sizeof w);for(int j=0;j<ne;j++)x[(j*j*37+j*11)%l]|=~1u;run(o,x,l);O(tH,h,32,o,4*l);sprintf(s,"chi.esc %d %d %d",V,l,ne);hx(s,h,32);}
  for(int i=0;i<l;i++)x[i]=(u32)(C1[i/2%n1]-i%2)*2+i/512%2;run(o,x,l);O(tH,h,32,o,4*l);sprintf(s,"chi.edge1 %d %d",V,l);hx(s,h,32);
  for(int q=0;q<3;q++){memset(x,0,sizeof x);u64*y=(u64*)(x+l);for(int j=0;j<16;j++){x[j]=~1u;const i64*c=C2[n2-1-j/2*(n2/8)-q];u64 a=c[0],b=c[1],d=c[2]+1-j%2;b+=d>>63;a+=b>>63;y[j]=2*a+1;y[16+j]=2*b+1;y[32+j]=2*d+1;}
   run(o,x,l);printf("chi.edge2 %d %d %d",V,l,q);for(int i=0;i<16;i++)printf(" %d",o[i]);puts("");}}
 for(int t=0;t<6;t++){i64 m=(int[]){2,3,5,17,1001,1<<21}[t];i32 L[N];u8 mu[32];char s[32];for(i64 i=0;i<N;i++)L[i]=(i*i*i/11+i/3)*(m>2000?9973:1)%m-m/2;decode(mu,L);sprintf(s,"decode %ld",m);hx(s,mu,32);}}
