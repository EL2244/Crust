// cc -O2 hints.c -o hints
#include <stdio.h>
#include <stdint.h>
typedef uint32_t u;
static u mo(u x){x^=(x&0x55555555)<<1;x^=(x&0x33333333)<<2;x^=(x&0x0f0f0f0f)<<4;x^=(x&0x00ff00ff)<<8;x^=x<<16;return x;}
int main(){int bad=0;for(int v=0;v<4096;v++){int a[5],b[5],h=v>>10&1,g=v>>11;for(int i=0;i<5;i++)a[i]=v>>i&1,b[i]=v>>5+i&1;
 int e=(a[0]^b[0]^b[2]^b[4]^g^b[1]&(b[2]^b[3])^b[4]&(b[1]^b[3]^g))|(a[1]^b[0]^b[1]^b[3]^h^b[4]&(b[0]^h)^b[3]&(b[1]^g))|(a[1]^a[2]^b[0]^b[2]^b[3]^b[4]^h^b[0]&(b[4]^b[1]^g)^b[3]&(b[1]^b[4]))|(a[3]^b[0]^b[2]^b[3]^g^b[0]&b[4]^b[1]&(b[2]^g))|(a[4]^b[1]^b[3]^b[4]^h^b[0]&(b[1]^b[3]^h))|(h^b[2]&(b[0]^b[3]))|(g^b[1]&b[3]^b[4]&b[2]);
 int ok=h==(b[2]&(b[0]^b[3]))&&g==(b[1]&b[3]^b[2]&b[4]);for(int i=0;i<5;i++)ok&=b[i]==(a[i]^(!a[(i+1)%5]&a[(i+2)%5]));bad+=ok==e;}printf("two-hint equations: mismatches %d/4096\n",bad);
 u B[6]={0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000,~0u},hi=0,T=0;int m[26],n=0;for(int i=0;i<32;i++){int p=__builtin_popcount(i);if(p>2)hi|=1u<<i;if(p>1)m[n++]=i;}
 for(int i=0;i<5;i++)T|=1u<<(1<<(i+1)%5|1<<(i+3)%5|1<<(i+4)%5);u h=0;long ok=0;int best=0;
 for(u k=1;k<1u<<26;k++){h^=mo(1u<<m[__builtin_ctz(k)]);u v[6];for(int i=0;i<6;i++)v[i]=mo(h&B[i])&hi;u x=0,s=0;for(int j=1;j<64;j++){x^=v[__builtin_ctz(j)];if(!(x&~T)&&!(x&x-1))s|=x;}int c=__builtin_popcount(s);if(c>best)best=c;ok+=s==T;}
 printf("one hint: all 2^26 h mod affine, reach all five cubics %ld, best %d\n",ok,best);}
