// largest row, all bodies under 2^21 bytes: thin exact; fat exact to c = 128, above that an upper bound (chunk bytes + siblings are submodular: thin part + (d, fat part, chunk 0) - chunk 0).
#include "lists.c"
static u8 room[1<<16]; // prove only counts bytes without a tree
static int ms(u32*s,int k,u32 mw){u32 nc=(mw+7)/8;int z=0;for(int i=0;i<k;i++)z+=s[i]==nc-1?32*(mw-8*s[i]):256;return z+(prove(0,s,k,clg(nc),nc,room)-room);}
int main(){int M[2][2][11]={0};for(int c=1;c<1024;c++){int l=clg(c),tb=1+(c+7)/8,pl[1024];for(u32 r=0;r<c;r++){u32 x=r;pl[r]=prove(0,&x,1,l,c,room)-room;}
  for(int f=0;f<=c&&64+288*c+32*mwords(c,f)<=1<<21;f++){u32 mw=mwords(c,f),s[20];int t[2]={0,0},e=0;for(int r=0;r<c;r++){int z=ms(s,chunks(c,f,r,0,0,s),mw);for(int T=0;T<2;T++)if(z+(2+T)*pl[r]>t[T])t[T]=z+(2+T)*pl[r];
     if(c<=128)for(int b=f-(c-r)>0?f-(c-r):0;b<=r&&b<f;b++){z=ms(s,chunks(c,f,r,b,1,s),mw);for(int T=0;T<2;T++)if(z+(2+T)*pl[r]>M[T][1][l])M[T][1][l]=z+(2+T)*pl[r];}}
   if(c>128)for(int b=0;b<f;b++){int k=1;s[0]=0;u32 g[2][2]={{tb+16*c+8*b,8},{tb+87*c+8*f+23+1671*b,1671}};for(int i=0;i<2;i++)for(u32 x=g[i][0]>>8;x<=(g[i][0]+g[i][1]-1)>>8;x++)if(s[k-1]<x)s[k++]=x;int z=ms(s,k,mw);s[0]=0;z-=ms(s,1,mw);if(z>e)e=z;}
   for(int T=0;T<2;T++){if(f<c&&t[T]>M[T][0][l])M[T][0][l]=t[T];if(c>128&&f&&t[T]+e>M[T][1][l])M[T][1][l]=t[T]+e;}}}
 for(int T=0;T<2;T++)for(int y=0;y<2;y++){printf("ledger %d %s, bytes (slots) by ceil lg c:",2-T,y?"fat":"thin");for(int l=0;l<11;l++){int z=M[T][y][l]+(T?744:1480);printf(" %d (%d)",z,(z+RW-1)/RW);}puts("");}}
