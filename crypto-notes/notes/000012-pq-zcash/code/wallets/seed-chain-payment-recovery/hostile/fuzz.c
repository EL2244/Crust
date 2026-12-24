// random changes to device requests.  fuzz TRIES rqLEDGER_K.bin..
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int check(uint8_t*,uint8_t*,const uint8_t*,int,const uint8_t*,const uint8_t*,int,uint64_t); void setup(const uint8_t*,uint64_t,uint64_t,uint64_t);
int main(int c,char**v){uint8_t P[32];for(int i=0;i<32;i++)P[i]=i;setup(P,40000,19,24);
 for(int f=2;f<c;f++){FILE*h=fopen(v[f],"rb");static uint8_t b[400000];int n=fread(b,1,sizeof b,h)-64;fclose(h);int ledger=v[f][2]-'0',it=atoi(v[1])/(1+n/3000),ok=0,same=0;uint8_t*o=malloc(8192),*m=malloc(120000),t0[32];
  int r0=check(o,m,b+64,n,b,b+32,ledger,0);memcpy(t0,o,32);static int sp[400000];memset(sp,0,sizeof sp);
  for(int i=0;i<it;i++){int l=rand()%8?n:rand()%(n+40);uint8_t*q=calloc(l+1,1);memcpy(q,b+64,l<n?l:n);int k=1+(rand()%4==0)*(rand()%4),at=0;for(int j=0;j<k&&l;j++){at=rand()%l;q[at]=rand()%3?q[at]^1<<rand()%8:rand()%2?255:rand();}
   int r=check(o,m,q,l,b,b+32,ledger,0);if(!r){ok++;if(!memcmp(o,t0,32)&&memcmp(q,b+64,n)){same++;if(k==1)sp[at]=1;}}free(q);}
  printf("%s n %d base %d tries %d accepted %d same txid %d at",v[f],n,r0,it,ok,same);int z=0;for(int i=0;i<n&&z<14;i++)if(sp[i]&&!(i&&sp[i-1]))printf(" %d",i),z++;puts("");free(o);free(m);}}
