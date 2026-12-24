/* Reads the vectors of the reference code and compares replies and exports byte for byte; a repeated request must be refused. */
#include "signer.c"
#include <stdio.h>
static char a[400],b[400],c[10000],d[13000];static uint8_t u[7000],v[7000],q[200];
static int un(uint8_t*o,const char*s){int n=0;while(sscanf(s+2*n,"%2hhx",o+n)==1)n++;return n;}
int main(void){int set,t,n=0,ok=0,ne=0,oe=0,rp=0;
 while(scanf("%d %s %s %d %s %s",&set,a,b,&t,c,d)==6)if(set==SET){un(u,a);dev_press(u);un(q,b);int m=un(u,c);n++;ok+=dev_sign(v,q)==m&&!memcmp(u,v,m);rp+=!dev_sign(v,q);
  if(*d!='-'){m=un(u,d);ne++;oe+=dev_export(v)==m&&!memcmp(u,v,m);}}
 printf("set %d AFL %d WB %d ROW %d SR %d PASSES %d ACHK %d: replies %d/%d, exports %d/%d, repeats refused %d/%d\n",SET,AFL,WB,ROW,SR,PASSES,ACHK,ok,n,oe,ne,rp,n);}
