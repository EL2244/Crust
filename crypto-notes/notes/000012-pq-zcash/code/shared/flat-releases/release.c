// release NAME.. : proves each made-up payment (NAME.stm, .wit, .form) with the library of its set, and writes NAME.stm, .stub and .body. SET: 0 base, 1 W, 2 A
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "prover.h"
static long rw(const char*b,const char*e,void*p,long n,int w){char s[400]; sprintf(s,"%s.%s",b,e); FILE*f=fopen(s,w?"wb":"rb"); if(!f)exit(printf("no %s\n",s)); n=w?fwrite(p,1,n,f):fread(p,1,n,f); fclose(f); return n;}
int main(int c,char**a){uint64_t z[8]; pay_sizes(z); uint8_t*s=aligned_alloc(64,z[0]+63&-64),*y=malloc(z[0]),*w=aligned_alloc(64,z[1]+63&-64),*b=aligned_alloc(64,1<<21),st[448]={0},ck[32]={1},fo[2048]; int bad=0;
 for(int i=1;i<c;i++){rw(a[i],"stm",y,z[0],0); rw(a[i],"wit",w,z[1],0); long n=rw(a[i],"form",fo,2048,0); int e;
#if SET
  pay_init(y+48); e=pay_stm(s,y+48,fo,n,y+528,y+(SET>1?688:624),((int*)y)[2],16,2,4);
#else
  pay_init(); e=pay_stm(s,y+48,fo,n,y+528,y+592,((int*)y)[2],16,2,4);
#endif
#if SET>1
  e|=pay_anchor(s+240); // here the anchor's header is taken to hold the digest of these tops
#endif
  e=e||memcmp(s,y,176)||pay_prove(s,w,ck,st,b,0); bad+=e; rw(a[i],"stm",s,z[0],1); rw(a[i],"stub",st,448,1); rw(a[i],"body",b,z[2],1);} printf("%d proved, %d bad\n",c-1,bad); return !!bad;}
