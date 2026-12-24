// test_anchor NAME : the rule on tops. No proof or Check without a match of the tops with the anchor's digest; false tops are refused; what the digest leaves out does not move the proof
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "prover.h"
static long rd(const char*b,const char*e,void*p,long n){char s[400]; snprintf(s,400,"%s.%s",b,e); FILE*f=fopen(s,"rb"); if(!f)perror(s),exit(2); n=fread(p,1,n,f); fclose(f); return n;}
int main(int c,char**a){if(c<2)return puts("test_anchor NAME"),2; uint64_t z[8]; pay_sizes(z); uint8_t*s=aligned_alloc(64,z[0]+63&-64),*y=malloc(z[0]),*w=aligned_alloc(64,z[1]+63&-64),*b=aligned_alloc(64,1<<21),st[448],ck[32]={1},fo[2048]; if(rd(a[1],"stm",y,z[0])!=z[0]||rd(a[1],"wit",w,z[1])!=z[1]||((int*)y)[1]<1||((int*)y)[2]<1||((int*)y)[2]>((int*)y)[1])return puts("not a release"),2; long n=rd(a[1],"form",fo,2048),l=(z[0]-688)/((int*)y)[1]; int e=((int*)y)[2],r=0; pay_init(y+48);
#define STM pay_stm(s,y+48,fo,n,y+528,y+688,e,16,2,4)
 STM; printf("without the anchor %d",pay_prove(s,w,ck,st,b,0)); printf("; with it %d",pay_anchor(y+240)||pay_prove(s,w,ck,st,b,0)); printf("; again, without %d",pay_prove(s,w,ck,st,b,0));
 for(int i=0;i<200;i++){uint8_t*f=y+688+l*(rand()%e),*p=f+rand()%(80+64*f[72]),x=1<<rand()%8; *p^=x; STM; r+=pay_anchor(y+240)&&pay_prove(s,w,ck,st,b,0)<0; *p^=x;} printf("; false tops refused %d of 200\n",r);
 uint8_t*d=aligned_alloc(64,1<<21),su[448]; STM; pay_anchor(y+240); pay_prove(s,w,ck,st,b,0); printf("Check with the anchor %d",pay_check(s,st,b)); STM; printf("; without %d",pay_check(s,st,b));
 for(int i=0;i<e;i++){uint8_t*f=y+688+l*i; long u=80+64*f[72]; memset(f+u,i+1,l-u);} STM; r=pay_anchor(y+240)||pay_prove(s,w,ck,su,d,0); printf("; unused room filled: same proof %d\n",!r&&!memcmp(b,d,z[2])&&!memcmp(st,su,7*59));}
