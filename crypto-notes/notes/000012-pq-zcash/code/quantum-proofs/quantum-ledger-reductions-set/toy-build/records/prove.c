// prove dir out part parts copies : proves the (stm, wit, ck) of dir, each with 'copies' coin strings; writes out/c_NAME.{stm,form,stub,body}
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <glob.h>
#include "prover.h"
static long rw(const char*b,const char*e,void*p,long n,int w){char s[400];sprintf(s,"%s.%s",b,e);FILE*f=fopen(s,w?"wb":"rb");if(!f)exit(2);n=w?fwrite(p,1,n,f):fread(p,1,n,f);fclose(f);return n;}
int main(int c,char**a){uint64_t z[8];pay_sizes(z);uint8_t*s=aligned_alloc(64,1<<16),*w=aligned_alloc(64,z[1]+64&-64),*b=aligned_alloc(64,1<<20),st[448],ck[32],fo[1<<14];char p[400],q[400];sprintf(p,"%s/*.stm",a[1]);glob_t g;glob(p,0,0,&g);int bad=0;
 for(int i=atoi(a[3]);i<g.gl_pathc;i+=atoi(a[4])){strcpy(p,g.gl_pathv[i]);p[strlen(p)-4]=0;rw(p,"stm",s,z[0],0);rw(p,"wit",w,z[1],0);rw(p,"ck",ck,32,0);long n=rw(p,"form",fo,1<<14,0);static uint8_t y[1<<16];memcpy(y,s,z[0]);pay_init(y+48);if(pay_stm(s,y+48,fo,n,y+528,y+624,((int*)y)[2],16,2,4)||memcmp(s,y,176)){bad+=1000;continue;}for(int k=0;k<atoi(a[5]);k++){ck[0]^=k;bad+=!!pay_prove(s,w,ck,st,b,0);ck[0]^=k;sprintf(q,"%s/%d_%s",a[2],k,strrchr(p,'/')+1);rw(q,"stm",s,z[0],1);rw(q,"form",fo,n,1);rw(q,"stub",st,7*WD,1);rw(q,"body",b,z[2],1);}}printf("bad %d\n",bad);}
