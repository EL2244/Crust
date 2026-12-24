// pw_big against pw_big_slow on random records
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "words.h"
void pw_big_slow(const Rec*,uint16_t*);
int main(){pw_init();static Rec r;static uint16_t A[96*4096],B[96*4096];int bad=0;for(int n=0;n<4;n++){for(size_t i=0;i<sizeof r;i++)((char*)&r)[i]=random();r.beta=n?15+n*4:21;r.M3=m3(r.beta);for(int q=0;q<64;q++)r.x[q]=q<TQ?1024*q+(random()&1023):0;memset(r.al+C_MM+1,0,16*(NJ-C_MM-1));memset(r.aw+NWD,0,2*(128-NWD));
 memset(A,0,sizeof A);memset(B,0,sizeof B);pw_big(&r,A);pw_big_slow(&r,B);for(int k=0;k<32;k++)memset(A+192*(64*k+TQ),0,384*(64-TQ));bad+=!!memcmp(A,B,sizeof A);}printf("pw_big differs %d of 4\n",bad);return !!bad;}
