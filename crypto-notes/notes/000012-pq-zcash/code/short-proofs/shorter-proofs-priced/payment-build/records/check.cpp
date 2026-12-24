// check file [slow] : native Check + Tie of each (Rec | body); prints the mask of failed tests
#include "common.h"
int main(int c,char**a){FILE*f=c>1?fopen(a[1],"rb"):0; if(!f)return puts("check file [slow]"),2; pw_init(); u8*b=(u8*)aligned_alloc(64,1<<21); int n=0,bad=0; for(;fread(b,sizeof(Rec),1,f);n++){Rec*r=(Rec*)b; if(r->beta<1||r->beta>31||!fread(r+1,stride(r->beta)-sizeof*r,1,f))return 2; int e=check(r,(u8*)(r+1),c>2); if(e)bad++,printf("%d: %x\n",n,e);} printf("%d checked, %d refused\n",n,bad); return bad||!n;}
