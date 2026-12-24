// make_records tab dir out [max] : releases (.stm, .form, .stub, .body) > out = (Rec | body), out.in = (stm, u64 length, form to 2,048 B, stub to 320 B); compares each record with libpay
#include "library_record.h"
#include "derive.h"
#include <glob.h>
int main(int c,char**v){if(rec_open(v[1]))return puts("table refused"); int K=64; while(!rec_params(K))K*=2; char s[400]; sprintf(s,"%s/*.body",v[2]); glob_t G; glob(s,0,0,&G); c=c>4&&atoi(v[4])<G.gl_pathc?atoi(v[4]):G.gl_pathc; char**a=G.gl_pathv; sprintf(s,"%s.in",v[3]); FILE*f=fopen(v[3],"wb"),*g=fopen(s,"wb"); long z=592+64*K,w=z+2376; u8*b=(u8*)aligned_alloc(64,1<<21),*in=(u8*)calloc(w,c); int bad=0; Rec*r=(Rec*)b; memset(b,0,1<<21);
 R(i,c){u8*p=in+w*i; a[i][strlen(a[i])-5]=0; rd(a[i],"stm",p,z); long n=rd(a[i],"form",p+z+8,2048); memcpy(p+z,&n,8); rd(a[i],"stub",p+z+2056,312); int e=rec_make(p,p+z+8,n,p+z+2056,r)|rec_form(p,p+z+8,n)<<24; rd(a[i],"body",r+1,blen(r->beta)); if(i<200)e|=check(r,(u8*)(r+1))<<5;
  pay_init(); static Rec q; alignas(64) static u8 st[1<<16]; memcpy(st,p,z); e|=rec0(st,p+z+2056,&q)<<16; e|=!!memcmp(q.x,r->x,(u8*)q.alpha-(u8*)q.x)<<20; pay_params(st); e|=!!memcmp(st,rec_params(K),32)<<21;
  if(e)bad++,printf("%s %x\n",a[i],e); fwrite(b,stride(r->beta),1,f); fwrite(p,w,1,g);} printf("%d written, %d bad (Check on the first 200)\n",c,bad);}
