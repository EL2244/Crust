// make_records tab dir out [max] : releases (.stm, .form, .stub, .body) > out = (Rec | body), out.in = (stm, u64 length, form to 2,048 B, stub to 448 B); -DPAY: compares with libpay
#ifdef PAY
#include "library_record.h"
#else
#include "common.h"
static long rd(const char*a,const char*e,void*o,long n){char s[400]; sprintf(s,"%s.%s",a,e); FILE*f=fopen(s,"rb"); if(!f)exit(printf("no %s\n",s)); n=fread(o,1,n,f); fclose(f); return n;}
#endif
#include "derive.h"
#include <glob.h>
int main(int c,char**v){if(rec_open(v[1]))return puts("table refused"); int K=64; while(!rec_params(K))K*=2; char s[400]; sprintf(s,"%s/*.body",v[2]); glob_t G; glob(s,0,0,&G); c=c>4&&atoi(v[4])<G.gl_pathc?atoi(v[4]):G.gl_pathc; char**a=G.gl_pathv; sprintf(s,"%s.in",v[3]); FILE*f=fopen(v[3],"wb"),*g=fopen(s,"wb"); long z=SH+64*K,w=z+2504; u8*b=(u8*)aligned_alloc(64,1<<21),*in=(u8*)calloc(w,c); int bad=0; Rec*r=(Rec*)b; memset(b,0,1<<21);
 R(i,c){u8*p=in+w*i; a[i][strlen(a[i])-5]=0; rd(a[i],"stm",p,z); long n=rd(a[i],"form",p+z+8,2048); memcpy(p+z,&n,8); rd(a[i],"stub",p+z+2056,STUB); int e=rec_make(p,p+z+8,n,p+z+2056,r)|rec_form(p,p+z+8,n)<<24; rd(a[i],"body",r+1,blen(r->beta)); if(i<200)e|=check(r,(u8*)(r+1))<<4; u32 ch[4]={0,16,2,4}; u8 ty[32]; memcpy(ch,p+z+18,4); e|=(rec_type(K,p+48,ch,ty)||memcmp(ty,p+176,32))<<25;
#ifdef PAY
  pay_init(p+48); static Rec q; alignas(64) static u8 st[1<<16]; memcpy(st,p,z); e|=pay_stm(st,p+48,p+z+8,n,p+528,p+SH,((int*)p)[2],16,2,4)<<22|!!memcmp(st,p,z)<<23; e|=rec0(st,p+z+2056,&q,r)<<16; e|=!!memcmp(q.x,r->x,(u8*)q.al-(u8*)q.x)<<20|!!memcmp(q.cm,r->cm,192)<<19; pay_params(st); e|=!!memcmp(st,rec_params(K),32)<<21;
#endif
  if(e)bad++,printf("%s %x\n",a[i],e); fwrite(b,stride(r->beta),1,f); fwrite(p,w,1,g);} printf("%d written, %d bad (Check on the first 200)\n",c,bad);}
