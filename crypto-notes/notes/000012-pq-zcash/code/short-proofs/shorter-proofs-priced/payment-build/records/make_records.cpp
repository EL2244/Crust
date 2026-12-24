// make_records tab dir out [max] : releases on one chain (.stm, .form, .stub, .body) > out = (Rec | restored body), out.in = (head of stm, u64 length, form to 2,048 B, stub to 448 B), out.tops = the files' records; compares each record with libpay
#include "library_record.h"
#include "derive.h"
#include <glob.h>
int main(int c,char**v){if(rec_open(v[1]))return puts("table refused"); int K=64; while(!rec_params(K))K*=2; char s[400]; sprintf(s,"%s/*.body",v[2]); glob_t G; glob(s,0,0,&G); c=c>4&&atoi(v[4])<G.gl_pathc?atoi(v[4]):G.gl_pathc; char**a=G.gl_pathv; sprintf(s,"%s.in",v[3]); FILE*f=fopen(v[3],"wb"),*g=fopen(s,"wb"); long z=SH+8L*RL*K; u8*b=(u8*)aligned_alloc(64,1<<21),*p=(u8*)aligned_alloc(64,z+63&-64),*st=(u8*)aligned_alloc(64,z+63&-64),in[2504]={}; int bad=0; Rec*r=(Rec*)b; memset(b,0,1<<21); Tops*t=0;
 R(i,c){a[i][strlen(a[i])-5]=0; rd(a[i],"stm",p,z); long n=rd(a[i],"form",in+8,2048); memcpy(in,&n,8); rd(a[i],"stub",in+2056,STUB); u32 er=((u32*)p)[2]; if(!t){t=rec_tops(K,p+SH,er); sprintf(s,"%s.tops",v[3]); FILE*h=fopen(s,"wb"); fwrite(p+SH,8*RL,er,h); fclose(h);}
  int e=rec_make(p,t,in+8,n,in+2056,r)|rec_form(p,in+8,n)<<24; rd(a[i],"body",r+1,blen(r->beta)); restore(r,(u8*)(r+1)); if(i<200)e|=check(r,(u8*)(r+1))<<4; u32 ch[4]={0,16,2,4}; u8 ty[32]; memcpy(ch,in+18,4); e|=(rec_type(K,p+48,ch,ty)||memcmp(ty,p+176,32))<<25;
  pay_init(p+48); static Rec q; e|=pay_stm(st,p+48,in+8,n,p+528,p+SH,er,16,2,4)<<22|!!memcmp(st,p,z)<<23; e|=rec0(st,in+2056,&q,r)<<16; e|=!!memcmp(q.x,r->x,(u8*)q.M-(u8*)q.x)<<20; pay_params(st); e|=!!memcmp(st,rec_params(K),32)<<21;
  if(e)bad++,printf("%s %x\n",a[i],e); fwrite(b,stride(r->beta),1,f); fwrite(p,SH,1,g); fwrite(in,2504,1,g);} printf("%d written, %d bad (Check on the first 200)\n",c,bad); return bad!=0;}
