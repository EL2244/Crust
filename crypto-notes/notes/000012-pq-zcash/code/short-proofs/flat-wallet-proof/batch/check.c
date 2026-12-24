// check.c: d file (digest) | f format.kf (format digest) | v format.kf program proof [flips]
#include "interface.h"
#include "blake3.h"
#include "programs.h"
#include "formats.h"
void*gk_px(const Pg*),tabck(const Pg*,Pg**); long gk_run(const Pg*,const u8*,F*,F*,long,F*,long);
#define R(i,n) for(long i=0;i<(long)(n);i++)
static Fm f; static Pg*VP; static F*vw,er[128];
static void*rd(const char*n,long*z){FILE*g=fopen(n,"rb"); if(!g){printf("no %s\n",n);exit(3);} fseek(g,0,2); *z=ftell(g); rewind(g); void*p=aligned_alloc(64,*z+(1<<16)&-64); fread(p,1,*z,g); fclose(g); return p;}
static long chk(const u8*p){return gk_run(VP,p,vw,vw+VP->nword,-1,er,-1);}
static void pin(const char*n){VP=pg_load(n); tabck(VP,f.low); if(memcmp(VP->pad+4,f.fd,32)){puts("program is for another format");exit(6);} gk_px(VP); vw=big(16L*(VP->nword+VP->nform)); ty_walk(VP,f.low); ty_recount(); if(*VP->ty->z){puts("type: deleted check");exit(10);} if(!reg("check",VP->dg,0)){puts("verifier program is not pinned");exit(4);}}
static u64 rs=88172645463325252ULL; static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x2545F4914F6CDD1DULL;}
static int hex(const u8*d){R(i,32)printf("%02x",d[i]); puts(""); return 0;}
int main(int c,char**v){long n; f_init(); if(*v[1]=='d'){u8 d[32],*p=rd(v[2],&n); b3(d,32,p,n); return hex(d);} fm_load(&f,v[2]); if(*v[1]=='f')return hex((u8*)f.fd); tb_init(); R(i,TMAX)if(f.low[i])tb_prog(i,f.low[i]);
 pin(v[3]); u8*p=rd(v[4],&n); if(n!=VP->nin){printf("length %ld, want %d\n",n,VP->nin);return 1;} long r=chk(p); printf("check: false rows %ld\n",r);
 if(c>5){int k=0; R(i,atoi(v[5])){long j=rn()%n; u8 m=1<<rn()%8; p[j]^=m; k+=!chk(p); p[j]^=m;} printf("flips accepted %d/%s\n",k,v[5]);} return r>0;}
