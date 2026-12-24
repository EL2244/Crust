// close.cpp: name sets, the close of an era (sort, file, zid's file chain) in steps, zid's leaf chain. GCC vectors only
#include <algorithm>
#include <vector>
#include <cstdlib>
#include <sys/mman.h>
#include <sys/random.h>
#define GBP "pq logged G "
#include "blake_calls.h"
#define EX extern "C" __attribute__((visibility("default")))
#define U _Pragma("GCC unroll 25")
struct N{u64 w[4]; bool operator<(const N&b)const{for(int i=3;i;i--)if(w[i]!=b.w[i])return w[i]<b.w[i]; return *w<*b.w;}}; struct H{u64 w[8];};
template<class T>T*big(u64 n){void*p=mmap(0,n*sizeof(T)+64,3,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0); if(p==MAP_FAILED)abort(); madvise(p,n*sizeof(T),MADV_HUGEPAGE); return (T*)p;} template<class T>void rel(T*p,u64 n){munmap(p,n*sizeof(T)+64);}
// names in order of filing, and 256 indexes on a local key (no verdict reads it) that double at staggered loads, so no block waits on a whole rehash; undo pops the newest
static u32*tb(u32 m){return m>>18?big<u32>(m):(u32*)calloc(4,m);} static void tf(u32*p,u32 m){if(m>>18)rel(p,m); else free(p);}
struct S{N*a; u64 n,c,k[4]; struct{u32*x,n,b;}t[256]; u64 hs(const N&y){return y.w[0]*k[0]+y.w[1]*k[1]+y.w[2]*k[2]+y.w[3]*k[3]+(y.w[0]>>32)*k[1]+(y.w[1]>>32)*k[2]+(y.w[2]>>32)*k[3]+(y.w[3]>>32)*k[0];} u32*at(u64 h){return t[h>>56].x+(h<<8>>64-t[h>>56].b);}
 u32*find(const N&y){u64 h=hs(y); auto&u=t[h>>56]; for(u32 i=at(h)-u.x;;i=i+1&(1u<<u.b)-1)if(!u.x[i]||!memcmp(a+u.x[i]-1,&y,32))return u.x+i;}
 void add(const N&y){u32*p=find(y); if(*p)return; if(n==c)a=(N*)mremap(a,32*c+64,64*c+64,MREMAP_MAYMOVE),c*=2,madvise(a,32*c,MADV_HUGEPAGE); if(a==MAP_FAILED)abort(); a[n]=y; *p=++n; int j=hs(y)>>56; auto&u=t[j]; if(730L*++u.n>>u.b<256+j)return; u32*o=u.x,m=1u<<u.b++; u.x=tb(2*m); for(u32 i=0;i<m;i++){if(i+32<m)__builtin_prefetch(a+o[i+32]-1); if(o[i])*find(a[o[i]-1])=o[i];} tf(o,m);}
 void pop(){auto&u=t[hs(a[--n])>>56]; u32 m=(1u<<u.b)-1,i=find(a[n])-u.x; u.n--; for(u32 j=i;u.x[j=j+1&m];)if((j-(at(hs(a[u.x[j]-1]))-u.x)&m)>=(j-i&m))u.x[i]=u.x[j],i=j; u.x[i]=0;}};
EX u64 ns_add(S*s,const N*y,u64 n){u64 o=s->n; for(u64 i=0;i<n;i++){if(i+16<n)__builtin_prefetch(s->at(s->hs(y[i+16]))); s->add(y[i]);} return s->n-o;}
EX S*ns_new(S*o){S*s=new S(); getrandom(s->k,32,0); for(u64&k:s->k)k|=1; s->a=big<N>(s->c=64); for(auto&u:s->t)u.x=tb(8),u.b=3; if(o)ns_add(s,o->a,o->n); return s;}
EX void ns_free(S*s){rel(s->a,s->c); for(auto&u:s->t)tf(u.x,1<<u.b); delete s;} EX u64 ns_len(S*s){return s->n;} EX int ns_has(S*s,const N*y){return !!*s->find(*y);}
EX u64 ns_any(S*s,const N*y,u64 n){u64 r=0; for(u64 i=0;i<n;i++){if(i+16<n)__builtin_prefetch(s->at(s->hs(y[i+16]))); r+=!!*s->find(y[i]);} return r;} EX void ns_pop(S*s,u64 n){while(n--)s->pop();}
static const u64 RC[12]={0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL}; static const int RHO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
// n calls of h on 128 B at p + i st (words), GBW at a time; reads and writes whole groups
static void hs(const u64*p,u64 st,u64 n,u64 w,H*o){for(u64 i=0;i<n;i+=GBW){GBV A[25]={},C[5],B[25]; for(int j=0;j<GBW;j++)U for(int k=0;k<16;k++)A[k][j]=p[(i+j)*st+k]; A[16]+=w|(u64)0x9F<<56;
 for(int r=0;r<12;r++){U for(int x=0;x<5;x++)C[x]=A[x]^A[x+5]^A[x+10]^A[x+15]^A[x+20]; U for(int x=0;x<5;x++){GBV D=C[(x+4)%5]^(C[(x+1)%5]<<1|C[(x+1)%5]>>63); U for(int y=0;y<5;y++){GBV t=A[x+5*y]^D; int q=RHO[x+5*y]; B[y+5*((2*x+3*y)%5)]=q?t<<q|t>>64-q:t;}} U for(int k=0;k<25;k++)A[k]=B[k]^(~B[k/5*5+(k+1)%5]&B[k/5*5+(k+2)%5]); A[0]^=RC[r];}
 for(int j=0;j<GBW;j++)U for(int k=0;k<8;k++)o[i+j].w[k]=A[k][j];}}
static void z1(const char*r,u64 pl,u8*w,const void*d,int n){u8 b[112]; u64 m[16],y[8]; memcpy(b,&pl,8); memcpy(b+8,w,40); memcpy(b+48,d,n); b2in(2,r,b,48+n,m); b2c(m,y); memcpy(w,y,40);}
// the same call on 64 B of fields, role block kept: place | link | fields = 32 + 80 B
struct Z{u64 m[16]; Z(const char*r){b2in(2,r,0,0,m); *m=2|256|32<<16;} void go(u64 pl,u64*w,const u64*d){u64 q[16],y[8]; m[6]=pl; memcpy(m+7,w,24); b2c(m,y); *q=2|512; memcpy(q+1,y,40); memcpy(q+6,w+3,16); memcpy(q+8,d,64); b2c(q,y); memcpy(w,y,40);}};
EX void zl(u64*w,u64 t,const u64*lv,u64 n){Z z("c.zl"); for(u64 i=0;i<n;i++)z.go(t<<15|i,w,lv+8*i);}
enum{CH=10,FL=19,BK=16}; static const u64 TL=24ULL<<51,TN=25ULL<<51;
struct J{S*s; u64 f,n,i=0,c[(1<<BK)+1]={},w[5],nl=0,zi=0,k=1; int ph=0,q; u32*p; std::vector<N>t; std::vector<u64>sp; N b[(3<<CH)+40]={},h[2]; H l[(1<<CH)+16],e[FL+9],st[FL][18]; std::vector<H>top; Z z{"c.zf"};
 void up(H x,int d,u64 j){for(;d<FL;d++,j>>=1){st[d][j&1]=x; if(~j&1)return; hs(st[d]->w,16,1,TN|d+1,l); x=*l;} top.push_back(x);}
 void chunk(u64 m){hs(b->w,12,m,TL,l); for(int d=0;d<CH;d++){l[m]=e[d]; m=m+1>>1; hs(l->w,16,m,TN|d+1,l);} up(*l,CH,nl++); *b=b[3<<CH]; k=1;}
 void put(const N&y){b[k++]=y; if(k>3<<CH)chunk(1<<CH); if(q){h[zi&1]=y; if(zi++&1)z.go(f<<32|zi-2,w,h->w);}}};
EX J*cj_new(S*s,u64 f,const u8*w){J*j=new J; j->s=s; j->f=f; j->n=s->n; j->p=big<u32>(s->n); if(j->q=!!w)memcpy(j->w,w,40),z1("c.zn",f,(u8*)j->w,&j->n,8); H t[18]; memset(t,255,128); hs(t->w,0,1,TL,j->e); for(int d=0;d<FL;d++)*t=t[1]=j->e[d],hs(t->w,0,1,TN|d+1,j->e+d+1); return j;}
EX void cj_free(J*j){rel(j->p,j->n); delete j;}
// about u more names' worth of work (16 units a name: count 1, place 3, sort and hash 12); 1 when done. Ground prefixes: buckets are cut again at a sample's quantiles of the top 64 bits (local coins; the result does not read them)
EX int cj_step(J*j,u64 u){N*a=j->s->a; long g=u>>58?1L<<62:16*u; for(;j->ph<2&&g>0;){int e=j->sp.size(); for(;j->i<j->n&&g>0;j->i++,g-=1+2*(j->ph|!!e)){u64 y=a[j->i].w[3],d=y>>64-BK; if(e){d=0; for(int b=BK;b--;)d|=(u64)(j->sp[d|1<<b]<=y)<<b;} if(j->ph)j->p[j->c[d]++]=j->i; else j->c[d+1]++,j->p[j->i]=0;} if(j->i<j->n)return 0;
  if(!j->ph&&!e&&*std::max_element(j->c,j->c+(1<<BK)+1)>4096+(j->n>>13)){u64 x=*j->s->k; j->t.resize(4<<BK); for(N&v:j->t)v=a[(unsigned __int128)(x=x*6364136223846793005+j->s->k[1])*j->n>>64]; std::sort(j->t.begin(),j->t.end()); for(int d=0;d<1<<BK;d++)j->sp.push_back(j->t[4*d].w[3]); memset(j->c,0,sizeof j->c); j->i=0; continue;} if(!j->ph++)for(int d=0;d<1<<BK;d++)j->c[d+1]+=j->c[d]; j->i=0;}
 for(;j->ph==2&&g>0;){u64 x=j->i?j->c[j->i-1]:0,y=j->c[j->i]; j->t.resize(y-x); for(u64 i=x;i<y;i++){if(i+16<j->n)__builtin_prefetch(a+j->p[i+16]); j->t[i-x]=a[j->p[i]];} std::sort(j->t.begin(),j->t.end()); for(N&v:j->t)j->put(v); g-=(j->sp.size()?9:12)*(y-x); if(++j->i>>BK)j->ph=3;}
 if(j->ph==3){memset(j->b+j->k,255,96); j->chunk((j->k-1)/3+1); u64 m=j->nl; for(int d=CH;d<FL;d++,m=m+1>>1)if(m&1)j->up(j->e[d],d,m); if(j->q&&j->zi&1)z1("c.zf",j->f<<32|j->zi-1,(u8*)j->w,j->h,32); j->ph=4;} return j->ph>3;}
EX int cj_out(J*j,u8*tops,u8*w){memcpy(tops,j->top.data(),64*j->top.size()); memcpy(w,j->w,40); return j->top.size();}
