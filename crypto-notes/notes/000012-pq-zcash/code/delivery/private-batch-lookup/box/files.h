// epoch files (TurboSHAKE128, 4-ary) as box tables (F, Fr): rows of m 4^h leaves + siblings up to a cap; own BLAKE3 trees; router
#include "box.h"
typedef u64 v8 __attribute__((vector_size(64)));
static const u64 RC[12]={0x000000008000808BULL,0x800000000000008BULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x000000000000800AULL,0x800000008000000AULL,0x8000000080008081ULL,0x8000000000008080ULL,0x0000000080000001ULL,0x8000000080008008ULL};
#define RO(x,n) ((x)<<(n)|(x)>>(64-(n)))
static void kp(v8*a){static const int ro[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};for(int r=0;r<12;r++){v8 c[5],b[25];_Pragma("unroll") for(int x=0;x<5;x++)c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
  _Pragma("unroll") for(int x=0;x<5;x++){v8 d=c[(x+4)%5]^RO(c[(x+1)%5],1);_Pragma("unroll") for(int y=0;y<5;y++){v8 z=a[x+5*y]^d;b[y+5*((2*x+3*y)%5)]=ro[x+5*y]?RO(z,ro[x+5*y]):z;}}
  _Pragma("unroll") for(int i=0;i<25;i++)a[i]=b[i]^(~b[i/5*5+(i+1)%5]&b[i/5*5+(i+2)%5]);a[0]^=RC[r];}}
static u64 PID[4]={7,7,7,7};
static void hs(u8*o,const u8*in,int st,long n,const u64*key,u64 pos,u64 dom){for(long i=0;i<n;i+=8){v8 a[25]={0};for(int k=0;k<4;k++)a[k]+=key[k];for(int l=0;l<8;l++){const u8*p=in+(i+l<n?i+l:i)*st;for(int k=0;k<16;k++){u64 x;memcpy(&x,p+8*k,8);a[4+k][l]=x;}}a[20]+=pos|(dom^128)<<56;kp(a);
  for(int l=0;l<8&&i+l<n;l++)for(int k=0;k<4;k++){u64 x=a[k][l];memcpy(o+(i+l)*32+8*k,&x,8);}}}
typedef struct{long n,s,R,nc,w;int m,h,lam,hc,len,L,l;u8*cap;Tab*t;}File; // n words, s = n div 3; a row is m nodes of level h (w new words); cap at level hc
static int ring(long R,int G){int l=N;while(16L*l<R)l*=2;return G>=32?16:l;} static int wid(int len,int l){l=l<64?64:l;return(len+l-1)/l*l;}
static File shape(long n,int m,int h,int mc,int G){File f={n,n/3};f.m=m;f.h=f.hc=h;f.w=3L*m<<2*h;f.R=(f.s>>2*h)/m+1;while(f.s>>2*(f.lam+1))f.lam++;while((f.s>>2*f.hc)+1>mc)f.hc++;f.nc=(f.s>>2*f.hc)+1;int x=0;
 for(long i=0;i<f.R;i++){long a=i*m,b=a+m-1;int y=0;for(int l=h;l<f.hc;l++,a>>=2,b>>=2)y+=(a&3)+(~b&3);x=x>y?x:y;}f.len=32*(f.w+1+x);f.l=ring(f.R,G);f.L=wid(f.len,f.l);return f;}
IL void lev(const File*f,u8*o,const u8*x,int l,long a,long m){long e=(f->s>>2*l)+1-a;e=e<m?e:m;hs(o,x,l?128:96,e,PID,(l?5ULL:4ULL)<<48,0x2B);memset(o+32*e,0,32*(m-e));} // nodes a.. of level l
static void sub(const File*f,long i,const u8*x,u8*o){static __thread u8*b;if(!b)b=al(32<<16);long m=f->w/3,a=i*m;for(int l=0;l<=f->h;l++,a>>=2,m>>=2)lev(f,b,l?b:x,l,a,m);memcpy(o,b,32*f->m);}
static int fchk(const File*f,long i,const u8*x){int ok=1;const u8*e=x+f->L;for(long k=0;k<=f->w;k++)if(i*f->w+k>3*f->s+3)for(int b=0;b<32;b++)ok&=x[32*k+b]==255; // every byte is hashed or constant
 u8 q[512],d[256];sub(f,i,x,d);x+=32*f->w+32;long a=i*f->m,b=a+f->m-1;
 for(int l=f->h;l<f->hc;l++){int p=32*(a&3),c=32*(b-a+1),r=32*(~b&3);memcpy(q,x,p);memcpy(q+p,d,c);memcpy(q+p+c,x+p,r);for(long k=b+1;k<=(b|3);k++)if(k>f->s>>2*l)for(int y=0;y<32;y++)ok&=!x[p+32*(k-b-1)+y];x+=p+r;a>>=2;b>>=2;lev(f,d,q,l+1,a,b-a+1);}
 for(;x<e;x++)ok&=!*x;return ok&!memcmp(d,f->cap+32*a,32*((b<f->nc?b+1:f->nc)-a));}
static void record(const File*f,const u64*prev,u64 ep,u8*o){u8*b=calloc(32*f->nc+256,1);memcpy(b,f->cap,32*f->nc);for(int l=f->hc;l<f->lam;l++){long e=(f->s>>2*l+2)+1;hs(b,b,128,e,PID,5ULL<<48,0x2B);memset(b+32*e,0,128);}hs(o,b,0,1,prev,ep|ep<<24,0x2C);free(b);}
IL int cmp(const u8*a,const u8*b){for(int i=31;i>=0;i--)if(a[i]!=b[i])return a[i]<b[i]?-1:1;return 0;}
#if VL==8
static struct{File*f;u8*n;}FJ;static void fj(void*x,int c){File*f=FJ.f;for(long i=c*256L;i<c*256L+256&&i<f->R;i++)sub(f,i,f->t->T+i*f->L,FJ.n+32*i*f->m);}
static void fput(File*f,long k,const u8*z){long m=f->w,i=k/m;if(i<f->R)memcpy(f->t->T+i*f->L+k%m*32,z,32);if(i&&k%m==0)memcpy(f->t->T+(i-1)*f->L+32*m,z,32);} // word z_k
static void fseal(File*f,int th){u8 o[32];memset(o,0,32);fput(f,0,o);memset(o,255,32);for(long k=f->n+1;k<=f->R*f->w;k++)fput(f,k,o);u8*n=calloc(32*f->R*f->m+512,1);FJ.f=f;FJ.n=n;pfor(th,(f->R+255)/256,fj,0);int*y=calloc(f->R,4);
 for(long i=0;i<f->R;i++)memset(f->t->T+i*f->L+32*f->w+32,0,f->L-32*f->w-32);
 for(int l=f->h;l<f->hc;l++){for(long i=0;i<f->R;i++){u8*x=f->t->T+i*f->L+32*f->w+32+y[i];long a=i*f->m>>2*(l-f->h),b=i*f->m+f->m-1>>2*(l-f->h);int p=32*(a&3),r=32*(~b&3);memcpy(x,n+32*a-p,p);memcpy(x+p,n+32*b+32,r);y[i]+=p+r;}lev(f,n,n,l+1,0,(f->s>>2*l+2)+12);}
 free(y);f->cap=n;} // rows are still raw: flip()
static void flj(void*x,int c){Tab*t=x;u8*b=malloc(t->L);for(size_t i=c*256L;i<c*256L+256&&i<t->R;i++)memcpy(b,t->T+i*t->L,t->L),tput(t,i,b);(free)(b);}static void flip(Tab*t,int th){pfor(th,(t->R+255)/256,flj,t);}
#endif
// keyed BLAKE3, any length
#define R3(x,n) ((x)>>(n)|(x)<<32-(n))
#define G3_(a,b,c,d,x,y) v[a]+=v[b]+m[x];v[d]=R3(v[d]^v[a],16);v[c]+=v[d];v[b]=R3(v[b]^v[c],12);v[a]+=v[b]+m[y];v[d]=R3(v[d]^v[a],8);v[c]+=v[d];v[b]=R3(v[b]^v[c],7);
static void b3c(u32*o,const u32*cv,const u8*x,u32 len,u32 ct,u32 fl){static const int P[16]={2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};u32 m[16]={0},t[16],v[16]={[8]=0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,ct,0,len,fl};memcpy(m,x,len);memcpy(v,cv,32);
 _Pragma("unroll") for(int r=0;r<7;r++){G3_(0,4,8,12,0,1)G3_(1,5,9,13,2,3)G3_(2,6,10,14,4,5)G3_(3,7,11,15,6,7)G3_(0,5,10,15,8,9)G3_(1,6,11,12,10,11)G3_(2,7,8,13,12,13)G3_(3,4,9,14,14,15)_Pragma("unroll") for(int i=0;i<16;i++)t[i]=m[P[i]];memcpy(m,t,64);}for(int i=0;i<8;i++)o[i]=v[i]^v[i+8];}
static void b3r(u32*o,const u32*k,const u8*x,long n,u32 c,int rt){if(n>1024){long h=1024;while(2*h<n)h*=2;u32 y[16];b3r(y,k,x,h,c,0);b3r(y+8,k,x+h,n-h,c+h/1024,0);b3c(o,k,(u8*)y,64,0,20|rt);return;}u32 v[8];memcpy(v,k,32);for(long i=0;!i||i<n;i+=64)b3c(v,v,x+i,n-i<64?n-i:64,c,16|!i|(n-i<=64?2|rt:0));memcpy(o,v,32);}
static void hk(u8*o,u32 view,u32 lv,const u8*x,long n){u32 k[8]={view,lv},y[8];b3r(y,k,x,n,0,8);memcpy(o,y,32);}
typedef struct{long R,nc;int w,d,L,view;u8*cap;}Own; // R rows of w bytes + d path nodes; absent nodes are 0
static Own own(long R,int w,int lc,int l,int view){Own o={R,0,w};while(R-1>>o.d>>lc)o.d++;o.nc=(R-1>>o.d)+1;o.L=wid(w+32*o.d,l);o.view=view;return o;}
static void oseal(Own*o,u8*T){u8*n=calloc(o->R+2,32);for(long i=0;i<o->R;i++)hk(n+32*i,o->view,0,T+i*o->L,o->w),memset(T+i*o->L+o->w,0,o->L-o->w);for(int l=0;l<o->d;l++){long e=(o->R-1>>l+1)+1;for(long i=0;i<o->R;i++)memcpy(T+i*o->L+o->w+32*l,n+32*(i>>l^1),32);for(long i=0;i<e;i++)hk(n+32*i,o->view,l+1,n+64*i,64);memset(n+32*e,0,32);}o->cap=n;}
static int ochk(const Own*o,long i,const u8*x){u8 q[96];int ok=1;hk(q+32,o->view,0,x,o->w);for(int l=0;l<o->d;l++,i>>=1){memcpy(q+64*(~i&1),x+o->w+32*l,32);hk(q+32,o->view,l+1,q+32*(~i&1),64);}for(int b=o->w+32*o->d;b<o->L;b++)ok&=!x[b];return ok&!memcmp(q+32,o->cap+32*i,32);}
// router Fr, a small table read privately to find a word's row, for loads at which the prefixes are too long to send whole: 6-byte prefixes of the rows' first words, s a row; clear: 3-byte tops (6 bytes if the entry before has that top), first words whose prefix repeats
typedef struct{long R,s,nt,nx,nw;u32*p;u64*xp;u8*ww;}Top;
IL u64 p6(const u8*z){u64 x=0;memcpy(&x,z,6);return x;}
static long route(const Top*t,const u8*g){long r=0;u64 p=p6(g+26);for(long i=1;i<t->nt;i++)r+=t->p[i]<=p>>24;for(long i=0;i<t->nx;i++)r-=t->xp[i]>>24==p>>24&&p<t->xp[i];return r;}
static int rows(const Top*t,long i,const u8*x,const u8*g,u32*o){u64 p=p6(g+26);long r=i*t->s-1,e=0;for(long k=0;k<t->s&&i*t->s+k<t->R;k++)r+=p6(x+6*k)<=p,e|=p6(x+6*k)==p;for(long k=0;k<t->nw;k++)if(p6(t->ww+32*k+26)==p)e=0,r-=cmp(g,t->ww+32*k)<0;o[0]=r;o[1]=r-1;return 1+(e&&r);}
static long inrow(const File*f,const u8*x,const u8*g){long c=-1;for(int k=0;k<=f->w;k++)c+=cmp(x+32*k,g)<=0;return c;} // place of the greatest word <= g
