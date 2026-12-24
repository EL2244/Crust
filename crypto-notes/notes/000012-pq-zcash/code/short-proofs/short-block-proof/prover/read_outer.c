// The first step of the reader: the outer table, from the log of queries to G. Built in place of pinned_commit.c.
#include "pinned_commit.c"
#include "decode.h"
// the log: leaf and node queries, found by their answers
typedef struct{u8 d[PNB],node; const u8*in;}Q; static Q*lg; static long nq; enum{HS=1<<19}; static int hx[HS]; static u8*lv; int(*ro_skip)(u32); void(*ro_edit)(u32,u8*);
static void put(const u8*in,int node){Q*q=lg+nq; q->in=in;q->node=node; if(node)nodeh(in,q->d); else leafh(in,q->d); u32 h=*(u32*)q->d%HS; while(hx[h])h=(h+1)%HS; hx[h]=++nq;}
static const u8*get(const u8*d,int node){for(u32 h=*(u32*)d%HS;hx[h];h=(h+1)%HS){Q*q=lg+hx[h]-1; if(q->node==node&&!memcmp(q->d,d,PNB))return q->in;} return 0;}
static void hook(int w,void*b,void*c){if(w>=W_)return; u32 x0=*(u32*)c; for(int x=0;x<k_;x++){u8*p=(u8*)b+128*x,*o=lv+2048L*(x0+x)+128*w; int n=w<W_-1?64:8*ml; if(ro_edit&&!w)ro_edit(x0+x,p); memcpy(o,p,n); memcpy(o+n,p+64,n);}}
void ro_watch(){if(!lv)lv=big(2048L*NP),lg=malloc(sizeof(Q)*3*NP); pp_hook=hook;}
// after the proof: enter the prover's queries, in a scrambled order
void ro_log(){static u8 top[512*PNB]; pp_hook=0; nq=0; memset(hx,0,sizeof hx); for(u32 i=0;i<NP;i++){u32 x=i*40503u%NP; if(!ro_skip||!ro_skip(x))put(lv+2048L*x,0);} for(int l=0;l<16-sa;l++)for(long i=0;i<NP>>l;i+=2)put(nd(l,i),1);
 memcpy(top+(PNB<<sa),nd(16-sa,0),PNB<<sa); for(int i=(1<<sa)-1;i;i--)nodeh(top+2*PNB*i,top+PNB*i),put(top+2*PNB*i,1);}
static const u8*col[NP]; static void walk(const u8*d,int l,u32 x){const u8*p=get(d,l>0); if(!l)col[x]=p; else if(p)walk(p,l-1,2*x),walk(p+PNB,l-1,2*x+1);}
// after the verifier has run: T = the table of calls. Returns the number of columns that fit the pin, or -1
long ro_read(V*T){static u8 ok[NP]; memset(col,0,sizeof col); walk(RT,16,0); int R=(R_+7)/8; F**w=malloc(8*R),X[8],cl[128],iv[128]; static LM ci; long n=0; for(int i=0;i<R;i++)w[i]=malloc(16*NP); for(int i=0;i<128;i++)cl[i]=fm(TB_[i&15],X[i>>4]=uf(1<<(i>>4))); lm_inv(cl,iv); lm_make(&ci,iv);
 for(u32 x=0;x<NP;x++){ok[x]=0; if(!col[x])continue; V c[2*MW],z[2]; memset(c,0,sizeof c); for(int i=0;i<W_;i++){int m=i<W_-1?64:8*ml; memcpy(c+2*i,col[x]+128*i,m); memcpy(c+2*i+1,col[x]+128*i+m,m);}
  int f=1; for(int a=0;a<PS&&f;a++){V s3[3]={ZV,ZV,ZV}; for(int i=0;i<W_;i++){sev(ZP+2L*(a*W_+i)*rho,rho,x,z); PR(s3,z,c+2*i)} f=hs(s3)==bev(G_[a],kk+rho-1,x);} if(!f)continue; ok[x]=1; if(++n>=As+1)for(u32 y=x+1;y<NP;y++)col[y]=0;
  for(int i=0;i<R;i++){F s=F0; for(int m=0;m<8;m++){int p=8*i+m; s=fx(s,fm(X[m],bk(((u8*)(c+p/64*2))[p%64]|((u8*)(c+p/64*2+1))[p%64]<<8)));} w[i][x]=s;}}
 if(n<=As||rs_decode(NP,kk,ok,R,w,rho)<0)n=-1; else{memset(T,0,200L<<LJ); V*OI=T; for(int i=0;i<R;i++)for(int x=0;x<kk;x++){F s=lm_ap(&ci,w[i][x]); for(int h=0;h<2;h++){int j=slot(i/8,h,i%8,x>>LK),c=x&((1<<LK)-1); if(j>=0)for(int m=0;m<8;m++)((u8*)&LN_(j,c))[8*(c&7)+m]=((u8*)&s)[2*m+h];}}
  for(int b=0;b<NB_;b++)if(msk[b]==0xffff)for(int c=b<<LK;c<(b+1)<<LK;c++)((u64*)(T+c/8*25+16))[c&7]=0x22|(HR==24?0x1F00:0)|1ULL<<63;}
 for(int i=0;i<R;i++)free(w[i]); free(w); return n;}
