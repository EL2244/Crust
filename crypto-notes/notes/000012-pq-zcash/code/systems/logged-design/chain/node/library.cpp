// library.cpp: libnd
#include "node.h"
#include <pthread.h>
#include <unistd.h>
#include <sys/wait.h>
#include <string>
#include <poll.h>
#include <signal.h>
#include <malloc.h>
#include <sys/socket.h>
#pragma GCC visibility push(default)
#include "api.h"
#pragma GCC visibility pop
static LF LF0[4],LF1[4]; static LT*LE_; static u32 TM[11]={32768,512,4096}; static u8 N0_[32][32]; static Body*PB_[32][6]; static int NS_,KS_[4]; int j_bad,j_any,j_pool,j_keep=40,j_ns=6; enum{BM_=1<<18};
struct alignas(64) LH:LRec{alignas(64) u8 hd[1024]; void*tab;}; static const void*st_(const void*s){return s?memcpy(*(void**)((u8*)s+1024),s,LE_->s.hds):0;}
template<int I> void wrap(){LF1[I].check=[](const void*s,const u8*a,const u8*b){return LF0[I].check(st_(s),a,b);}; LF1[I].nv=[](const void*s,const u8*a,LW*w,const NV*n,int e,void*o){return LF0[I].nv(st_(s),a,w,n,e,o);};}
struct Sp_{const u8*p; size_t n; const u8*a; size_t na;};
static int open_(const Rec*r,const Sp_&b,int k,Body**o){Ty*y=r->ty; Body*&x=PB_[y->id][k]; *o=0; if(y==VO)return 0; if(!b.p)return -1; if(y->cls==2){LT*l=(LT*)y; if(!x)x=l->alloc(); static u8*z=(u8*)big(1<<21); size_t na=l->ex_?((QT*)l)->z.len-112:0; if(b.n>l->s.BSZ||b.na!=na||na&&!b.a)return -1; memcpy(z,b.p,b.n); memcpy(z+b.n,b.a,na); if(!l->unwire((LRec*)r,(LBody*)x,z,b.n+na))return -1;}else{if(!x)x=((NT*)y)->alloc(); if(bio<2>(*(NT*)y,(NRec*)r,(NBody*)x,0)!=b.n)return -1; bio<1>(*(NT*)y,(NRec*)r,(NBody*)x,(u8*)b.p);} *o=x; return y->check(r,x);}
void nd_steps(const u32*k,int n){if(VO||n<1||n>4)abort(); memcpy(KS_,k,4*(NS_=n));}
void nd_timing(u32 E,u32 lag,u32 life){TM[0]=E;TM[1]=lag;TM[2]=life;}
void nd_init(const u8*pid,u32*no,u8*gb,u32*caps){if(!VO){Dl_info d; u8 hm[2][144]; dladdr((void*)nd_init,&d); std::string p=d.dli_fname; size_t a=p.rfind("libnd"),z=p.rfind('_')+1; p.replace(a,5,"libaq"); static AF aq=*(AF*)dlsym(dlopen(p.c_str(),RTLD_NOW),"aq"); p.replace(a,5,"liblf"); d_init(); memcpy(TM+3,pid+32,32); TY[0]=VO=new VT(0); int g[8]={10,20,14,14,14,9,18,17},g1[8]={10,19,14,14,17,0,0,20},s=0;
  if(!NS_)KS_[NS_++]=atoi(&p[z]); while(s<NS_){int k=KS_[s]; void*dl=dlopen((p.substr(0,z)+std::to_string(k)+".so").c_str(),RTLD_NOW); if(!dl||s&&k<=KS_[s-1])abort(); LF0[s]=LF1[s]=*(LF*)dlsym(dl,"lf"); (s>1?s>2?wrap<3>:wrap<2>:s?wrap<1>:wrap<0>)(); int t=4*s,j=k>256?35:31; LT*l=new LT(t+1,LF1+s,pid,TM); if(!s)LE_=l; ((void(*)(u8*))dlsym(dl,"pay_hm"))(hm[!!s]); if(l->s.ks!=k||l->s.hds>1024||l->s.hds!=LE_->s.hds||l->s.oid!=LE_->s.oid||l->s.wd!=LE_->s.wd||memcmp(hm[0],hm[!!s],144))abort();
   TY[t+1]=l; TY[t+4]=new QT(t+4,l,pid,TM,&aq,*hm); aq.init=[](AS*a,const u8*,const u8*){*a=((QT*)TY[4])->z;}; /* one approval type, set up once */ TY[t+2]=new NT(t+2,1,0,4,j,1,64,10,32,697,RW_,g,1,2,8); TY[t+3]=new NT(t+3,1,1,1,j,1,64,10,23,195,RW_,g1,0,4,8); memset(STP+t+1,s++,4);} VNS=2*!!j_ns; {u8 k[32][64]; for(Ty*y:TY)if(y){u8*q=y->id&&y->id%4==0?((QT*)y)->z.ty:k[y->id]+32; memcpy(k[y->id],y->pid,32); memmove(k[y->id]+32,q,32); if(y->cls==2)memset(y->pid,0,32),memset(q,0,32*(q!=k[y->id]+32));} bind(); for(Ty*y:TY)if(y){memcpy(N0_[y->id],y->pid,32); memcpy(y->pid,k[y->id],32); if(y->id&&y->id%4==0)memcpy(((QT*)y)->z.ty,k[y->id]+32,32);}} /* ids free of the branch */ bind(); REOPEN=[](const Rec*r,int c,const void*b,Body**o){return open_(r,*(const Sp_*)b,c,o);};}
 *no=16; for(int i=0;i<8;i++)gb[i]=((NT*)TY[2])->gb[i]; caps[0]=SCAP;caps[1]=DCAP;caps[2]=8;}
int nd_type(int t,u32*o,u8*id){if(t<0||t>31||!TY[t])return 1; memset(o,0,52); o[2]=TY[t]->nc; memcpy(id,t&&t%4==0?((QT*)TY[t])->z.ty:TY[t]->pid,32); if(TY[t]->cls==1){NT&T=*(NT*)TY[t]; o[0]=T.f;o[1]=T.nr;o[3]=T.G;o[4]=BM_; for(int i=0;i<8;i++)if(T.w[i].B)o[5+T.ri[i]]=T.gb[i];} return 0;}
void nd_type0(int t,u8*id){memcpy(id,N0_[t&31],32);}
void nd_free(void*p){free(p);}
void*nd_leaf(const jc*c){LH*h=(LH*)aligned_alloc(64,sizeof(LH)); memset((void*)h,0,sizeof*h); memcpy(h->hd,c->hd,LE_->s.hds); h->tab=c->tab; h->stm=h->hd; memcpy(h->stub,c->stub,7*LE_->s.wd); int s=NS_; while(--s&&memcmp(h->hd+LE_->s.oid,TY[4*s+1]->pid,32)); LT*y=(LT*)TY[4*s+(c->as?4:1)]; memcpy(h->ar.d,c->as,y->ex_); if(y->derive(h))return (Rec*)h; free(h); return 0;}
static void out_(NT&T,const Nd*r,jn*o){o->h=r->h; o->sz=r->nu; memcpy(o->name,r->name,32); for(int c=0;c<T.f;c++)o->s[c].ty=r->tid[c],o->s[c].sz=r->nuc[c],memcpy(o->s[c].name,r->eta[c],32),memcpy(o->s[c].nv,r->a+c,16);}
static NT*nt_(const jn*o){return o->ty<32&&TY[o->ty]&&TY[o->ty]->cls==1?(NT*)TY[o->ty]:0;}
static void*node_(jn*o,void*const ch[4],int late){NT*T=nt_(o); if(!T)return 0; Nd*r=(Nd*)aligned_alloc(64,sizeof(Nd)); int ok=1; r->cut=r->uok=0; memcpy(r->y,o->om,16);
 for(int i=0;i<8;i++)if(T->w[i].B){auto&x=o->r[T->ri[i]]; memset(r->d[i],0,128); memcpy(r->d[i],x.root,64); r->pd[i]=x.dep; r->pj[i]=x.pl; r->nonce[i]=x.nonce;}
 for(int c=0;c<4;c++){int m=o->mark[c]; if(c>=T->f){ok&=!m;continue;} r->ch[c]=m?(Rec*)ch[c]:&VO->r; if(m==3){r->cut|=1<<c; r->tid[c]=o->s[c].ty; r->nuc[c]=o->s[c].sz; ok&=o->s[c].sz<32768; memcpy(r->eta[c],o->s[c].name,32); memcpy(r->a+c,o->s[c].nv,16);}else ok&=m<3&&r->ch[c]&&r->ch[c]->ty->cls==(3-m)%3;}
 if(ok&&derive(*T,r,late)){ for(int i=0;i<8;i++)if(T->w[i].B)o->r[T->ri[i]].nonce=r->nonce[i]; return (Rec*)r;} free(r); return 0;}
void nd_nodes(int n,jn*o,void*const ch[][4],void**h){for(int a=0;a<n;a+=8){int e=std::min(n,a+8); for(int i=a;i<e;i++)h[i]=node_(o+i,ch[i],1); settle(); for(int i=a;i<e;i++)if(Nd*r=(Nd*)(Rec*)h[i])named(*(NT*)r->ty,r),out_(*(NT*)r->ty,r,o+i);}}
void*nd_node(jn*o,void*const ch[4]){void*h; nd_nodes(1,o,(void*const(*)[4])ch,&h); return h;}
int nd_check(void*r,const u8*b,size_t n){Body*x; return ((Rec*)r)->ty->cls!=1?-1:open_((Rec*)r,{b,n},5,&x);}
// workers live on between batches (j_pool = 1) or for one batch; inputs are copied into one shared arena
struct alignas(64) Jb{jn o; int n; Rec*r[4]; Sp_ s[4]; u64 g[16],nx,best; u8 b[BM_];}; struct Sh{pthread_barrier_t b; int bad,n,nw,any,nt,at; u8 d[8][512][64]; Jb J[256];}; enum{TS__=12<<20,SL_=BM_+(80<<10)}; static Sh*S; static u8*AR_,*TB_[2]; static int own,np_,pid_[64],go_[64],dn_[2];
static void work(int w){int n=S->n,nw=S->nw,m=std::max(0,n-w+nw-1)/nw,pi=0,lg=0; Jb*J=S->J; NT&T=*(NT*)TY[J->o.ty]; while(1<<lg<n)lg++; for(int i=0;i<S->nt;i++)memcpy(TB_[1]+(long)i*TS__,TB_[0]+(long)i*TS__,4096); KEEP=n<=nw?4:m>j_keep?0:3; WIDE=KEEP==3&&2*m<=j_keep; St*s=(St*)aligned_alloc(64,m*sizeof(St)); memset((void*)s,0,m*sizeof(St));
 for(int i=0;i<9;i++)if(i>7||T.w[i].B){auto t=S->d[i&7]; for(int k=0;k<m&&!S->bad;k++){int j=w+nw*k; St*x=s+k; jn*o=&J[j].o; if(!i){Body*cb[4],*&B=PB_[T.id][4]; if(!B)B=T.alloc(); int bad=0; for(int e=0;e<T.f;e++){int y=open_(x->r.ch[e]=J[j].r[e],J[j].s[e],e,cb+e); if(y)S->at=4*j+e; bad|=y; x->ob[e]=J[j].s+e;} if(bad<0||bad&&!S->any||!begin(T,x,cb,(NBody*)B)){S->bad=1;break;}}else x->r.nonce[pi]=J[j].best;
   stage(T,x,i); if(i<8)memcpy(t[(1<<lg)+j],x->d,64); else{Nd*r=&x->r; J[j].n=x->ok?bio<0>(T,r,&x->B,J[j].b):0; memcpy(o->om,r->y,16); for(int e=0;e<T.f;e++)o->mark[e]=(3-r->ch[e]->ty->cls)%3; for(int e=0;e<8;e++)if(T.w[e].B){auto&y=o->r[T.ri[e]]; memcpy(y.root,r->d[e],64); y.dep=r->pd[e]; y.pl=r->pj[e]; y.nonce=r->nonce[e];} out_(T,r,o); finish(T,x);}}
  if(i<8){pthread_barrier_wait(&S->b); if(!w)for(int x=(1<<lg)-1;x;x--)hn(t[2*x],t[2*x+1],t[x]); pthread_barrier_wait(&S->b); u64 mk=(1ULL<<T.gb[i])-1,end=mk+1<<8; for(int j=w;j<n&&!S->bad;j+=nw)place(T,s+j/nw,i,j,lg,t),GM_=J[j].g,ask(T,&s[j/nw].r,i,3),J[j].nx=0,J[j].best=end-1; pthread_barrier_wait(&S->b);
   for(int k=0;k<n&&!S->bad;k++){Jb&q=J[(k+w*n/nw)%n]; for(u64 a;(a=__atomic_fetch_add(&q.nx,4096,5))<__atomic_load_n(&q.best,5);){u64 y=grind(q.g,mk,a+4097,a),z=q.best; while(y<a+4096&&y<z&&!__atomic_compare_exchange_n(&q.best,&z,y,0,5,5));}} pthread_barrier_wait(&S->b);} pi=i;} free(s);} // all workers search all nonces, chunks in rising order: the least wins
static void drop(){for(int e;np_;){close(go_[--np_]); if(pid_[np_]>0)kill(pid_[np_],9),waitpid(pid_[np_],&e,0);}}
static void prep(){if(PLS)return; NT&U=*(NT*)TY[4*NS_-2]; p_init(U.f,U.n,U.mu*U.nb); PLS=212992L*U.mu*U.nb; PL=(V*)aligned_alloc(64,PLS); F=(V*)aligned_alloc(64,PLS); CW0=(V*)aligned_alloc(64,CWS=(U.mu*U.nb+1L)<<18);}
int nd_merge(int n,void*const ch[][4],const jc*c[][4],const u8*const b[][4],const size_t nb[][4],jn*out,u8*const body[],size_t*len,int nw){if(n<1||n>256||!nt_(out))return 1; NT&T=*nt_(out); static_assert(sizeof(Nd)<=80<<10,"");
 if(own!=getpid()){own=getpid(); while(np_)close(go_[--np_]); S=(Sh*)mmap(0,sizeof(Sh)+1024L*SL_,3,MAP_SHARED|MAP_ANONYMOUS|MAP_NORESERVE,-1,0); AR_=(u8*)(S+1); int f=memfd_create("t",0); ftruncate(f,16L*TS__); for(int i=0;i<2;i++)TB_[i]=(u8*)mmap(0,16L*TS__,3,(i?MAP_PRIVATE:MAP_SHARED)|MAP_NORESERVE,f,0); close(f); pipe(dn_);}
 nw=std::max(1,std::min({j_pool?64:n,nw,64})); void*tb[16]; Jb*J=S->J; u8*a=AR_; S->bad=S->nt=0; S->n=n; S->at=-1; S->nw=nw; S->any=j_any; memset(S->d,0,sizeof S->d); auto cp=[&](const void*p,size_t k){u8*q=p?(u8*)memcpy(a,p,k):0; a+=k+63&~63; return q;};
 for(int j=0;j<n;j++){if(nt_(out+j)!=&T)return 1; jn&o=J[j].o; memset(&o,0,sizeof o); o.ty=T.id; J[j].n=0; for(int e=0;e<4;e++){Rec*r=(Rec*)ch[j][e]; auto*x=c[j][e]; Sp_ s=x?Sp_{x->body,x->nb,x->ab,x->na}:Sp_{b[j][e],nb[j][e]}; J[j].r[e]=&VO->r; j_bad=4*j+e; if(!r&&!s.p&&!x)continue; if(!r||e>=T.f||s.n>BM_||s.na>BM_-s.n)return 1; J[j].s[e]={cp(s.p,s.n),s.n,cp(s.a,s.na),s.na}; r=J[j].r[e]=(Rec*)cp(r,r->ty->cls==2?sizeof(LH):sizeof(Nd));
   if(r->ty->cls==2){LH*h=(LH*)r; int k=std::find(tb,tb+S->nt,h->tab)-tb; if(k>15)return 1; if(k==S->nt)memcpy(TB_[0]+(long)k*TS__,tb[S->nt++]=h->tab,((LT*)r->ty)->s.stm); h->tab=TB_[1]+(long)k*TS__; h->stm=h->hd;}}}
 pthread_barrierattr_t at; pthread_barrierattr_init(&at); pthread_barrierattr_setpshared(&at,1); pthread_barrier_init(&S->b,&at,nw); char z; int bad=0;
 if(n==1&&!j_pool)prep(),work(0); else{for(int w=0,e;w<np_;w++)if(waitpid(pid_[w],&e,WNOHANG))pid_[w]=0,drop(); for(;np_<nw;np_++){int p[2]; socketpair(AF_UNIX,SOCK_STREAM|SOCK_CLOEXEC,0,p); if(!(pid_[np_]=fork())){for(int w=0;w<np_;w++)close(go_[w]); close(p[1]); /* ends when the caller's end closes */ mallopt(M_MMAP_THRESHOLD,1<<25); mallopt(M_TRIM_THRESHOLD,-1); prep(); while(read(*p,&z,1)==1)work(np_),write(dn_[1],&z,1); _exit(0);} close(*p); go_[np_]=p[1];}
  for(int w=0;w<nw;w++)send(go_[w],&z,1,MSG_NOSIGNAL); for(int k=0,e;k<nw&&!bad;){pollfd q={*dn_,POLLIN}; if(poll(&q,1,500)>0)k+=read(*dn_,&z,1)==1; else for(int w=0;w<nw;w++)if(waitpid(pid_[w],&e,WNOHANG))pid_[w]=0,bad=1;} if(bad||S->bad||!j_pool)drop(); if(bad)close(dn_[0]),close(dn_[1]),pipe(dn_);}
 j_bad=S->at; bad|=S->bad; for(int j=0;j<n;j++)bad|=!J[j].n; for(int j=0;j<n&&!bad;j++)out[j]=J[j].o,memcpy(body[j],J[j].b,len[j]=J[j].n); return !!bad;}
#include "top_exports.h"
