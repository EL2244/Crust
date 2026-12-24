// world.cpp: makes test blocks. world LIB DATA contents COUNT FILE: group and approval proofs. world LIB DATA tree FILE n mu OUT: a tree of batch nodes
// over the first n contents, by mergers that take mu contents each (0: all; 1: mergers of four, and no two nodes in a batch), as capt() in ../cap_tree_bytes.py.
#include "world.h"
#include <pthread.h>
#include <unistd.h>
#include <sys/wait.h>
enum{BODY=1<<18,WORKERS=12};
#include "stored.h"
template<class T> static T*shared(size_t n){return (T*)mmap(0,n*sizeof(T),3,MAP_SHARED|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);}
static void draw(const char*what,u64 a,u64 b,void*o,int n){u8 s[64]={}; strncpy((char*)s,what,31); s[32]='w'; memcpy(s+33,&a,8); for(int i=0;i<n;i+=32){u64 j=b<<16|i; u8 t[32]; memcpy(s+41,&j,8); gh(t,s,49); memcpy((u8*)o+i,t,std::min(32,n-i));}}

static void contents(const std::string&lib,const std::string&data,int n,const char*out){Stored*s=shared<Stored>(n); auto wit=read_file(data+"/k256.wit"),seat=read_file(data+"/k256.seat");
 for(int w=0;w<WORKERS;w++)if(!fork()){void*p=library(lib+"/libpaytest_M_256.so"),*a=library(lib+"/libap.so"); ((void(*)(const u8*))dlsym(p,"pay_init"))(CHAIN); ((void(*)(const u8*,const u8*))dlsym(a,"ap_init"))(CHAIN,MATRIX);
  auto sheaf=(int(*)(int,const u8*,u8*,const u8*,const u8*,int,u8*,u8*,u64*))dlsym(p,"test_sheaf"); auto approve=(long(*)(const u8*,const u8*,const u8*,const u8*,const u8*,u32,u8*,u8*))dlsym(a,"ap_prove");
  auto check=(int(*)(const u8*,u8*,const u8*,const u8*,size_t,u8*,u8*,u64*))dlsym(p,"test_check"); wit.resize(CONTENT->s.wit); static u8 hd[1024],wire[1<<18],stub[448]; memcpy(hd,STATEMENT,CONTENT->s.hds);
  for(int i=w;i<n;i+=WORKERS){u8 k[160]; draw("content",i,0,k,160); u64 len,nh; draw("slip",i,0,s[i].salt,32); draw("slip",i,1,&s[i].anchor,3); s[i].anchor=ANCHOR-s[i].anchor%(i%7?12:WINDOW-80);
   u8*lift=&wit[CONTENT->s.wit-104],pc[112]; memcpy(lift,s[i].salt,32); memcpy(lift+32,ROOT,64); memcpy(lift+96,&s[i].anchor,4);
   if(sheaf(1,hd,STATEMENT,wit.data(),k,0,stub,wire,&len)||len>sizeof s->body||check(hd,STATEMENT,stub,wire,len,pc,s[i].head,&nh))_exit(1); s[i].nh=nh; memcpy(s[i].c.stub,stub,sizeof s->c.stub); memcpy(s[i].body,wire,s[i].nb=len);
   s[i].na=approve(k+32,k+64,seat.data(),wit.data()+112,STATEMENT+CONTENT->s.om,0,s[i].c.approval,s[i].approval);} _exit(0);}
 int e,bad=0; while(wait(&e)>0)bad|=e; FILE*f=fopen(out,"wb"); fwrite(s,sizeof*s,n,f); fclose(f); printf("contents %d, bodies %u + %u B, failed %d\n",n,s->nb,s->na,bad);}

struct Item{int node,index,size,height;};                       // a content or a node
struct Job{Batch b; int first,count,done; std::vector<std::vector<Item>> slots;};
struct Node{Card card; u32 len; u8 body[BODY];};
struct Board{pthread_barrier_t barrier; u8 tree[512][64]; u64 next,best; int bad; Batch b;};
static std::vector<Job> jobs; static Stored*stored; static Node*nodes; static Batch*made; static int node_count,solo; static std::vector<int> job_of;
static void add_job(const std::vector<std::vector<Item>>&g,std::vector<Item>&out){Job j={}; while(1u<<j.b.depth<g.size())j.b.depth+=2; for(auto&s:g)for(size_t c=0;c<s.size();c++)j.b.size[c]=std::max<int>(j.b.size[c],s[c].size),j.b.height=std::max<int>(j.b.height,s[c].height+1);
 if(!well_formed(j.b)){puts("the tree does not fit V7'");exit(1);} j.first=node_count; j.count=g.size(); j.slots=g; for(size_t i=0;i<g.size();i++)out.push_back({1,node_count++,std::max(9,up(total(j.b))),j.b.height}),job_of.push_back(jobs.size()); jobs.push_back(j);}
static std::vector<Item> merge(std::vector<Item> t){while(t.size()>1||!t[0].node){std::vector<Item> c,rest,out; bool any=0; for(auto&x:t)any|=!x.node; if(any&&t.size()>4){for(auto&x:t)(x.node?rest:c).push_back(x);}else c=t;
  std::vector<std::vector<Item>> g; for(size_t i=0;i<c.size();i+=4)g.push_back({c.begin()+i,c.begin()+std::min(i+4,c.size())}); if(!any&&g.back().size()==1)rest=g.back(),g.pop_back();
  if(solo)for(auto&s:g)add_job({s},out); else add_job(g,out); out.insert(out.end(),rest.begin(),rest.end()); t=out;} return t;}

static void work(const Job&j,Board*B,int w,int nw){NT&T=*NODE; int m=(j.count-w+nw-1)/nw; KEEP=j.count<=nw?4:3; St*s=(St*)ga(m*sizeof(St)); memset((void*)s,0,m*sizeof(St)); NBody*own=T.alloc(),*nb[SLOTS]={}; LBody*lb[SLOTS]={};
 auto*leaf=(LRec(*)[SLOTS])ga(m*SLOTS*sizeof(LRec)); auto*inner=(Nd(*)[SLOTS])ga(m*SLOTS*sizeof(Nd)); static u8 z[1<<18];
 for(int i=0;i<=ROUNDS;i++){int lg=i?j.b.depth:PATH; auto t=B->tree;
  for(int k=0;k<m;k++){int p=w+nw*k; St*x=s+k; Node&o=nodes[j.first+p];
   if(!i){Body*cb[SLOTS]={}; draw("header key",j.first+p,0,o.card.header,32); for(int c=0;c<SLOTS;c++){x->r.ch[c]=&VO->r; if(c>=(int)j.slots[p].size())continue; Item y=j.slots[p][c]; int bad;
     if(y.node){Node&e=nodes[y.index]; Nd*r=inner[k]+c; bad=!derive_batch(made[job_of[y.index]],r); place_values(r,e.card.v); int b2; cb[c]=open_node(r,e.body,e.len,nb[c],&b2); bad|=b2; x->r.ch[c]=r; put_entry(o.card.header,c,r->name,&e.card.v);}
     else{Stored&e=stored[y.index]; LRec*r=leaf[k]+c; bad=!derive_content(e.c,r); if(!lb[c])lb[c]=CONTENT->alloc(); memcpy(z,e.body,e.nb); memcpy(z+e.nb,e.approval,e.na); bad|=!CONTENT->unwire(r,lb[c],z,e.nb+e.na)||CONTENT->check(r,lb[c]); cb[c]=lb[c]; x->r.ch[c]=r; put_entry(o.card.header,c,r->name,0);}
     if(bad)B->bad=1,printf("child refused: node %d slot %d: %x\n",j.first+p,c,bad);}
    begin(T,x,cb,own); pattern(j.b,&x->r); memcpy(x->B.hd,o.card.header,HDL); memset(x->B.w[0],0,128); draw("digest key",j.first+p,0,x->B.w[0],32);}
   else x->r.nonce[i-1]=B->b.nonce[i-1];
   stage(T,x,i); if(!i)memcpy(o.card.digest,x->sp,64);
   if(i<ROUNDS)memcpy(t[(1<<lg)+p],x->d,64); else{B->bad|=!x->ok; o.len=bio<0>(T,&x->r,&x->B,o.body); memcpy(o.card.v.nv,x->r.a,64); o.card.v.omega=x->r.y[0]; o.card.v.position=p; memcpy(o.card.path,x->B.xs,sizeof o.card.path); finish(T,x);}}
  if(i==ROUNDS)break; pthread_barrier_wait(&B->barrier);
  if(!w){for(int p=j.count;p<1<<lg;p++){u8 r[128]; draw("idle",j.first,256*i+p,r,128); if(i)memcpy(t[(1<<lg)+p],r,64); else{u64 h[25]; call(r,r+64,MIDC[18],h); memcpy(t[(1<<lg)+p],h,64);}}
   for(int x=(1<<lg)-1;x;x--)hn(t[2*x],t[2*x+1],t[x]); memcpy(B->b.root[i],t[1],64); B->next=0; B->best=nonce_range(grinding(j.b.depth,i))-1;} pthread_barrier_wait(&B->barrier);
  for(int k=0;k<m;k++)place(T,s+k,i,w+nw*k,lg,t); Coin c; batch_query(&s->r,i,&c); u64 mask=(1ULL<<grinding(j.b.depth,i))-1;
  for(u64 a;(a=__atomic_fetch_add(&B->next,4096,5))<__atomic_load_n(&B->best,5);){u64 y=grind(c.m,mask,a+4097,a),o=B->best; while(y<a+4096&&y<o&&!__atomic_compare_exchange_n(&B->best,&o,y,0,5,5));}
  pthread_barrier_wait(&B->barrier); if(!w)B->b.nonce[i]=B->best; pthread_barrier_wait(&B->barrier);}}
static void prove_batch(int k,int nw){Job&j=jobs[k]; Board*B=shared<Board>(1); B->b=j.b; pthread_barrierattr_t a; pthread_barrierattr_init(&a); pthread_barrierattr_setpshared(&a,1); pthread_barrier_init(&B->barrier,&a,nw);
 for(int w=1;w<nw;w++)if(!fork())work(j,B,w,nw),_exit(0); work(j,B,0,nw); while(wait(0)>0); made[k]=B->b; _exit(B->bad);}

static void tree(const char*file,int n,int mu,const char*out){auto f=read_file(file); stored=(Stored*)f.data(); if(f.size()<n*sizeof(Stored)){puts("too few contents");exit(1);} solo=mu==1; if(mu<2)mu=mu?4:n;
 std::vector<Item> tops; for(int i=0;i<n;i+=mu){std::vector<Item> t; for(int k=i;k<n&&k<i+mu;k++)t.push_back({0,k,8,0}); if(t.size()>1)t=merge(t); tops.push_back(t[0]);} merge(tops);
 nodes=shared<Node>(node_count); made=shared<Batch>(jobs.size()); NT&T=*NODE; p_init(T.f,T.n,T.mu*T.nb); PLS=212992L*T.mu*T.nb; PL=(V*)ga(PLS); F=(V*)ga(PLS); CW0=(V*)ga(CWS=(T.mu*T.nb+1L)<<18);
 double t0=now(); int busy=0,left=jobs.size(); std::vector<int> pid(jobs.size()),use(jobs.size());
 while(left){for(size_t k=0;k<jobs.size();k++){Job&j=jobs[k]; int nw=std::min<int>(WORKERS,j.count),ready=!pid[k]&&busy+nw<=WORKERS; for(auto&s:j.slots)for(auto&y:s)ready&=!y.node||jobs[job_of[y.index]].done; if(ready){fflush(0); if(!(pid[k]=fork()))prove_batch(k,nw); busy+=use[k]=nw;}}
  int e,p=wait(&e); if(e){puts("a batch failed");exit(1);} int k=std::find(pid.begin(),pid.end(),p)-pid.begin(); jobs[k].done=1; busy-=use[k]; left--;}
 World w; static Nd r; std::vector<int> order(jobs.size()),at(jobs.size()); for(size_t k=0;k<jobs.size();k++)order[k]=k; std::sort(order.begin(),order.end(),[](int a,int b){return memcmp(made[a].root[0],made[b].root[0],64)<0;});
 for(size_t k=0;k<jobs.size();k++)at[order[k]]=k,w.batches.push_back(made[order[k]]); w.top=at.back();
 std::vector<int> card(node_count); w.cards.push_back(nodes[node_count-1].card); w.cards[0].batch=w.top; for(int k:order)for(int p=jobs[k].first;p<jobs[k].first+jobs[k].count&&p<node_count-1;p++)card[p]=w.cards.size(),w.cards.push_back(nodes[p].card),w.cards.back().batch=at[k];
 w.content_arrow.resize(n); w.card_arrow.resize(node_count); for(auto&j:jobs)for(int p=0;p<j.count;p++)for(size_t c=0;c<j.slots[p].size();c++){Item y=j.slots[p][c]; (y.node?w.card_arrow[card[y.index]]:w.content_arrow[y.index])=Arrow{(u16)card[j.first+p],(u8)c};}
 Node&top=nodes[node_count-1]; w.body.assign(top.body,top.body+top.len); w.hi=ANCHOR; w.lo=ANCHOR-(WINDOW-80)&~15; w.window.resize(WINDOW);
 for(u32 i=0;i<WINDOW;i++){u64 s[25],z[8]={}; if(w.lo+i<=w.hi)draw("root",i,0,s,64); else call(z,z,TAG_PP^i,s); memcpy(w.window[i].data(),s,64);}
 for(int i=0;i<n;i++){w.contents.push_back(stored[i].c); Stored&e=stored[i]; Slip p={}; p.named=i%16!=5; e.c.d1(p.d1); memcpy(p.salt,e.salt,32); p.anchor=e.anchor; memcpy(w.window[p.anchor-w.lo].data(),ROOT,64);
  static LRec r; static LBody*b=CONTENT->alloc(); static u8 z[1<<18]; derive_content(e.c,&r); memcpy(z,e.body,e.nb); memcpy(z+e.nb,e.approval,e.na); CONTENT->unwire(&r,b,z,e.nb+e.na); CONTENT->check(&r,b); u64*af=b->In[CONTENT->af]; memcpy(p.tree,af,64); p.nonce=af[16]; w.slips.push_back(p);}
 Records rec; derive_all(w,rec); r=rec.batch[w.top]; place_values(&r,w.cards[0].v); NBody*b=0; int bad; open_node(&r,w.body.data(),w.body.size(),b,&bad); double tries=0; for(auto&x:w.batches)for(int i=0;i<ROUNDS;i++)tries+=x.nonce[i];
 printf("contents %d, batches %zu, nodes %d, Check of a node %d calls, body %zu B; records %d, open cover %d, top %x\n",n,jobs.size(),node_count,T.nc,w.body.size(),rec.ok,open_cover(w,rec),bad); fprintf(stderr,"%.0f s, %.0f M tries\n",(now()-t0)/1e3,tries/1e6); world_file(out,w,1);
 FILE*g=fopen((std::string(out)+".nodes").c_str(),"wb"); for(size_t k=0;k<jobs.size();k++)if(Node&e=nodes[jobs[k].first+jobs[k].count-1];!k||jobs[k].b.depth!=jobs[k-1].b.depth)fwrite(made+k,sizeof*made,1,g),fwrite(&e.card.v,sizeof e.card.v,1,g),fwrite(&e.len,4,1,g),fwrite(e.body,e.len,1,g); fclose(g);} // the last node of some batches, for tests

int main(int c,char**v){std::string lib=v[1]; types_init(lib,v[2],lib+"/liblf_M_256.so"); if(!strcmp(v[3],"contents"))contents(lib,v[2],atoi(v[4]),v[5]); else tree(v[4],atoi(v[5]),atoi(v[6]),v[7]);}
