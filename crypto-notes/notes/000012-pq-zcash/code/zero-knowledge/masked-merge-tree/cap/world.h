// world.h: a block's contents, batches and wiring, as the cap's prover holds them
#pragma once
#include "batch.h"
#include <set>
enum{WINDOW=4096,D1=62};
struct Card{u16 batch; Values v; u8 header[HDL],digest[64],path[PATH][64];};
struct Arrow{u16 card; u8 slot;};
struct Slip{u8 named,d1[D1],tree[64],salt[32]; u32 nonce,anchor;};   // named and d1 are public
struct World{std::vector<Content> contents; std::vector<Slip> slips; std::vector<Batch> batches; int top; u32 lo,hi; std::vector<std::array<u8,64>> window; // public
 std::vector<Card> cards; std::vector<Arrow> content_arrow,card_arrow; std::vector<u8> body;};                                                        // witness
#define TAG_AC UT(31,16ULL<<40)
#define TAG_AF UT(31,18ULL<<40)
#define TAG_PP UT(31,19ULL<<40)
#define TAG_ST UT(22,0)
static void call(const void*l,const void*r,u64 pad,u64*s,u64*in=0){memset(s,0,200); memcpy(s,l,64); memcpy(s+8,r,64); s[16]=pad; kpf(s,in);}
static void slip_calls(const Slip&p,const u8*root,u64*out,u64*in_ac=0,u64*in_af=0){u8 salt[64]={}; u64 ca[25]; memcpy(salt,p.salt,32); call(salt,root,TAG_AC^p.anchor,ca,in_ac); call(p.tree,ca,TAG_AF^p.nonce,out,in_af);}

template<class T> static void io(FILE*f,int w,std::vector<T>&v){u64 n=v.size(); if(w)fwrite(&n,8,1,f); else if(fread(&n,8,1,f))v.resize(n); if(w)fwrite(v.data(),sizeof(T),n,f); else if(fread(v.data(),sizeof(T),n,f)!=n)exit(1);}
static void world_file(const std::string&name,World&w,int write){FILE*f=fopen(name.c_str(),write?"wb":"rb"); if(!f){printf("cannot open %s\n",name.c_str());exit(1);} std::vector<u32> h={(u32)w.top,w.lo,w.hi};
 io(f,write,h); w.top=h[0];w.lo=h[1];w.hi=h[2]; io(f,write,w.contents);io(f,write,w.slips);io(f,write,w.batches);io(f,write,w.window);io(f,write,w.cards);io(f,write,w.content_arrow);io(f,write,w.card_arrow);io(f,write,w.body); fclose(f);}

// What V derives from the public part
struct Records{std::vector<LRec> content; std::vector<Nd> batch; std::vector<int> first; bool ok;}; // first: the number nu of a batch's first query
static void derive_all(const World&w,Records&r){r.content.resize(w.contents.size()); r.batch.resize(w.batches.size()); r.first.assign(w.batches.size(),0); r.ok=1;
 std::set<std::string> labels; for(size_t i=0;i<w.contents.size();i++)r.ok&=derive_content(w.contents[i],&r.content[i]),r.ok&=labels.emplace((char*)r.content[i].name,32).second; // V8': no label twice
 for(size_t i=0;i<w.batches.size();i++){r.ok&=derive_batch(w.batches[i],&r.batch[i]); if(!i)continue; auto&a=w.batches[i-1],&b=w.batches[i]; int c=memcmp(a.root[0],b.root[0],64);
  r.ok&=c<0||!c&&memcmp(r.batch[i-1].name,r.batch[i].name,32)<0; r.first[i]=i;                                                                        // V8'
  for(size_t j=i;j--&&!memcmp(w.batches[j].root[0],b.root[0],64);){auto&e=w.batches[j]; if(e.nonce[0]==b.nonce[0]&&e.depth==b.depth&&e.height==b.height&&!memcmp(e.size,b.size,sizeof b.size))r.first[i]=r.first[j];}}}
static void climb(const Card&c,u8*out,u64(*in)[25]=0){static NBody b; static u64 s[2048][25]; b.In=s; memcpy(b.hd,c.header,HDL); memcpy(out,c.digest,64); hjoin(*NODE,&b,out); if(in)memcpy(in,s+NODE->chd,5*200);
 for(int e=0;e<PATH;e++){u64*x=in?in[5+e]:0; if(c.v.position>>e&1)hn(c.path[e],out,out,x); else hn(out,c.path[e],out,x);}}
// R1 and R2 tested in the clear, as V does for an open cover. Returns the number of the first rule that fails, or 0.
static int open_cover(const World&w,Records&r){int N=w.cards.size(); for(int n=0;n<N;n++){auto&c=w.cards[n]; u8 d[64]; climb(c,d); auto&b=w.batches[c.batch]; if(memcmp(d,b.root[0],64)||c.v.position>>b.depth)return 1;
  if(n>1&&256*r.first[w.cards[n-1].batch]+w.cards[n-1].v.position>=256*r.first[c.batch]+c.v.position)return 1;}
 static FoldPoint p; static Nd child; for(size_t k=0;k<w.batches.size();k++){point_of(&r.batch[k],&p); fold_at(&p); auto&b=w.batches[k]; u8 h[HDL];
  auto same=[&](Arrow a){auto*x=w.cards[a.card].header; return !memcmp(h+32+2*a.slot,x+32+2*a.slot,2)&&!memcmp(h+ENTRIES+ENTRY*a.slot,x+ENTRIES+ENTRY*a.slot,ENTRY);};
  for(size_t i=0;i<w.contents.size();i++){Arrow a=w.content_arrow[i]; if(w.cards[a.card].batch!=k)continue; put_entry(h,a.slot,r.content[i].name,0);
   if(!same(a)||b.size[a.slot]!=8||!kz(kx(fold(&p,&r.content[i]),w.cards[a.card].v.nv[a.slot])))return 2;}
  for(int n=1;n<N;n++){Arrow a=w.card_arrow[n]; if(w.cards[a.card].batch!=k)continue; auto&c=w.cards[n]; auto&e=w.batches[c.batch]; put_entry(h,a.slot,r.batch[c.batch].name,&c.v); child=r.batch[c.batch]; place_values(&child,c.v);
   if(!same(a)||b.size[a.slot]<up(total(e))||e.height>=b.height||!kz(kx(fold(&p,&child),w.cards[a.card].v.nv[a.slot])))return 2;}} return 0;}
static NBody*open_node(const Nd*r,const u8*p,size_t n,NBody*&b,int*bad){NT&T=*NODE; if(!b)b=T.alloc(); if(bio<2>(T,r,b,0)!=n)return *bad=-1,b; bio<1>(T,r,b,(u8*)p); *bad=T.check(r,b); return b;}
