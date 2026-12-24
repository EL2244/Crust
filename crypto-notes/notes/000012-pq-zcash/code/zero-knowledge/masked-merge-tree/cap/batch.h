// batch.h: types, batches of four-slot nodes, contents and their records (Section 3 of the page)
#pragma once
#include "node.h"
#include <string>
enum{SLOTS=4,ROUNDS=8,PATH=8,GROUPS_TOP=31,MAX_HEIGHT=8,ENTRY=112,ENTRIES=48};
static NT*NODE; static QT*CONTENT; static u8*STATEMENT; // the batch node, a group with its approval proof, and the payment that all test contents prove

struct Batch{u8 depth,height; u16 size[SLOTS]; u8 root[ROUNDS][64]; u32 nonce[ROUNDS];};
struct Content{u8 stub[7*60+2],approval[3*60]; void d1(u8*o)const{memcpy(o,stub,60); memcpy(o+60,stub+420,2);}}; // d1 has 62 bytes, the last two at the end of the stub
// what a parent reads of a node, beside its batch
struct Values{K nv[SLOTS],omega; u8 position;};

static int up(int s){return s+(s+31)/32;}
static int total(const Batch&b){return b.size[0]+b.size[1]+b.size[2]+b.size[3];}
static int grinding(int depth,int round){static const int base[ROUNDS]={10,20,14,14,14,9,18,17},second[5]={2,3,4,6,8},other[5]={2,2,3,3,4}; return base[round]+(round==1?second:other)[depth/2];}
static u64 nonce_range(int bits){return 1ULL<<std::min(32,bits+8);}
static bool well_formed(const Batch&b){for(int s:b.size)if(s&&s<8)return 0; int S=total(b); // V7'
 return b.depth%2==0&&b.depth<=8&&S>=8&&(long)S<<b.depth<=1<<15&&b.height>=1&&b.height<=MAX_HEIGHT&&(!b.depth||b.height<MAX_HEIGHT);}

// A round query: link or type | round | data | nonce. Its last call, less the nonce.
static void query(const u8*link,int round,const u8*data,int n,Coin*c){std::vector<u8> b(37+n); memcpy(&b[0],link,32); b[32]=round; memcpy(&b[33],data,n); gin(0,&b[0],37+n,c->m);}
static int answer(Coin*c,u32 nonce,int bits,u8*link){u64 y[8]; c->m[15]|=(u64)nonce<<32; b2c(c->m,y); memcpy(link,y+4,32); return !(*y&(1ULL<<bits)-1)&&nonce<nonce_range(bits);}
// The record keeps the pattern in nu (height), nuc (sizes) and pd[1] (depth)
static void batch_query(const Nd*r,int i,Coin*c){u8 d[128],*p=d; if(!i){*p++=r->pd[1]; *p++=r->nu; for(int s=0;s<SLOTS;s++)memcpy(p,r->nuc+s,2),p+=2;}else memcpy(p,NODE->pid,32),p+=32;
 memcpy(p,r->d[i],64); query(i?r->tag:NODE->pid,i,d,p+64-d,c);}
static int batch_ask(NT&T,Nd*r,int i){Coin c; batch_query(r,i,&c); int ok=answer(&c,r->nonce[i],grinding(r->pd[1],i),r->tag); return ok&setcoin(T,r,i,c);}
static void pattern(const Batch&b,Nd*r){r->ty=NODE; r->nu=b.height; for(int s=0;s<SLOTS;s++)r->nuc[s]=b.size[s]; for(int i=0;i<ROUNDS;i++)r->pd[i]=i?b.depth:PATH;}
static void place_values(Nd*r,const Values&v){memcpy(r->a,v.nv,sizeof v.nv); r->y[0]=v.omega; for(int i=0;i<ROUNDS;i++)r->pj[i]=v.position;}

// Derive for a batch: its challenges, its label in name, and the values left at 0
static int derive_batch(const Batch&b,Nd*r){NT&T=*NODE; memset((void*)r,0,sizeof*r); if(b.depth>PATH)return 0; pattern(b,r); int ok=well_formed(b);
 for(int i=0;i<ROUNDS;i++)memcpy(r->d[i],b.root[i],64),r->nonce[i]=b.nonce[i],ok&=batch_ask(T,r,i);
 K pw[384]; expand(r); ucs(T,r); uat(T,r->r3,r->u13); ucl=1; ufold(T,r,&CC); tpow(r->t,pw); uvec(T,r,pw); ucl=0;
 u8 e[33]; memcpy(e,r->tag,32); e[32]='L'; gh(r->name,e,33); return ok;}
static int derive_content(const Content&c,LRec*r){memset((void*)r,0,sizeof*r); r->stm=STATEMENT; memcpy(r->stub,c.stub,sizeof c.stub); memcpy(r->ar.d,c.approval,sizeof c.approval); return CONTENT->derive(r);}

// A point at which records are folded: the coins of the equations, the power challenge and the two grid challenges
struct FoldPoint{C2 coins; K t; KV la,lb[3];};
static void point_of(Nd*parent,FoldPoint*p){expand(parent); p->coins=CC; p->t=parent->t; p->la=parent->LA; memcpy((void*)p->lb,parent->LB,sizeof p->lb);}
static void fold_at(const FoldPoint*p){K pw[384]; tpow(p->t,pw); gwv(&p->coins,&SV.wbf); SV.pre(pw,NODE->ms); SV.LA=p->la; for(int h=0;h<3;h++)kv2aos(p->lb+h,SV.LB+64*h);}
static K fold(const FoldPoint*p,const Rec*child){return SV.run(&p->coins,child,NODE->G,NODE->W,1);} // after fold_at

// A header: key | four 16-bit symbols (tag + 256 position) | 8 zero bytes | four entries (label, omega, native values)
static void put_entry(u8*hd,int slot,const u8*label,const Values*v){u8*e=hd+ENTRIES+ENTRY*slot; memset(e,0,ENTRY); memcpy(e,label,32); hd[32+2*slot]=!!v; hd[33+2*slot]=v?v->position:0;
 if(v)memcpy(e+32,&v->omega,16),memcpy(e+48,v->nv,64);}

static std::vector<u8> read_file(const std::string&f){FILE*a=fopen(f.c_str(),"rb"); if(!a){printf("cannot read %s\n",f.c_str());exit(1);} fseek(a,0,SEEK_END); std::vector<u8> b(ftell(a)); rewind(a); if(fread(b.data(),1,b.size(),a)!=b.size())exit(1); fclose(a); return b;}
static void*library(const std::string&f){void*h=dlopen(f.c_str(),RTLD_NOW); if(!h){puts(dlerror());exit(1);} return h;}
static u8 CHAIN[64],MATRIX[144],ROOT[64]; static u32 ANCHOR; // the payment's root and an anchor below its last one. The statement drops both
 static void*LEAF_LIBRARY;
// lib: the chain's libraries at K = 256; data: pid.bin and a payment k256.*; leaf: the library for groups
static void types_init(const std::string&lib,const std::string&data,const std::string&leaf){memcpy(CHAIN,read_file(data+"/pid.bin").data(),32);
 static AF aq=*(AF*)dlsym(library(lib+"/libaq_M_256.so"),"aq"); LEAF_LIBRARY=library(leaf); static LF lf=*(LF*)dlsym(LEAF_LIBRARY,"lf"); d_init(); MIDC[17]=PADL(0x15); MIDC[18]=PADL(0x16);
 static u32 timing[11]={32768,512,4096}; int g[ROUNDS]; for(int i=0;i<ROUNDS;i++)g[i]=grinding(0,i);
 TY[0]=VO=new VT(0); LT*l=new LT(1,&lf,CHAIN,timing); ((void(*)(u8*))dlsym(LEAF_LIBRARY,"pay_hm"))(MATRIX); TY[1]=l; TY[4]=CONTENT=new QT(4,l,CHAIN,timing,&aq,MATRIX);
 TY[2]=NODE=new NT(2,1,0,SLOTS,GROUPS_TOP,1,64,10,32,697,64,g,1,2,PATH,1); bind(); BASK=batch_ask;
 auto s=read_file(data+"/k256.stm"); STATEMENT=(u8*)big(s.size()+4096); memcpy(STATEMENT,s.data(),s.size()); memcpy(STATEMENT+l->s.oid,l->pid,32);
 u8*rt=STATEMENT+l->s.osl-96; memcpy(ROOT,rt,64); memset(rt,0,64); memcpy(&ANCHOR,STATEMENT+16,4); memset(STATEMENT+16,0,4);}
