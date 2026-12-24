// items.cpp: items LIB DATA LEAF test WORLD CONTENTS n cards       the lifted group proof, and caps, heads and full items in block proofs
//            items LIB DATA LEAF programs WORLD CONTENTS n cards DIR   writes the items' programs, for item/programs.py
//            items LIB DATA LEAF run WORLD CONTENTS n cards reps   a block proof over the heads and the cap: sizes, then median times in ms on stderr
#include "tests.h"
#include "item.h"
#include "stored.h"
struct Span{const u8*p; size_t n;}; static int open_(const Rec*r,Span b,int,Body**o){static NBody*x; int bad; open_node((const Nd*)r,b.p,b.n,x,&bad); *o=bad<0?0:x; return bad;}
#include "top_exports.h"
#define jn jn_
#include "api.h"
typedef std::vector<u8> By; static void*PAY,*APP,*MERGE; template<class F> static F*fn(void*l,const char*n){return (F*)dlsym(l,n);}
struct Group{By hd,wit,stub,body,head,astub,approval,checked; const u8*tables; u8 salt[32]; u32 anchor; // checked: hd with V's root, anchor and bit
 void anchored(const u8*root){checked=hd; memcpy(&checked[16],&anchor,4); memcpy(&checked[624],root,64); checked[688]=1;}
 Listed item(int kind,bool check=0)const{return{kind,check?&checked[0]:&hd[0],tables,&stub[0],astub.empty()?0:&astub[0],&body[0],body.size(),approval.data(),approval.size(),&head[0],head.size(),salt,0};}};
// An octet of the ring in DATA/name. change alters the witnesses, and the prover goes on whatever they are.
struct Octet{By table; std::vector<Group> g; u8 root[64]; u32 anchor; int W=CONTENT->s.wit,H=CONTENT->s.hds;
 Octet(const std::string&name,int n){table=read_file(name+".stm"); table.resize(table.size()+4096); auto seat=read_file(name+".seat"); for(int j=0;j<n;j++){Group x; x.hd=read_file(name+"."+std::to_string(j)+".hd"); x.wit=read_file(name+"."+std::to_string(j)+".wit"); x.wit.resize(W);
   memcpy(root,&x.hd[624],64); memcpy(&anchor,&x.hd[16],4); memset(&x.hd[624],0,64); memset(&x.hd[16],0,4); memcpy(&x.hd[CONTENT->s.oid],CONTENT->L0->pid,32); x.tables=&table[H]; x.anchor=anchor-3; memset(x.salt,7,32); memcpy(&x.wit[W-104],x.salt,32); memcpy(&x.wit[W-72],root,64); memcpy(&x.wit[W-8],&x.anchor,4);
   if(j<x.hd[720]){u8 k[128]={9,(u8)j}; x.astub.resize(180); x.approval.resize(1<<15); x.approval.resize(fn<long(const u8*,const u8*,const u8*,const u8*,const u8*,u32,u8*,u8*)>(APP,"ap_prove")(k,k+32,&seat[32*j],&x.wit[112],&x.hd[CONTENT->s.om],j,&x.astub[0],&x.approval[0]));} x.anchored(root); g.push_back(x);}}
 void prove(std::function<void(By&,int)> change=0){int n=g.size(),B=CONTENT->s.BSZ; By hd,wit,stub(448),wire(n*B+64); u64 len[8]; u8 key[32]={5}; for(int j=0;j<n;j++){By w=g[j].wit; if(change)change(w,j); hd.insert(hd.end(),g[j].hd.begin(),g[j].hd.end()); wit.insert(wit.end(),w.begin(),w.end());}
  memcpy(&table[0],&hd[0],H); fn<int(int,const u8*,u8*,const u8*,const u8*,int,u8*,u8*,u64*)>(PAY,"test_sheaf")(n,&hd[0],&table[0],&wit[0],key,1,&stub[0],&wire[0],len);
  for(int j=0;j<n;j++){g[j].stub=stub; g[j].body.assign(&wire[j*B],&wire[j*B]+len[j]); g[j].head.resize(1024); g[j].head.resize(fn<size_t(const u8*,u8*,const u8*,const u8*,u8*)>(PAY,"test_head")(&g[j].hd[0],&table[0],&stub[0],&g[j].body[0],&g[j].head[0]));}}
 int check(int j){u8 pc[112],h[1024]; u64 n; return !!fn<int(const u8*,u8*,const u8*,const u8*,size_t,u8*,u8*,u64*)>(PAY,"test_check")(&g[j].hd[0],&table[0],&g[j].stub[0],&g[j].body[0],g[j].body.size(),pc,h,&n);}
 int open(int j){return !!fn<int(const u8*,u8*,const u8*,const u8*,size_t)>(PAY,"test_open")(&g[j].hd[0],&table[0],&g[j].stub[0],&g[j].head[0],g[j].head.size());}};
static By proof(1<<20); static long sites; static long close(std::vector<Listed>&l,int any=0,int threads=8){return items_close(l.size(),&l[0],threads,any,&proof[0],proof.size(),&sites);}
static int fails(Listed x){return !!item_fails(&x);} static void flip(By&b,size_t n=0){b[rand()%(n?n:b.size())]^=1<<rand()%8;}
static void block(const char*name,std::vector<Listed> l){long n=close(l); printf("%s: %ld sites, %ld B, refused %d\n",name,sites,n,n<0||items_verify(l.size(),&l[0],&proof[0],n,8));}
static int forced(std::vector<Listed> l){long n=close(l,1); return n>0&&!items_verify(l.size(),&l[0],&proof[0],n,8);}

static void groups(const std::string&data,Listed cap){Octet ring[2]={Octet(data+"/ring0",8),Octet(data+"/ring1",8)},one(data+"/k256",1); int W=one.W,bad=0,differ=0,tries=0,taken=0;
 for(auto&o:ring){o.prove(); for(int j=0;j<8;j++)bad+=o.check(j)+o.open(j)+fails(o.g[j].item(0))+fails(o.g[j].item(1)); bad+=fails(o.g[0].item(0,1))+fails(o.g[0].item(1,1));} printf("two octets, p = 0 and 1: refusals by Check, Open, full items, the 18 types of head and the anchor check: %d\n",bad);
 auto lie=[&](const char*name,std::function<void(By&,int)> f){one.prove(f); printf(" %s: refused by Check %d, by the full item %d\n",name,one.check(0),fails(one.g[0].item(0)));}; u64 last; memcpy(&last,&one.g[0].wit[224],8); puts("false witnesses of a group:");
 lie("another root under ca",[&](By&w,int){w[W-72]^=1;}); lie("an anchor past the last one approved",[&](By&w,int){u32 l=last+1; memcpy(&w[W-8],&l,4);}); lie("(the last anchor approved)",[&](By&w,int){memcpy(&w[W-8],&last,4);});
 {Octet o=ring[1]; for(auto&x:o.g)x.tables=&o.table[o.H]; o.prove([&](By&w,int j){w[W-104]^=j==5;}); printf(" a group of an octet with a salt of its own: refused by Check %d, Open %d, the full item %d, the head %d; the others refused %d\n",o.check(5),o.open(5),fails(o.g[5].item(0)),fails(o.g[5].item(1)),o.check(0)+o.check(7));}
 for(int i=0;i<400;i++,tries++){Octet&o=ring[i&1]; int j=rand()%8; Group&x=o.g[j],keep=x; int kind=i/2%4; if(kind<2)flip(x.head); else if(kind<3)flip(x.body,i%16<8?600:0); else x.stub[i%16<8?420+rand()%2:rand()%60]^=1<<rand()%8;
  int a=kind==2?o.check(j):o.open(j),b=fails(x.item(kind!=2)); differ+=a!=b; taken+=!a; x=keep;} printf("changes to a head, a body or d1: %d, taken %d, items that differ from Open or Check %d\n",tries,taken,differ); taken=tries=0;
 for(int kind=0;kind<2;kind++)for(auto&o:ring)for(int i=0;i<7;i++,tries++){Group x=o.g[i==6]; if(i<2)x.checked[624+63*i]^=1; if(i==2)x.checked[16]^=1; if(i==3)x.salt[31]^=1; if(i==4)x.checked[688]=0; if(i==5)x.checked[688]=2; taken+=!fails(x.item(kind,1));}
 printf("false roots, anchors, salts and bits in the anchor check: %d, taken %d\n",tries,taken); Listed h=ring[1].g[0].item(1,1),p=ring[1].g[0].item(0,1),q=ring[1].g[0].item(0);
 printf("bits of the calls' inputs that can change alone: head with the anchor check %ld of all, full item with the check on %ld and off %ld of 300\n",item_loose(&h,0),item_loose(&p,300),item_loose(&q,300));
 auto&g=ring[1].g; block("a head alone",{g[3].item(1)}); block("a head with the anchor check alone",{h}); block("a group with its approval alone",{p}); block("a group alone",{g[7].item(0)});
 std::vector<Listed> l={cap,p,g[1].item(0),ring[0].g[0].item(0),ring[0].g[1].item(0)}; for(int j=2;j<8;j++)l.push_back(g[j].item(j<6?0:1)),l.push_back(ring[0].g[j].item(1)); l.push_back(ring[0].g[0].item(1,1)); block("a cap, stacked full items and heads",l);
 taken=0; for(int i:{1,2,5,9,17}){auto m=l; Group x=i==1?g[0]:i==2?g[1]:i==5?g[2]:i==9?g[4]:ring[0].g[0]; if(i==1||i==17)x.salt[0]^=1; else flip(x.body); m[i]=x.item(m[i].kind,i==1||i==17); taken+=forced(m);} printf("block proofs forced on a false full item or anchor check: 5, taken %d\n",taken);}

// A node as a top item: its rows against Check, on the body as it is and on changed bodies
static void top(const char*name,Listed x,std::function<int(const u8*)> check,std::function<void(int)> alter){By b(x.body,x.body+x.nb); x.body=&b[0]; int differ=0,taken=0,other=0; printf("%s: refused by Check %d, by the rows %d;",name,check(&b[0]),fails(x));
 for(int i=0;i<100;i++){size_t at=rand()%(i<40?600:b.size()); b[at]^=4; int a=!!check(&b[0]); differ+=a!=fails(x); taken+=!a; b[at]^=4;} for(int i=0;i<8&&alter;i++)alter(i),other+=!fails(x),alter(i);
 printf(" of 100 changed bodies, taken %d, rows that differ from Check %d; changed records taken %d; loose bits %ld of 300\n",taken,differ,other,item_loose(&x,300)); block(" alone",{x}); b[70000]^=1; printf(" forced on a false body: taken %d\n",forced({x}));}
static void nodes(const World&w,const char*contents,const std::string&others){static Nd r; static NBody*b; auto check=[&](size_t n){return [&,n](const u8*p){int bad; open_node(&r,p,n,b,&bad); return bad;};};
 auto alter=[&](int i){if(i<4)r.a[i]=kx(r.a[i],K1); else if(i<5)r.y[0]=kx(r.y[0],K1); else if(i<6)r.pj[0]^=128; else r.d[i<7?0:5][63]^=1;}; auto f=read_file(others); // a node's batch, values and body, for each depth
 for(size_t o=0;o<f.size();){Batch x; Values v; u32 n; memcpy(&x,&f[o],sizeof x); memcpy(&v,&f[o+=sizeof x],sizeof v); memcpy(&n,&f[o+=sizeof v],4); derive_batch(x,&r); place_values(&r,v); Listed t={3,0,0,0,0,&f[o+4],n}; t.library=&nd_tops; t.record=(Rec*)&r;
  top(("a four-slot node at depth "+std::to_string(x.depth)+", position "+std::to_string(v.position)).c_str(),t,check(n),alter); o+=4+n;}
 static Stored e; FILE*in=fopen(contents,"rb"); fread(&e,sizeof e,1,in); By hd(STATEMENT,STATEMENT+784),out(1<<18); jc c={&hd[0],STATEMENT,e.c.stub,e.c.approval,e.body,e.nb,e.approval,e.na}; void*ch[1][4]={{fn<void*(const jc*)>(MERGE,"nd_leaf")(&c)}}; const jc*cs[1][4]={{&c}}; const u8*bs[1][4]={}; size_t nb[1][4]={},len; u8*body[1]={&out[0]};
 jn o={}; o.ty=3; int bad=fn<decltype(nd_merge)>(MERGE,"nd_merge")(1,ch,cs,bs,nb,&o,body,&len,1); void*rec=fn<decltype(nd_node)>(MERGE,"nd_node")(&o,ch[0]); Listed t={3,0,0,0,0,&out[0],len}; t.library=dlsym(MERGE,"nd_tops"); t.record=rec;
 top("a one-slot node over a content",t,[&](const u8*p){return bad||fn<decltype(nd_check)>(MERGE,"nd_check")(rec,p,len);},0); e.c.stub[421]^=1; printf(" on a content with another d1, Derive passes: %d\n",!!fn<void*(const jc*)>(MERGE,"nd_leaf")(&c));}

int main(int c,char**v){std::string lib=v[1]; types_init(lib,v[2],v[3]); folds_init(); content_init(lib); p_init(1,2048,NODE->mu*NODE->nb); Shape s(atoi(v[7]),atoi(v[8])); static Witness t; world_file(v[5],t.w,0); World world=t.w; Array a(s.calls,s.groups); Format f(s,a);
 PAY=library(lib+"/libpaytest_M_256.so"); APP=library(lib+"/libap.so"); fn<void(const u8*)>(PAY,"pay_init")(CHAIN); fn<void(const u8*,const u8*)>(APP,"ap_init")(CHAIN,MATRIX); By tables(fn<size_t(u8*)>(PAY,"test_tables")(0)); fn<size_t(u8*)>(PAY,"test_tables")(&tables[0]);
 static CapForm form; cap_form(f,a,form); MERGE=library(lib+"/merge/libnd_M_256.so"); {u32 a,caps[3]; u8 bits[8]; fn<decltype(nd_init)>(MERGE,"nd_init")(CHAIN,&a,bits,caps);} items_init(&form,&tables[0],tables.size(),CONTENT->z.ty,STATEMENT,&nd_tops,dlsym(MERGE,"nd_tops")); if(!strcmp(v[4],"programs"))return items_write(v[9]),0;
 Records r; derive_all(world,r); By body(f.body()+64); Stub stub; u8 seed[32]={3}; pick_all(t); int bad=prove(s,f,t,r,seed,stub,&body[0]);
 static CapRecord rec; bad|=cap_record(s,f,world,r,stub,rec); Listed cap={2,0,0,0,0,&body[0],f.body()}; cap.cap=&rec; int n=world.contents.size();
 std::vector<Group> g(n); FILE*in=fopen(v[6],"rb"); static Stored e; std::vector<Listed> l={cap}; for(int i=0;i<n;i++){fread(&e,sizeof e,1,in); Group&x=g[i]; x.hd.assign(STATEMENT,STATEMENT+784); x.stub.assign(e.c.stub,e.c.stub+422); x.head.assign(e.head,e.head+e.nh); x.body.resize(1); memcpy(x.salt,e.salt,32); x.anchor=e.anchor; x.anchored(ROOT); l.push_back(x.item(1,!world.slips[i].named));}
 if(!strcmp(v[4],"run")){std::vector<double> m[3]; long len; for(int i=0;i<atoi(v[9]);i++){double x=now(); len=close(l,0,1); m[0].push_back(now()-x); x=now(); bad|=cap_record(s,f,world,r,stub,rec); m[1].push_back(now()-x); x=now(); bad|=items_verify(l.size(),&l[0],&proof[0],len,1); m[2].push_back(now()-x);}
  printf("%d heads and a cap of the shape (%d, %d): %ld sites, block proof %ld B; refused %d\n",n,s.contents,s.cards-1,sites,len,bad); for(auto&x:m)std::sort(x.begin(),x.end()); int k=m[0].size()/2; fprintf(stderr,"block proof: prover %.0f, the cap's record %.1f, verifier %.1f\n",m[0][k],m[1][k],m[2][k]); return 0;}
 items_describe(); printf("honest cap: prover and record %d, verifier %d, rows %d; Check makes %d calls\n",bad,verify(s,f,world,r,stub,&body[0]),item_fails(&cap),f.calls); int differ=0,taken=0,tries=0,seen=0;
 auto same=[&]{int x=verify(s,f,world,r,stub,&body[0]),y=item_fails(&cap); differ+=x!=y; taken+=!x; seen|=x; tries++;}; By keep=body;
 for(int i=0;i<=CAP_ROUNDS;i++)for(int k=0;k<(i<CAP_ROUNDS?8:120);k++){size_t at=f.at[i]+rand()%(f.at[i+1]-f.at[i]); body[at]^=1<<rand()%8; same(); body[at]=keep[at];}
 printf("changes to the cap's body: %d, taken %d, verdicts that differ in any test %d, mask of the tests that failed %x\n",tries,taken,differ,seen); printf("bits of the calls' inputs that can change alone: %ld of 300\n",item_loose(&cap,300));
 block("the cap alone",{cap}); block("the cap and its heads",l); long len=close(l); taken=tries=0; for(int i=0;i<60;i++,tries++){By p=proof; flip(p,len); taken+=!items_verify(l.size(),&l[0],&p[0],len,8);}
 for(int i=0;i<60;i++,tries++){u8&x=((u8*)&rec)[rand()%sizeof rec]; x^=1; taken+=!items_verify(l.size(),&l[0],&proof[0],len,8); x^=1;} printf("changes to the block proof or to the cap's record: %d, taken %d\n",tries,taken);
 groups(v[2],cap); nodes(world,v[6],std::string(v[2])+"/../w910.0.nodes"); differ=taken=tries=seen=0; int took=0; auto fault=[&](std::function<void(Witness&)> lie){t.w=world; pick_all(t); lie(t); prove(s,f,t,r,seed,stub,&body[0]); cap_record(s,f,world,r,stub,rec); same(); took+=forced(l);};
 fault([](auto&t){t.w.cards[1].v.nv[0]=kx(t.w.cards[1].v.nv[0],K1);}); fault([](auto&t){t.w.cards[2].path[3][0]^=1;}); fault([](auto&t){t.slips[0].salt[0]^=1;}); fault([](auto&t){t.roots[0][5]^=1;}); fault([](auto&t){t.w.body[60000]^=1;}); fault([](auto&t){t.content[0].slot^=1;});
 printf("caps on false witnesses: %d, taken %d, verdicts that differ %d, forced block proofs taken %d\n",tries,taken,differ,took);}
