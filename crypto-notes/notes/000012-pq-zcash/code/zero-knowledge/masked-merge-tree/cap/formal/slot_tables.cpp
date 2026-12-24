// slot_tables.cpp LIB DATA LEAF void|content|node: writes the gate weights of a slot that holds that kind of child, on an indeterminate record and indeterminate weights
#include "formal.h"
#include "cap.h"
#include "columns.h"
#include "records.h"
void GroupSink::fold(const Equations&,const KV&){}
struct Void{template<class E> static void terms(E&e){static const K one[64*GROUPS_TOP]={}; static const u8 none[LX]={}; e.frame(K1,one,none);}};
int main(int,char**v){types_init(v[1],v[2],v[3]); folds_init(); std::string kind=v[4]; static FoldPoint p; static GroupSink S; static Push e; Coin c={}; c.m[0]=10; cx(&c,&p.coins,12288); cx(&c,&p.coins.lf,1024,20); K lq[64]; kv2aos(&p.coins.lq,lq); using formal::show; Ty*y=VO; std::vector<String> strings;
 if(kind=="node"){static NodeSum s; formal_batch(s,0,lq); Values x; words(x.nv,"sw.nv",SLOTS); x.omega=var("sw.omega"); add_values(s,x,K1); run_node(S,e,p,s); y=NODE; strings=node_strings();}
 if(kind=="content"){static ContentSum s; formal_content(s,lq); e.point(p,&S); e.kind(CONTENT->get(NODE->G,0),strings=content_strings()); content_terms(e,s); y=CONTENT;
  column_terms(e,[](int q,int p){return var(name("g.column",q,p));},[](int q,int i){return var(name("a.column",q,i));});}
 if(kind=="void")e.point(p,&S),e.kind(VO->get(NODE->G,0),{}),Void::terms(e); e.flush();
 for(int cl=0;cl<64*GROUPS_TOP;cl++)for(int o=0;o<2;o++)for(int g=0;g<72;g++)if(K w=S.cell[cl][o][g];!kz(w))printf("cell %d %d %d",cl,o,g),show(stdout,w),puts("");
 for(int g=0;g<P1_;g++)if(!kz(e.gate[g]))printf("wide %d",g),show(stdout,e.gate[g]),puts(""); printf("target"); show(stdout,slot_constant(e)); puts("");
 K u[3][128],t; Gradients::rounds(e,u,t); for(int k=0;k<3;k++)for(int g=0;g<72;g++)printf("gate %d %d",k,g),show(stdout,u[k][g]),puts("");
 auto list=[](const char*n,int count,auto f){printf("ints %s",n); for(int i=0;i<count;i++)printf(" %d",(int)f(i)); puts("");}; Lay*L=y->get(NODE->G,0); list("cells",y->nc,[&](int i){return L->m[i];});
 for(auto&s:strings)list("string",4,[&](int i){return i<1?s.first:i<2?s.blocks:i<3?s.extra:s.wide;}),printf("shape string%d %d\n",&s-&strings[0],s.first);
 for(int k=0;k<3;k++){Vec x=vector_of(p,k); for(int i=1;i<LENGTH[k];i++)printf("row %d %d",k,i),show(stdout,x[i]),puts("");} for(int k=0;k<6;k++)printf("shape length%d %d\n",k,LENGTH[k]);
 NT&T=*NODE; QT&Q=*CONTENT;
#define F(n,e) printf("shape " n " %d\n",(int)(e));
 F("cb",T.cb)F("dep",T.dep)F("cp",T.cp)F("cw",T.cw)F("nc0",T.nc0)F("chd",T.chd)F("N2",T.N2)F("NQ",T.NQ)F("ng",T.ng)F("za",T.za)F("NZ",NZ)F("column",T.wc.L) for(int i=0;i<8;i++)printf("shape bytes%d %d\nshape blocks%d %d\n",i,T.w[i].L,i,T.w[i].B);
 static u8 a[1<<18],b[1<<18]; F("group_wire",Q.f->wire(a,b,0))F("approval_wire",Q.z.len-112) formal::legend(stdout);}
