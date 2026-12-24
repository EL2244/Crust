// cap_tables.cpp LIB DATA LEAF n cards: writes the cap's static and late equations for that shape, on an indeterminate statement and indeterminate challenges and messages
#include "formal.h"
#include "cap.h"
#include "records.h"
static GroupSink*SLOT_;
void GroupSink::fold(const Equations&q,const KV&){static FoldPoint p; static NodeSum s; static Push e; p.coins=q.coins; K lq[64]; kv2aos(&p.coins.lq,lq); formal_batch(s,1,lq); run_node(*this,e,p,s);
 for(int c=0;c<SLOTS;c++){KV x; u16 h[32]; K g[64]; xq(c,&x,h); put(&x,q.products[c],64,g); e.words(5,0,4*SLOTS-3,g,{});} e.flush(); memcpy(wd[0],e.gate,16*P1_); Y=slot_constant(e); SLOT_=this;}
int main(int,char**v){types_init(v[1],v[2],v[3]); folds_init(); Shape s(atoi(v[4]),atoi(v[5])); Array a(s.calls,s.groups); Statement x={0,0,{},{},s.contents,s.batches}; Rounds r(s,x); Coin c={}; using formal::show; FILE*f=stdout;
 for(int i=1;i<=10;i++){alignas(64) static K m[1024]; words(m,name("sent",i).c_str(),1024); c.m[0]=i; r.challenge(i,c,(u8*)m,0);} for(int i=0;i<LINES;i++)r.z.ex[i]=i,words(r.z.ey[i],name("ey",i).c_str(),2);
 static Equations q; Builder(s,x,r.z,0,c,0,q); K t[64]; words(t,"sel",64); KV rows=planes(t); formal::ROWS=&rows; static K(*A)[GATES]=(K(*)[GATES])big(4096L*2048); K y=fold_gates(a,q,rows,A);
#define F(e) printf("shape " #e " %d\n",s.e);
 F(contents)F(cards)F(batches)F(d0)F(d)F(cb)F(lb)F(card_call)F(octet_call)F(stream_call)F(stream_groups)F(calls)F(card_row)F(content_row)F(content_rows)F(word_row)F(groups)F(ce)F(words)F(oU)F(oV)F(oF)F(oP)F(oOrder)F(oFinal)F(oLive)F(oSize)F(oHeight)F(oPosition)F(cP)F(cG)F(cH)
 printf("shape m3 %d\n",a.m3); for(int k=0;k<12;k++)printf("shape pad%d %d\n",k,s.pad_at[k]); for(int k=0;k<6;k++)printf("shape length%d %d\n",k,LENGTH[k]);
 for(int g=0;g<=a.groups;g++)for(int p=0;p<GATES;p++)if(!kz(A[g][p]))printf("gate %d %d",g,p),show(f,A[g][p]),puts("");
 each_linear(a,q,rows,[&](int g,int p,K w){printf("lin %d %d",g,p),show(f,w),puts("");});
 for(size_t p=0;p<q.patterns.size();p++)for(int l=0;l<26;l++)for(int z=0;z<64;z++)if(K e=kget(q.patterns[p].w+l,z);q.patterns[p].lanes>>l&1&&!kz(e))printf("pattern %zu %d",p,64*l+z),show(f,e),puts("");
 for(int i=0;i<1664;i++)if(K e=kget(q.wide_lin+i/64,i%64);!kz(e))printf("wide %d",i),show(f,e),puts("");
 for(int cl=0;cl<64*GROUPS_TOP;cl++)for(int o=0;o<2;o++)for(int p=0;p<72;p++)if(K e=SLOT_->cell[cl][o][p];!kz(e))printf("cell %d %d %d",cl,o,p),show(f,e),puts("");
 printf("target"); show(f,kx(q.target,y)); puts(""); for(size_t j=0;j<formal::weights.size();j++)for(int i=0;i<64;i++)printf("row %zu %d",j,i),show(f,formal::weights[j].e[i]),puts("");
 // where each committed entry of a row stands among the gates' entries
 TableSizes sizes; table_init(&sizes); alignas(64) static K e[1664]; KV row[26]; for(int i=0;i<ROW;i++)e[i]=k64(i+1); table_lanes(e,row); reorder(row[25].p,16,1); printf("entries"); for(int i=0;i<1664;i++)printf(" %lld",kget(row+i/64,i%64)[0]-1); puts("");
 std::vector<int> data(sizes.groups),weight(sizes.groups); table_positions(&data[0],&weight[0]); printf("ints data"); for(int g:data)printf(" %d",g); printf("\nints weight"); for(int g:weight)printf(" %d",g); puts(""); formal::legend(f);}
