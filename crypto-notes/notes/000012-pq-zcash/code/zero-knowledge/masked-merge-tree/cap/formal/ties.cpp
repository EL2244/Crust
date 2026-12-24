// ties.cpp LIB DATA LEAF CONTENTS n: the tables that slots.py checks, against the node's prover, the validator's fold and Check, on n records of each kind at random weights.
// Built on a copy of the engine whose Check records the two sides' difference in each test.
#include "tests.h"
#include "columns.h"
#include "stored.h"
std::vector<std::pair<int,K>> DEFECTS;
enum{CELLS=64*GROUPS_TOP};
struct Cells:CallSink{K w[CELLS][2][72]; void clear(){memset(w,0,sizeof w);} void rate(int cl,int out,const KV*v){K t[64]; kv2aos(v,t); for(int i=0;i<64;i++)w[cl][out][i]=kx(w[cl][out][i],t[i]);}
 void rest(int cl,int out,int k,const K*m,int n){for(int i=0;i<n;i++)w[cl][out][64+k+i]=kx(w[cl][out][64+k+i],m[i]);}};
static Cells A,B; static Push e; static FoldPoint p; static K rounds[3][128],constant;
static void draw_point(){memset((void*)&p,0,sizeof p); for(int k=0;k<VECTORS;k++){Vec x(LENGTH[k]+64); for(K&y:x)y=random_element(); set_vector(p,k,k<4?x:lagrange(x[0],LENGTH[k]));}}
static int moved; static void same_layout(const Rec*c){static std::vector<short> seen[8]; Lay*L=c->ty->get(NODE->G,c); std::vector<short> v(L->dst,L->dst+CELLS),&s=seen[c->ty->id]; for(int q=0;q<NCOLS&&c->ty==NODE;q++)v[L->m[NODE->cp+(q+1)*NODE->dep-1]]=0; /* picks of subroots are terms */ v.insert(v.end(),L->prev,L->prev+CELLS); v.insert(v.end(),L->mf,L->mf+CELLS); if(s.empty())s=v; moved+=s!=v;}
static void tables(const Rec*c,const BatchTables*t,const Values*v){same_layout(c); A.clear(); e.point(p,&A); K lq[64]; kv2aos(&p.coins.lq,lq);
 if(t){static NodeSum*s=zeroed<NodeSum>(); s->~NodeSum(); new(memset((void*)s,0,sizeof*s)) NodeSum(); add_values(*s,*v,K1); add_listing(*s,*t,K1); push_listings(*s,lq); e.kind(NODE->get(NODE->G,c),node_strings()); node_terms(e,*s);}
 else if(c->ty==VO){static const K one[CELLS]={}; static const u8 none[LX]={}; e.kind(VO->get(NODE->G,0),{}); e.frame(K1,one,none);}
 else{static ContentSum*s=zeroed<ContentSum>(); static ContentTables*y=zeroed<ContentTables>(); memset((void*)s,0,sizeof*s); auto*r=(const LRec*)c; add_content(*s,*y,r,K1); push_content(*s,*y,lq,lq); e.kind(CONTENT->get(NODE->G,r),content_strings()); content_terms(e,*s);
  column_terms(e,[&](int q,int i){return ((K*)r->cw)[68*(CONTENT->cb+1)*q+i];},[&](int q,int i){return load16(((AW*)r->aw)->w[q]+i);});} e.flush(); Gradients::rounds(e,rounds,constant);}
static bool same_as_prover(const Rec*c){B.clear(); B.run(&p.coins,c,GROUPS_TOP); return !memcmp(A.w,B.w,sizeof A.w)&&kz(kx(B.Y,constant))&&(!c->ty->nw||!memcmp(B.wd[0],e.gate,16*P1_));}
// the sum in the lemma on folds
static bool same_as_fold(const Rec*c){Vec x2=vector_of(p,1),x3=vector_of(p,2),x4=vector_of(p,3),x5=vector_of(p,4),x6=vector_of(p,5); std::reverse(x4.begin(),x4.end()); K s=x4[PU_],u[3][2]; for(int k=0;k<3;k++)for(int o=0;o<2;o++)u[k][o]=dot(rounds[k],&x4[72*o],72);
 for(int cl=0;cl<CELLS;cl++){int j=cl/64,a=cl%64; K r=sm(x2[1+j],x3[X_WA+a]),t=kx(sm(x5[4*j],dot(A.w[cl][0],&x4[72],72)),sm(x5[4*j+3],dot(A.w[cl][1],&x4[0],72))); for(int k=0;k<3;k++)t=kx(t,sm(r,kx(sm(x5[4*j+k],u[k][0]),sm(x5[4*j+k+1],u[k][1])))); s=kx(s,sm(t,x6[a]));}
 s=kx(s,sm(x6[0],kx(sm(x5[NODE->gps],dot(e.gate,&x4[0],P1_)),sm(x5[0],sm(constant,x4[P1_]))))); fold_at(&p); return kz(kx(s,fold(&p,c)));}
// On a random body, with the weights of digests and ties set to 0, the equations add up to Check's differences, each under the weight of its equation
static bool same_as_check(Nd*r,const BatchTables&t,const Values&v){NT&T=*NODE; static NBody*b=T.alloc(); static std::vector<u8> body; body.resize(bio<2>(T,r,b,0)); for(u8&x:body)x=rand(); DEFECTS.clear(); int bad; open_node(r,body.data(),body.size(),b,&bad);
 k0(p.coins.UF+1); SC(&p.coins,sLT)=K0; for(int s=0;s<4;s++)SC(&p.coins,sUS+s)=K0; tables(r,&t,&v); K s=constant,lq[64]; Lay*L=T.get(T.G,r); kv2aos(&p.coins.lq,lq); static u64 in[CELLS][25]; memset(in,0,sizeof in); for(int i=0;i<T.nc;i++)memcpy(in[L->m[i]],b->In[i],200);
 for(int cl=0;cl<CELLS;cl++)for(int o=0;o<2;o++){u64*x=in[cl]; if(o)kp(x); K y[72]; for(int i=0;i<68;i++)y[i]=kfromb(((u16*)x)[i]); memcpy(y+68,x+17,64); s=kx(s,dot(y,A.w[cl][o],72));}
 static KV row[WM][26],g[4],w[4]; T.wide(r,b,row); gates(row[0],ALL,g); load(e.gate,GATES,w); s=kx(s,dotk(g,w,4)); for(int i=4;i<20;i++){K h=kget(row[0]+25,i); for(int j=0;j<(i&15);j++)h=sm(h,h); s=kx(s,sm(h,SC(&p.coins,sL4)));}
 std::vector<K> weight; auto c=[&](int i){weight.push_back(SC(&p.coins,i));}; for(int k=0;k<SLOTS;k++){c(sLA+5*k); c(sLA+5*k+2); if(!k)c(sLW); c(sLA+5*k+3); c(sLA+5*k+4);} for(int i:{sLA+40,(int)sOM,sLA+41,sLA+42,sLA+43,(int)sL4})c(i); weight.insert(weight.end(),lq,lq+NCOLS);
 if(weight.size()!=DEFECTS.size())return 0; for(size_t i=0;i<weight.size();i++){if(kz(DEFECTS[i].second))return 0; s=kx(s,sm(weight[i],DEFECTS[i].second));} return kz(s);}
// U: ties on the wide row, selectors of rounds, and the bits of hints under powers of squaring
static bool same_u(Nd*r){NT&T=*NODE; expand(r); ucl=0; ufold(T,r,&CC); K la[64],lb[192],ul[64],uz[64],wg[64],wide; kv2aos(&r->LA,la); for(int h=0;h<3;h++)kv2aos(r->LB+h,lb+64*h); kv2aos(&CC.wb,ul); kv2aos(&CC.uz,uz); wide=sm(sm(la[0],lb[T.gps]),SC(&CC,sLT)); K phase=K0; bool ok=1;
 for(int j=0;j<T.G;j++)for(int s=0;s<4;s++)phase=kx(phase,sm(sm(ul[j],lb[4*j+s]),SC(&CC,sUS+s))); phase=sm(phase,dotk(&CC.wa,&r->LA,1));
 for(int i=0;i<KK;i++){K u=sm(wide,sm(ul[32+i/64],uz[i%64])),got=kget(UC_+i/64,i%64); if(i>=1600&&i<1604)u=kx(u,kg(phase,1<<i-1600)); if(i>=1600)got=kx(got,kget(RD_[0],i%64));
  if(i>=1604&&i<1620||i>=1624)for(int b=0;b<128;b++){K x=basis(b); for(int j=0;j<(i&15);j++)x=sm(x,x); u=kx(u,sm(sm(x,SC(&CC,i<1620?sL4:sLP)),sm(la[b%64],lb[4*T.G+b/64])));} ok&=kz(kx(u,got));} return ok;}
int main(int,char**v){types_init(v[1],v[2],v[3]); folds_init(); content_init(v[1]); p_init(1,2048,NODE->mu*NODE->nb); int n=atoi(v[5]),good[9]={}; FILE*f=fopen(v[4],"rb"); static Stored s; static LRec c; static Nd r; static BatchTables t; LBody*b=CONTENT->alloc(); static u8 z[1<<18];
 for(int i=0;i<n;i++){draw_point(); tables(&VO->r,0,0); good[0]+=same_as_prover(&VO->r); good[1]+=same_as_fold(&VO->r);
  fread(&s,sizeof s,1,f); derive_content(s.c,&c); memcpy(z,s.body,s.nb); memcpy(z+s.nb,s.approval,s.na); CONTENT->unwire(&c,b,z,s.nb+s.na); CONTENT->check(&c,b); tables(&c,0,0); CONTENT->check(&c,b); good[2]+=same_as_prover(&c); good[3]+=same_as_fold(&c);
  Batch x; for(size_t k=0;k<sizeof x;k++)((u8*)&x)[k]=rand(); x.depth=2*(i%5); derive_batch(x,&r); Values y; for(K&a:y.nv)a=random_element(); y.omega=random_element(); y.position=rand()%(1<<x.depth); batch_tables(t,&r); good[7]+=same_u(&r); place_values(&r,y);
  tables(&r,&t,&y); good[4]+=same_as_prover(&r); good[5]+=same_as_fold(&r); good[6]+=same_as_check(&r,t,y);}
 printf("tables equal the prover's, entry by entry: void %d, content %d, node %d of %d\nthe sum of the lemma on folds equals the validator's fold: void %d, content %d, node %d of %d\n",good[0],good[2],good[4],n,good[1],good[3],good[5],n);
 printf("on random bodies a node's equations give the differences in Check's 55 tests: %d of %d\nU is the ties, the selectors and the hints: %d of %d\nrecords that change the layout of calls: %d\n",good[6],n,good[7],n,moved);}
