// test_families.cpp (-DTEST; linked with prover.cpp) trials files.. : does the proof enforce each family of constraints?
// A trial plants a few faults while the rows are filled in, lets the fill carry them on, and moves the statement's roots and commitments after them.
// For each family we keep a trial that breaks it alone. The prover is then forced on those rows: Check must refuse, and must accept once the family is left out.
// test.sh builds it on a copy of builder.h in which every hash call reports to fault_call.
typedef unsigned long fault_word; static void fault_call(fault_word*state,int lanes,int out);
#include "circuit.cpp"
#include <random>
extern "C"{void pay_init(const u8*); int pay_prove(const void*,const void*,const u8*,u8*,u8*,int); int pay_check(const void*,const u8*,const u8*);}
enum{STEP,CALL_,AFTER,WITNESS,PORT,FEWER,CLEAR};      // a bit flipped after a step of the fill, in a word that it wrote; at the input or output of a hash call; in the finished rows; in the witness; in a port. FEWER lowers R by one; CLEAR zeroes one bit in all the words of a step
struct Fault{int kind; long at,word; int bit;};
struct Trial{int file,follow; std::vector<Fault> f;};
static const Trial*now_; static long calls,ncalls; static std::mt19937_64 rng(1); static long pick(long n){return rng()%n;}
static void fault_call(fault_word*s,int lanes,int out){long c=2*calls+out; calls+=out; if(now_)for(auto&x:now_->f)if(x.kind==CALL_&&x.at==c)s[x.word%25*lanes+x.word/25%lanes]^=1ULL<<x.bit;}
static std::vector<Stm*> S; static std::vector<Wit*> W; static std::vector<std::vector<long>> wrote; static Stm s; static Wit w; static Ports p; static u64*R_; static const long CELL=128L*26*64,ALL=CELL*BETA;
template<class T> static T*load(const char*b,const char*x){T*o=(T*)aligned_alloc(64,sizeof(T)+63&~63UL); FILE*f=fopen((std::string(b)+x).c_str(),"rb"); if(!f||fread(o,1,sizeof*o,f)!=sizeof*o)DIE("file %s",b) fclose(f); return o;}
static void hooks(){      // which words each step writes, seen on rows of zeros and of ones; then a hook after every step
 S_=S[0];W_=W[0];P_=&p; pubs(S_,PUB); wrote.resize(PG.size()); std::vector<u64> old(ALL);
 for(int fillw=0;fillw<2;fillw++){memset(R_,-fillw,8*ALL); for(size_t k=0;k<PG.size();k++){memcpy(old.data(),R_,8*ALL); PG[k](); for(long i=0;i<ALL;i++)if(old[i]!=R_[i])wrote[k].push_back(i);}}
 memset(R_,0,8*ALL);
 for(size_t k=0;k<PG.size();k++){auto f=PG[k]; PG[k]=[f,k]{if(!k)calls=0; f(); if(now_)for(auto&x:now_->f)if(x.at==(long)k){if(x.kind==STEP)R_[x.word]^=1ULL<<x.bit; if(x.kind==CLEAR)for(long i:wrote[k])R_[i]&=~(1ULL<<x.bit);}};}
 PG2.push_back([]{ncalls=calls; if(now_)for(auto&x:now_->f){if(x.kind==AFTER)R_[x.word]^=1ULL<<x.bit; if(x.kind==PORT)((u64*)P_)[x.word]^=1ULL<<x.bit;}});}
static void follow(){      // the attacker chooses the chain: commitments, the note root and the subroots take the values that the rows reach
 for(int j=0;j<NI_;j++){u64 c[8]; for(int l=0;l<8;l++)c[l]=LN(VO[j],17+l); memcpy(s.cm[j],c,OM); if(w.in[j].re&1)for(int l=0;l<8;l++)s.rt[l]=LN(TOPB[j],17+l);}
 static V y[NSY][8]; for(int h=HB+1;h<BETA;h++)for(int a=0;a<64;a++){if(a%8==0)syms(h,RG_-1,3,a,1<<yOa,y); u32 f=(64*(h-HB-1)+a)%KS; u64 x=RW[GR(h,RG_,0)][22][a]>>DB_;
  if(RW[GR(h,RG_,2)][0][a]>>63&&f<s.e&&x<s.R[f][9])for(int l=0;l<8;l++)s.R[f][10+8*x+l]=y[l<2?yOa:l<4?yOb:yOc][l][a&7];}}
static std::vector<int> run(const Trial&t){now_=&t; s=*S[t.file]; w=*W[t.file]; for(auto&x:t.f){if(x.kind==WITNESS)((u64*)&w)[x.word]^=1ULL<<x.bit; if(x.kind==FEWER&&*s.sl>2)--*s.sl;}
 fill(&s,&w,&p); if(t.follow)follow(),fill(&s,&w,&p); std::vector<int> bad; chk(&s,&p,&bad); return bad;}
static Fault draw(){int k=pick(40),b=pick(3)?pick(64):pick(2)?63-pick(2):pick(4); k=k<36?k%4:k<38?PORT:k<39?FEWER:CLEAR;
 if(k==PORT)return{k,0,pick(2*NPW),b}; if(k==FEWER)return{k,0,0,0}; if(k==CLEAR)return{k,pick(PG.size()),0,b}; if(k==WITNESS&&!pick(8))return{k,0,offsetof(Wit,tp)/8+5,(int)pick(32)};
 if(k==STEP)for(;;){long i=pick(PG.size()); if(wrote[i].size())return{k,i,wrote[i][pick(wrote[i].size())],b};}
 if(k==CALL_)return{k,pick(2*ncalls),pick(200),b};
 if(k==AFTER){long g=pick(2)?GR(HB+1+pick(BETA-HB-1),RG_-pick(4)/3,pick(4)):pick(NGR); return{k,0,(g*26+(pick(8)?pick(26):25))*64+pick(64),b};}
 long o=pick(3)?offsetof(Wit,in)+pick(NI_)*sizeof(Inp)+(pick(2)?pick(offsetof(Inp,sib)):offsetof(Inp,r)+pick(KS)*sizeof(Read)+(pick(2)?pick(16):pick(sizeof(Read)))):pick(offsetof(Wit,in)); return{k,0,o/8,pick(2)?b:int(o/4%2*32+pick(3))};}
static Fault after_writer(long word,int bit){std::vector<long> k; for(size_t i=0;i<PG.size();i++)if(std::count(wrote[i].begin(),wrote[i].end(),word))k.push_back(i); return k.empty()?Fault{AFTER,0,word,bit}:Fault{STEP,k[pick(k.size())],word,bit};}
static Fault aim(int f){      // a bit that an equation of family f reads, flipped after a step that wrote its word
 std::vector<u32> e; for(u32 i=0;i<CI.ne;i++)if(CI.efam[i]==f&&e1[i]>e0[i])e.push_back(i); if(e.empty())return draw();
 u32 q=e[pick(e.size())]; End&x=CI.E[e0[q]+(pick(2)?0:pick(e1[q]-e0[q]))]; auto&P=CI.xp[x.pat]; Piece z=P[pick(P.size())]; int b=z.src+pick(z.mode==pBC?1:z.len); long word=(GR(x.h,x.i,x.s)*26L+b/64)*64+x.a; return after_writer(word,b%64);}
static std::vector<Fault> shaped(){      // in the rows of one read: a carry moved by one place; two subroots picked past the last; the first subroot picked on an idle read. Elsewhere: a nonzero inverse of 0 in an idle row of S-boxes; value added to an input and to the running sum; a bit of the key's copy for the extractor; another key under a nullifier
 if(!pick(4)){Cell c=ar(29); return{{AFTER,0,(GR(c.h,c.i,c.s)*26L+8+pick(8))*64+c.a,(int)pick(64)}};}
 if(!pick(4)){int b=pick(51); return{{WITNESS,0,long(offsetof(Wit,in)+pick(NI_)*sizeof(Inp)+offsetof(Inp,v))/8,b},{WITNESS,0,offsetof(Wit,sm)/8,b}};}
 if(!pick(4)){Cell c=YB[pick(NI_)]; return{after_writer((GR(c.h,c.i,c.s)*26L+pick(4))*64+c.a,pick(64))};}
 if(CI.O.size()&&!pick(4)){Om&o=CI.O[pick(CI.O.size())]; return{{AFTER,0,(GR(o.h,o.i,o.s)*26L+25)*64+pick(16),TH_}};}
 long h=HB+1+pick(BETA-HB-1),a=pick(64),k=pick(3),l=pick(k?5:8); int j=pick(62); auto at=[&](int row,long lane,int bit){return Fault{AFTER,0,(GR(h,RG_,row)*26+lane)*64+a,bit};};
 if(!k)return{at(1,16+l,j),at(1,16+l,j+1),at(1,l,j+1),at(1,8+l,j+1)}; if(k==1)return{at(2,1+l,j),at(2,1+l,j+1),at(2,9+l,j+1),at(2,17+l,j+1)};
 std::vector<Fault> v={at(2,1,0)}; for(int i=1;i<=TN_;i++)v.push_back(at(2,9+i/64,i%64)); return v;}
static Fault beside(Fault f){if(f.kind==STEP){f.word=wrote[f.at][pick(wrote[f.at].size())]; return f;} if(f.kind!=AFTER)return draw(); long a=f.word%64,g=f.word/64/26; if(pick(2))g=g/32/4*128+pick(4)*32+g%32; f.word=(g*26+pick(26))*64+a; if(pick(2))f.bit=pick(2)?f.bit+1&63:pick(64); return f;}      // a second fault in the same strip
int main(int c,char**v){long n=atol(v[1]); for(int i=2;i<c;i++)S.push_back(load<Stm>(v[i],".stm")),W.push_back(load<Wit>(v[i],".wit"));
 pay_init((u8*)S[0]->pid); R_=(u64*)RW; hooks(); for(size_t i=0;i<S.size();i++)if(run({(int)i,1,{}}).size())DIE("honest rows fail")
 size_t F=CI.fam.size(),found=0; std::vector<Trial> alone(F),pair(F); std::vector<long> hits(F);
 for(long i=0;i<n&&found<F;i++){Trial t={(int)pick(S.size()),(int)pick(4)>0,{draw()}};
  if(i>2000&&pick(4)){size_t f=pick(F); while(alone[f].f.size())f=(f+1)%F; int m=pick(8);      // aim at a family that is still missing, or mend a trial that broke one more
   if(m<4)t.f={aim(f)}; else if(m<5)t.f=shaped(); else if(pair[f].f.size())t=pair[f],t.f.push_back(beside(t.f.back()));}
  auto bad=run(t); for(int f:bad)hits[f]++;
  if(bad.size()==1&&alone[bad[0]].f.empty())alone[bad[0]]=t,found++;
  if(bad.size()==2&&t.f.size()<3)for(int f:bad)if(pair[f].f.empty()||!pick(8))pair[f]=t;}
 static u8 B[1<<20],stub[448],ck[32]={5}; int refused=0,taken=0; std::string rest,odd;
 for(size_t f=0;f<F;f++){if(alone[f].f.empty()){rest+=" ["+std::string(CI.fam[f])+"] "+std::to_string(hits[f]); continue;}
  run(alone[f]); pay_prove(&s,&w,ck,stub,B,1); int a=pay_check(&s,stub,B)&~512; DELF=f; pay_prove(&s,&w,ck,stub,B,1); int b=pay_check(&s,stub,B)&~512; DELF=-1;      // bit 512 is Tie, which runs outside this proof
  refused+=!!a; taken+=!b; if(!a||b)odd+=" ["+std::string(CI.fam[f])+"]";}
 printf("families %zu, broken alone %zu: refused %d, taken once the family is left out %d;%s\nbroken only with others (trials):%s\n",F,found,refused,taken,odd.c_str(),rest.c_str()); return !odd.empty();}
