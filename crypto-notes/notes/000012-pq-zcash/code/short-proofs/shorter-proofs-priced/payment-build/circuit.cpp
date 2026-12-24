// circuit.cpp: tables, fill and bit checker of the payment relation (n = 2)
#include "rows.h"
#if SG_>2
#include "signer_searched.h"
#elif SG_==2
#include "signer_pooled.h"
#elif SG_
#include "signer_plain.h"
#else
#include "signer_stock.h"
#endif
namespace circ{
constexpr int NBOX=16*(aW-aX),RB=KS/64; static int nbox,nand; static u8 SEL[NBOX];
static Cell bx(int k,int s=0){return{HB,aX+k/16,2*(k%16),s};}
static void box(int k){Cell c=bx(k),d=bx(k,3); u64 A[25]={},m=-(u64)SEL[k]; for(int l=0;l<17;l++)A[l]=LN(c,l); for(int l=0;l<8;l++)LN(d,l)=A[l]^(m&(A[l]^A[8+l])); half(A,HB,c.a,c.i+1,m<<63); for(int l=0;l<8;l++)LN(c,17+l)=A[l];}
static int nb(){if(nbox==NBOX)DIE("boxes") return nbox++;} static void run(int k){PG.push_back([k]{box(k);});}
struct Al{Cell c;int u;}; static Al al(int n){if((nand&7)+n>8)nand=(nand+7)&~7; int r=nand>>3; Al a={{HB,aX+r/2,0,1+(r&1)},nand&7}; nand+=n; return a;} static u8 AUSE[64][8];
static void mul(Al g,int n){for(int j=0;j<n;j++)AUSE[2*(g.c.a-aX)+g.c.s-1][g.u+j]=1; PG.push_back([g,n]{for(int j=g.u;j<g.u+n;j++)LN(g.c,16+j)=LN(g.c,j)&LN(g.c,8+j);});}
static void cpw(const char*f,Cell d,int l,Cell s,int m,int n){for(int t=0;t<n;t++)Q(f).w(d,l+2*t).is().w(s,m+2*t).def();}
static void zw(Cell d,int l,int n){for(int t=0;t<n;t++)Q("zero fill").w(d,l+2*t).is().def();}
static void pw(const char*f,Cell d,int l,int i,int n,int port=0){for(int t=0;t<n;t++){Q q(f); q.w(d,l+2*t).is(); if(port)q.port(i+t); else q.pub(i+t); q.def();}}
static void tag(Cell d,int t,u64 w,const char*f="tag"){Q(f).w(d,16,1).is().k(PAD(t,w)).def();}
static void vtag(Cell d){Q("value range").a(d,CP(1075,51,13)).is().k(PAD(7,0)).def();}
static void set(Cell d,int p,int n,size_t o,const char*nm){wfree(d,p,n,nm); PG.push_back([=]{const u64*s=(const u64*)((const u8*)W_+o); for(int j=0;j<n;j+=64){int m=std::min(64,n-j); xorb(&LN(d,0),64,p+j,m,s[j/64]&msk(m));}});}
static void gate(Al g,int n,Cell re,int neg,const char*z){for(int t=0;t<n;t+=2){int m=std::min(2,n-t); Q("real bit").w(g.c,g.u+t,m).is().a(re,BC(512,0,64*m)).k(-(u64)neg).def();} mul(g,n); if(z)for(int t=0;t<n;t+=2)Q(z).w(g.c,16+g.u+t,std::min(2,n-t)).end();}
typedef std::function<void(Q&)> Op;
static Op add(Op x,Op y,const char*f="adder in",int n=64,int d=0){Al g=al(1); Piece p=PRE(1024+64*g.u,0,64); u32 e[2]; for(int k=0;k<2;k++){Q q(f); q.w(g.c,8*k+g.u,1).a(g.c,p).is(); (k?y:x)(q); q.end(); e[k]=q.e;} u32 a=e[0],b=e[1]; PG.push_back([=]{u64 x=ev(a,1,0),y=ev(b,1,0); if(HEAL)x=HEAL(a,x),y=HEAL(b,y); u64 c=(x+y)^x^y; LN(g.c,g.u)=x^c;LN(g.c,8+g.u)=y^c;}); mul(g,1); return[=](Q&q){q.a(g.c,CP(64*g.u,d,n)).a(g.c,CP(512+64*g.u,d,n)).a(g.c,PRE(1024+64*g.u,d,n));};} // the sum on bits 0..n-1
static Op num(Cell c,int p,int n){return[=](Q&q){q.a(c,CP(p,0,n));};} static Op pb(int i){return[=](Q&q){q.pub(i);};} static void same(const char*f,Op a,Op b){Q q(f); a(q); q.is(); b(q); q.end();}
#define OW(f) offsetof(Wit,f)
#define OI(f) (o+offsetof(Inp,f))
constexpr int CO=17; // first Out lane of the call cm
static void cw(const char*f,Cell d,int l,Cell cm,int b=0){for(int t=0;t<4;t++){Q q(f); int p=128*t,n=std::min(128,BO-p),e=std::max(0,BO+b-p); if(!b)q.w(d,l+2*t); else{if(n>0)q.a(d,CP(p,0,n)); if(e<128)q.a(d,CP(p+e,e,128-e));} q.is(); if(n>0)q.a(cm,CP(64*CO+p,0,n)); q.k(0,(u64)(t>2)<<56).def();}}
static Cell YB[2],PB0[2],TOPB[2],VO[2],JB[2]; static Al RG[2];
#include "files.h"
static void cell(){int vk=nb(),kd=nb(); set(bx(vk),0,8*VKB,OW(vk),"vk"); if(SG_>2)Q("zero fill").a(bx(vk),CP(400,0,112)).is().def(); zw(bx(vk),VKL,8-VKL/2); tag(bx(vk),1,VKB); run(vk); sig_cross(bx(vk)); cpw("key link",bx(kd),0,bx(vk),17,4); set(bx(kd),512,512,OW(uw),"uw"); tag(bx(kd),2,0); run(kd); Al rc[2]; Op vin[2],vo[2]; std::vector<std::vector<std::pair<Cell,Piece>>> sw[3]; auto lanes=[&](int k,Cell c,int l,int n){while(n--)sw[k].push_back({{c,LL(l++,0,1)}});};
 for(int i=0;i<2;i++){size_t o=OW(in)+i*sizeof(Inp);
  int k[11]; Cell c[11]; enum{ak,nk,pk,ow,cm,k1,k2,y0,y1,w1,w2}; for(int j=0;j<11-2*ZF;j++)c[j]=bx(k[j]=nb()); Cell re=bx(k[y0],3); set(re,512,1,OI(re),"real"); YB[i]=c[y0];
  set(c[ak],0,256,OI(bl),"bl"); zw(c[ak],4,2); cpw("account",c[ak],8,bx(kd),17,4); tag(c[ak],3,0); run(k[ak]);
  vin[i]=num(c[cm],1024,51); set(c[nk],0,256,OI(nk),"nk"); zw(c[nk],4,2); pw("pid",c[nk],8,uPID,2); zw(c[nk],12,2); tag(c[nk],4,0); run(k[nk]);
  cpw("key link",c[pk],0,c[ak],17,4); cpw("key link",c[pk],8,c[nk],17,4); tag(c[pk],5,0); run(k[pk]); set(c[ow],0,256,OI(rcm),"rcm"); zw(c[ow],4,2); cpw("key link",c[ow],8,c[pk],17,4); tag(c[ow],6,0); run(k[ow]);
  cpw("key link",c[cm],0,c[ow],17,4); set(c[cm],512,256,OI(a0),"maker a"); set(c[cm],768,8,OI(j),"maker j"); Q("pid").a(c[cm],CP(776,8,120)).is().pub(uPB).def(); pw("pid",c[cm],14,uPB+1,1); set(c[cm],1024,51,OI(v),"v"); vtag(c[cm]); run(k[cm]);
  for(int j=0;j<2;j++){cpw("kx key",c[k1+j],0,c[j?ow:nk],0,2); zw(c[k1+j],4,2); cw("kx note",c[k1+j],8,c[cm]); tag(c[k1+j],8+j,0); run(k[k1+j]);}
  rc[i]=al(8); cw("c word",rc[i].c,8,c[cm]); gate(rc[i],8,re,0,0); wfree(c[y0],0,256,"kx or s"); {Cell a=c[k1],b=c[k2],y=c[y0]; PG.push_back([=]{for(int l=0;l<4;l++)LN(y,l)=W_->in[i].re&1?LN(a,17+l)^LN(b,17+l):W_->in[i].s[l];});}
  pw("pid",c[y0],4,uPID,2); cpw("y note",c[y0],8,rc[i].c,16,4); cpw("y1 words",c[y1],0,c[y0],0,8); for(int d=0;d<2;d++){Q("y era, tag").w(c[y0+d],16,1).is().pub(uE+d).k(PAD(11,0)).a(re,CP(512,51,1)).def(); run(k[y0+d]); for(int t=0;t<4;t++){Q q(d?"port y1":"port y0"); q.a(c[y0+d],LL(17+2*t,0,2),d); q.dport(8*d+4*i+t);}}
  Al g=al(4); for(int t=0;t<4;t+=2)Q("kx gate in").w(g.c,8+g.u+t).is().w(c[y0],t).w(c[k1],17+t).w(c[k2],17+t).def(); gate(g,4,re,0,"kx gate");
  if(!ZF){for(int t=0;t<4;t+=2)Q("wrap key").w(c[w1],t).is().w(c[k1],17+t).w(c[k2],17+t).def(); cpw("wrap key",c[w2],0,c[ak],0,2); for(int j=0;j<2;j++){zw(c[w1+j],4,2); pw("port nu",c[w1+j],8,tNU,2,1); zw(c[w1+j],12,2); tag(c[w1+j],20+j,i+1); run(k[w1+j]);}
  {Cell a=c[w1],b=c[w2]; PG.push_back([=]{for(int l=0;l<4;l++)P_->wr[i][l]=W_->in[i].re&1?LN(sig_key(),l)^LN(a,17+l)^LN(b,17+l):W_->in[i].wr[l];});} g=al(4); for(int t=0;t<4;t+=2)Q("wrap gate in").w(g.c,8+g.u+t).is().w(sig_key(),t).w(c[w1],17+t).w(c[w2],17+t).port(tWR+2*i+t/2).def(); gate(g,4,re,0,"wrap gate");}
  Cell pv=c[cm]; for(int j=0;j<39;j++){int b=nb(); Cell x=bx(b),d=bx(b,3); if(j)cpw("path link",d,0,pv,17,4); else{PB0[i]=d; cw("leaf",d,0,pv,12); set(d,BO,12,OI(b),"birth");}
   wfree(x,0,1024,"path pair"); PG.push_back([=]{int s=SEL[b]=W_->in[i].dir>>j&1; for(int l=0;l<8;l++)LN(x,8*s+l)=LN(d,l),LN(x,8-8*s+l)=W_->in[i].sib[j][l];}); tag(x,23,j+1,"path tag"); run(b); pv=x;}
  TOPB[i]=pv; RG[i]=g=al(8); for(int t=0;t<4;t++)Q("root gate in").w(g.c,8+2*t).is().w(pv,17+2*t).pub(uRT+t).def(); gate(g,8,re,0,"root gate"); g=al(1); {Q q("dummy v in"); q.w(g.c,8+g.u,1).is(); vin[i](q); q.def();} gate(g,1,re,1,"dummy v");
  g=al(1); Q("dummy era in").w(g.c,8+g.u,1).is().a(PB0[i],CP(BO,0,12)).pub(uE).def(); gate(g,1,re,1,"dummy era"); for(int j:{ak,nk,ow,y0})lanes(1+i,c[j],0,4); lanes(1+i,c[cm],8,4); sw[1+i].push_back({{c[cm],CP(1024,0,51)},{PB0[i],CP(BO,51,12)},{re,CP(512,63,1)}}); JB[i]=c[cm];}
 for(int j=0;j<2;j++){int k=nb(); Cell c=VO[j]=bx(k); vo[j]=num(c,1024,51); lanes(1+j,c,0,8); sw[1+j].push_back({{c,CP(1024,0,51)},{JB[j],CP(768,51,8)}}); set(c,0,512,OW(ka)+64*j,"ow out"); pw("out a",c,8,uA,2); Q("out j, pid").w(c,12).is().pub(uPB).k(j).def(); pw("out j, pid",c,14,uPB+1,1); set(c,1024,51,OW(vo)+8*j,"v out"); vtag(c); run(k); for(int t=0;128*t<BO;t++)Q("out cm").a(c,CP(1088+128*t,0,std::min(128,BO-128*t))).pub(uCM+4*j+t).end();}
 int k=nb(); Cell f=bx(k),d=bx(k,3),pv=f; cpw("plan change",f,0,VO[0],0,4); set(f,512,51,OW(w),"w");set(f,576,56,OW(cap),"cap");set(f,640,56,OW(lmax),"lmax"); Q("plan range").a(f,CP(563,51,13)).a(f,CP(632,120,8)).is().def(); Q("plan range").a(f,CP(696,56,72)).is().def(); zw(f,12,2); tag(f,15,0); run(k);
 for(int j=0;j<3;j++){Cell c=bx(k=nb()); cpw("plan link",c,0,pv,17,4); if(j)cpw("plan input",c,8,rc[j-1].c,16,4); else pw("plan id",c,8,uID,2),zw(c,12,2); tag(c,j?14:15,j?j:1); run(k); pv=c;}
 {Cell c=bx(k=nb()); set(c,0,256,OW(th),"th"); zw(c,4,2); cpw("plan link",c,8,pv,17,4); tag(c,13,2); run(k); for(int t=0;t<4;t++){Q q("port B"); q.w(c,17+2*t); q.dport(tB+t);} if(LK>1)lanes(0,bx(kd),17,8); else lanes(0,bx(vk),LK?17:0,LK?8:VKL),lanes(0,bx(kd),8,8),lanes(0,sig_key(),0,4); lanes(0,c,0,4);lanes(0,f,8,3);}
 for(int j=1;j<3;j++)sw[0].insert(sw[0].end(),sw[j].begin(),sw[j].end()); if(sw[0].size()!=83+LD)DIE("sw") for(int t=0;t<46+LD/2;t++){Q q(t<4?"port tg":"port ce"); for(int x=2*t;x<2*t+2&&x<91+LD;x++){q.w(St(GK,x/17+1),x%17,1,x&1); if(x>7)for(auto y:sw[0][x-8])y.second.dst+=64*(x&1),q.a(y.first,y.second);} q.dport(tTG+t);}
 Op w=num(f,512,51),cap=num(f,576,56),lm=num(f,640,56); for(int j=0;j<3;j++)wfree(d,512+64*j,56,"slack"); PG.push_back([=]{u64 x[3]={LN(f,9)-S_->fee,LN(f,8)-LN(f,9),LN(f,10)-S_->l}; for(int j=0;j<3;j++)LN(d,8+j)=x[j]&msk(56);});
 Op s=add(add(vin[0],vin[1]),pb(uVN)),t=add(add(vo[1],w),pb(uVP)); same("balance",s,t); same("change value",add(vo[0],pb(uFEE)),w); same("fee <= cap",add(pb(uFEE),num(d,512,56)),cap); same("cap <= w",add(cap,num(d,576,56)),w); same("l <= lmax",add(pb(uL),num(d,640,56)),lm);
 for(int b=nbox;b<NBOX;b++)wfree(bx(b),0,1088,"idle"),run(b); for(int r=0;r<2*(aW-aX);r++)for(int u=0;u<8;u++)if(!AUSE[r][u])for(int j=0;j<2;j++)wfree({HB,aX+r/2,0,1+(r&1)},512*j+64*u,64,"idle");
 if(FA)return rcross(); for(int h=HB+1;h<BETA;h++)for(int a=0;a<64;a++){int i=(h-HB-1)/RB,fi=64*((h-HB-1)%RB)+a,e=(SIGROWS+9*(h-HB-1))*64+a; Cell r={h,a,31,0}; for(int t=0;t<8;t++)Q("read key",e+64*t).w(r,2*t).is().w(YB[i],2*t).def(); Q("read era, birth",e+512).w(r,20).is().k(fi).a(PB0[i],CP(BO,64,12)).def(); CI.cls[h][a]=cR; CI.P.push_back({(u8)h,(u8)a,31,2,30,13,63,(u16)fi,(u16)fam("read root")});}}
static void classes(){int c=cX; for(int i=1;i<32;i+=2){inner(c,i); entry(c,i,"box in","box in","box cap"); Lo(c,i-1,0,i,10,{LL(0,0,8)},"box in");Lo(c,i-1,0,i,11,{LL(8,0,8)},"box in");Lo(c,i-1,0,i,12,{LL(16,0,1)},"box cap"); out8(c,i,i,13,"box out"); Lo(c,i-1,0,i,13,{LL(17,0,8)},"box out"); Tm(c,i,0,yIa,i,14,0,"box mux");Tm(c,i,0,yMX,i,14,0,"box mux"); Lo(c,i-1,3,i,14,{LL(0,0,8)},"box mux");} androw(c,0,1,"cell and");androw(c,0,2,"cell and");
 if(FA)return rclass(); c=cR; for(int i=0;i<31;i++){inner(c,i); const char*f=!i?"read in":i==1?"name in":i==2?"window":"read link",*t=i<2?"read tag":"file tag"; entry(c,i,f,i<2?f:0,t); if(i>1)Tm(c,i,0,yMX,i,10,0,f); if(i&&i!=2)out8(c,i-1,i,10,f); Ko(c,i,12,0,!i?PAD(10,0):i==1?PAD(12,0):i==2?PAD(24,0):PAD(25,i-2),t);}
 Lo(c,31,0,0,10,{LL(0,0,8)},"read in");Lo(c,31,0,0,11,{LL(8,0,8)},"read in");Lo(c,31,0,0,12,{LL(20,0,1)},"read tag"); out8(c,1,1,13,"name out",2); Lo(c,31,0,1,13,{LL(16,0,4)},"name out");
 Tm(c,2,0,yM2,2,10,0,"window"); Tm(c,2,0,yQ,2,9,5,"one gap"); Lo(c,31,1,2,10,{LL(0,0,4),LL(12,4,4),PRE(1024,0,256),PRE(1280,256,256)},"window"); Ko(c,2,10,0,~0ULL,"window",4);
 out8(c,30,30,13,"read root"); {LocC k={cR,30,13,(u16)fam("read root")}; memcpy(k.w,CI.Rs,64); CI.C.push_back(k);} androw(c,31,1,"gap and"); androw(c,31,2,"age and");
 Lo(c,31,1,31,4,{LL(8,0,4),LL(4,4,4),PRE(1024,0,256),PRE(1280,256,256)},"gap name"); Lo(c,31,0,31,4,{CP(1025,1,255),CP(1025,0,1),CP(1025,257,255),CP(1025,256,1)},"gap name"); Ko(c,31,4,0,1,"gap name");Ko(c,31,4,4,~1ULL,"gap name");Ko(c,31,4,5,~0ULL,"gap name",3);
 Lo(c,31,1,31,5,{CP(767,0,1),CP(1279,0,1)},"lo < name"); Lo(c,31,0,31,5,{CP(1279,0,1)},"lo < name"); Lo(c,31,0,31,5,{CP(1279,64,1)},"name < hi"); Ko(c,31,5,0,1,"lo < name"); Lo(c,31,1,31,5,{CP(511,64,1),CP(1535,64,1)},"name < hi");
 Lo(c,31,2,31,6,{LL(0,0,1),PRE(1024,0,64),LL(8,1,1),PRE(1024,64,64)},"age in"); Lo(c,31,0,31,6,{LL(20,0,2)},"age in"); Ko(c,31,6,0,~0ULL,"age in");}
AI void cmp(const V*x,const V*y,int n,u64(*r)[64],int a){V c=bc(0); for(int i=0;i<n;i++){V d=x[i]-y[i]-c,b=x[i]^y[i]^d,p=~x[i]^b,q=y[i]^b; c=_mm512_srli_epi64(_mm512_ternarylogic_epi64(x[i],y[i],d,0x8e),63); *(V*)&r[i][a]=p;*(V*)&r[8+i][a]=q;*(V*)&r[16+i][a]=p&q;}}
static void reads(int h){if(FA)return freads(h); V ix=_mm512_setr_epi64(0,1,2,3,4,5,6,7)*bc(sizeof(Read)/8); for(int a=0;a<64;a+=8){const Read*r=W_->in[(h-HB-1)/RB].r+64*((h-HB-1)%RB)+a; auto&cp=RW[GR(h,31,0)]; V A[25],y[4],w[8],z=bc(0),f[2]={*(V*)&cp[20][a],*(V*)&cp[21][a]};
#define GA(p) _mm512_i64gather_epi64(ix,p,8)
  for(int l=0;l<25;l++)A[l]=l<16?*(V*)&cp[l][a]:z; A[16]=bc(PAD(10,0))^f[0]; half8(A,h,a,0,z,255); for(int l=8;l<25;l++)A[l]=z; A[16]=bc(PAD(12,0)); half8(A,h,a,1,z,255); for(int l=0;l<4;l++)*(V*)&cp[16+l][a]=y[l]=A[l]; y[0]=(y[0]|bc(1))^_mm512_srli_epi64(y[0],1)&bc(1);
  V gp=_mm512_srli_epi64(GA(r),32),dr=GA(&r->dir); __mmask8 s2=_mm512_test_epi64_mask(gp,bc(1)),s1=_mm512_test_epi64_mask(gp,bc(2)); for(int l=0;l<25;l++)A[l]=l<16?GA(r->key+l):z; A[16]=bc(PAD(24,0)); for(int l=0;l<8;l++)w[l]=A[l]^_mm512_maskz_xor_epi64(s2,A[l],A[4+l])^_mm512_maskz_xor_epi64(s1,A[l],A[8+l]);
  cmp(w,y,4,RW[GR(h,31,1)],a); cmp(y,w+4,4,RW[GR(h,31,1)]+4,a); cmp(f,f+1,1,RW[GR(h,31,2)],a); half8(A,h,a,2,_mm512_slli_epi64(gp,62),255);
  for(int j=0;j<28;j++){__mmask8 m=_mm512_test_epi64_mask(dr,bc(1ULL<<j)); for(int l=0;l<8;l++){V s=GA(r->sib[j]+l),x=A[l]; A[l]=_mm512_mask_blend_epi64(m,x,s); A[8+l]=_mm512_mask_blend_epi64(m,s,x);} for(int l=17;l<25;l++)A[l]=z; A[16]=bc(PAD(25,j+1)); half8(A,h,a,3+j,_mm512_maskz_set1_epi64(m,1ULL<<63),255);}}}
static const u8 UM[28]={255,255,255,1,255,255,255,1,255,255,255,1,255,255,1,3,12,240,255,1,254,1,255,(1<<EL)-1,7,(1<<EL)-1,GM_?255:7,255}; static short FT[8][32][16][8]; static std::vector<int> TL[8][32][4],LLc[8],LDK[8],LPh[BETA];
static void syms(int h,int i,int s,int a,u32 m,V(*y)[8]){auto&g=RW[GR(h,i,s)]; V x[26],A[25],B[25]; for(int l=0;l<26;l++)x[l]=*(V*)&g[l][a];
 if(m&0x1807ff0){chv(x,B); for(int l=0;l<25;l++)y[yX+l/8][l&7]=B[l]; if(m&0x1807f00){linv(B,A); for(int l=0;l<25;l++)y[yIa+l/8][l&7]=A[l]; V s1=_mm512_srai_epi64(x[25],63),s2=_mm512_srai_epi64(x[25]+x[25],63); for(int u=0;u<8;u++)y[yMX][u]=s1&(A[u]^A[8+u]),y[yM2][u]=s2&(A[u]^A[4+u]); y[yQ][0]=s1&s2; if(XS_){V s3=FA>3?_mm512_srai_epi64(_mm512_slli_epi64(x[25],2),63):bc(0); for(int u=0;u<EL;u++){V a=chd(A,0,u),b=a^chd(A,1,u),c=chd(A,2,u); y[yMN][u]=a^s2&b^s1&(a^c)^s3&(b^c^chd(A,3,u));} y[ySL][0]=s1&s2^s3;y[ySL][1]=s2;y[ySL][2]=s1;}}}
 if(m&(GM_?0x23f800f:0x63f800f)){const u64*rc=RC+rcix(h,i,s,0); for(int l=0;l<25;l++)A[l]=x[l]; A[0]^=bc(rc[0]); rd8(A); A[0]^=bc(rc[1]); rd8(A); A[0]^=bc(rc[2]); for(int l=0;l<25;l++)y[l<2?yOa:l<4?yOb:l<8?yOc:l<16?yOd:l<17?yOe:l<24?yOf:yOg][l&7]=A[l]; if(SV_>16)y[yOS][0]=A[0],y[yOS][1]=A[1],y[yOS][2]=A[2]&bc(msk(8*SV_-128)); if(XS_)for(int l=0;l<EL;l++)y[yON][l]=l<CL?A[l]:A[l]&bc(XM_); if(m&15){lin(A,B); for(int l=0;l<25;l++)y[yLF+l/8][l&7]=B[l];}}
 if(GM_&&m>>26)for(int l=0;l<16;l++){V r=bc(0); for(int t=0;t<11;t++)r^=x[2*t+l%2]&_mm512_srai_epi64(_mm512_slli_epi64(x[22+t/8],63-t%8*8-l/2),63); y[26+l/8][l&7]=r;} if(m>>yAN&1)for(int u=0;u<8;u++)y[yAN][u]=x[u]&x[8+u];}
static int chk8(int h,int a,int*cnt){static thread_local V E[32][16][8],y[NSY][8]; memset(E,0,sizeof E); __mmask8 cm[8]={}; for(int u=0;u<8;u++)cm[CI.cls[h][a+u]]|=1<<u;
 for(int i=0;i<32;i++)for(int s=0;s<4;s++){u32 m=0; for(int c=0;c<8;c++)if(cm[c])for(int k:TL[c][i][s])m|=1<<CI.T[k].y; if(!m)continue; syms(h,i,s,a,m,y); for(int c=0;c<8;c++)if(cm[c])for(int k:TL[c][i][s]){Term&t=CI.T[k]; V*e=E[t.to][t.pl]+t.sh; for(int u=0;u<8;u++)if(UM[t.y]>>u&1)e[u]=_mm512_mask_xor_epi64(e[u],cm[c],e[u],y[t.y][u]);}}
 for(int u=0;u<8;u++){int c=CI.cls[h][a+u]; for(int k:LLc[c]){Loc&l=CI.L[k]; app(CI.lp[l.pat],&RW[GR(h,l.i,l.s)][0][a+u],(u64*)E[l.to][l.pl]+u,8);} for(int k:LDK[c])for(int j=0;j<8;j++)E[CI.C[k].to][CI.C[k].pl][j][u]^=CI.C[k].w[j];}
 for(int k:LPh[h]){LocP&p=CI.P[k]; if(p.a>>3==a>>3&&getb(&RW[GR(h,p.i,p.s)][0][p.a],p.bit,1)){u64 o[8]; pword(S_,p.f,o); for(int j=0;j<8;j++)E[p.to][p.pl][j][p.a&7]^=o[j];}}
 int n=0; V*e=(V*)E; for(int k=0;k<4096;k++){__mmask8 m=_mm512_test_epi64_mask(e[k],e[k]); if(m)for(int u=0;u<8;u++)if(m>>u&1){int f=((short*)FT[CI.cls[h][a+u]])[k]; if(f>=0)n++,cnt[f]=1;}} return n;}
static void own(int c,int to,int pl,int u,int f){if(to>31||pl>15||u>7)DIE("address range") short&x=FT[c][to][pl][u]; if(x>=0&&x!=f)DIE("two families: %s, %s",CI.fam[x],CI.fam[f]) x=f;}
static void tpat(const Pat&P,int w,int c,int i){if(CALL[c][i])DIE("linear read of a call row") for(auto&p:P)if(!p.len||p.dst+p.len>w||p.src+(p.mode==pBC?1:p.len)>1600||p.mode>pPRE)DIE("piece range")}
}
using namespace circ;
void pubs(const Stm*s,u64(*w)[2]){memset(w,0,16*NPUB); memcpy(w[uPID],s->pid,31); memcpy((u8*)w[uPB]+1,s->pid,31);
 memcpy(w[uA],s->a,32); memcpy(w[uID],s->idw,32); for(int j=0;j<2;j++)memcpy(w[uCM+4*j],s->cm[j],OM); if(SALT)memcpy(w[uSL],s->sl,64);
 memcpy(w[uRT],s->rt,64); w[uE][0]=s->e;w[uE1][0]=s->e+1;w[uFEE][0]=s->fee;w[uL][0]=s->l;w[uVP][0]=s->vpos;w[uVN][0]=s->vneg; sig_pubs(s,w);}
void circ_init(){static_assert(BETA<=31&&KS%64==0&&sizeof(Ports)==16*NPW,""); size_t n=(size_t)NGR*26*512+(4<<20); u8*p=(u8*)mmap(0,n,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); p=(u8*)(((u64)p+(2<<20)-1)&~(u64)((2<<20)-1)); madvise(p,n-(2<<20),MADV_HUGEPAGE); RW=(u64(*)[26][64])p;
 {u64 a[16],d[16]; memset(d,255,128); memcpy(a,d,128); memset(a,0,32); hh(a,PAD(24,0),a); hh(d,PAD(24,0),d); for(int j=1;j<=(FA?FL_:28);j++){memcpy(a+8,d,64);memcpy(d+8,d,64);hh(a,PAD(25,j),a);hh(d,PAD(25,j),d);} memcpy(CI.Rs,a,64); if(FA==1)memcpy(CI.Rs,d,64),CI.Rs[9]=1,memcpy(CI.Rs+10,a,64);} if(FA>1)fempty();
 pool=64*(SIGROWS+18*RB); sig_classes(); classes(); cell(); CI.ne=pool; CI.npub=NPUB; if((pool+63)/64>544||e0.size()!=pool)DIE("NP") for(u32 e=0;e<pool;e++)if(CI.efam[e]==0xffff)DIE("hole") memset(FT,255,sizeof FT); if(FA>1)own(cR,PR_-2,13,7,fam("read root")),own(cR,2*PR_-2,13,7,fam("read root"));
 static u8 seen[8][32][4][NSY][32][16]; for(size_t k=0;k<CI.T.size();k++){Term&t=CI.T[k]; if(UM[t.y]<<t.sh>255||seen[t.cl][t.i][t.s][t.y][t.to][t.pl]++||(t.y==yAN||t.y>=yG0)==!!CALL[t.cl][t.i])DIE("term %zu",k) for(int u=0;u<8;u++)if(UM[t.y]>>u&1)own(t.cl,t.to,t.pl,u+t.sh,t.fam); TL[t.cl][t.i][t.s].push_back(k);}
 for(size_t k=0;k<CI.L.size();k++){Loc&l=CI.L[k]; tpat(CI.lp[l.pat],512,l.cl,l.i); for(auto&p:CI.lp[l.pat])for(int u=p.dst>>6;u<=(p.dst+p.len-1)>>6;u++)own(l.cl,l.to,l.pl,u,l.fam); LLc[l.cl].push_back(k);}
 for(size_t k=0;k<CI.C.size();k++){LocC&l=CI.C[k]; for(int u=0;u<8;u++)if(l.w[u]&&FT[l.cl][l.to][l.pl][u]!=l.fam)DIE("constant alone") LDK[l.cl].push_back(k);} for(size_t k=0;k<CI.P.size();k++)LPh[CI.P[k].h].push_back(k); for(auto&x:CI.E)tpat(CI.xp[x.pat],128,CI.cls[x.h][x.a],x.i); static u8 os[NGR]; for(auto&x:CI.O)if(x.s&1||os[GR(x.h,x.i,x.s)]++)DIE("omega cell")}
void fill(const Stm*s,const Wit*w,Ports*p){S_=s;W_=w;P_=p; pubs(s,PUB); memset(p,0,sizeof*p); memcpy(p->nu,w->nu,32); for(int h=0;h<BETA;h++)for(int k=0;k<4;k++){int i=h<HB?30:h==HB?0:31; memset(RW[GR(h,i,k)],0,(32-i)*sizeof*RW); if(FA&&h>HB)memset(RW[GR(h,RG_,k)],0,sizeof*RW),memset(RW[GR(h,RP_*PR_-1,k)],0,(33-RP_*PR_)*sizeof*RW);} for(auto&f:PG)f();
#pragma omp parallel for schedule(dynamic)
 for(int h=0;h<BETA;h++){if(h<HB)sig_block(h); else if(h>HB)reads(h); _mm_sfence();} for(auto&f:PG2)f();}
int chk(const Stm*s,const Ports*p,std::vector<int>*bad){S_=s;P_=(Ports*)p; pubs(s,PUB); static int cnt[256]; memset(cnt,0,sizeof cnt); int n=0;
#pragma omp parallel for reduction(+:n) schedule(dynamic)
 for(int h=0;h<BETA;h++)for(int a=0;a<64;a+=8)n+=chk8(h,a,cnt); for(u32 e=0;e<CI.ne;e++)if(ev(e,0,0))n++,cnt[CI.efam[e]]++; if(bad){bad->clear(); for(int f=0;f<256;f++)if(cnt[f])bad->push_back(f);} return n;}
// chkq: right after fill, only the equations that fill does not define (the tests); same verdict as chk there
int chkq(const Stm*s,const Ports*p){static std::vector<u32> t; if(t.empty())for(auto x:{RTE?"digit":"sig root",RTE?"checksum":"sig root",SG_>1?"sig pad":"sig root",SG_>2?"sum":"sig root",SG_>2?"zero bits":"sig root","sig root","root gate","kx gate",ZF?"kx gate":"wrap gate","dummy v","out cm","dummy era","balance","change value","fee <= cap","cap <= w","l <= lmax"})for(u32 e=0,f=fam(x);e<CI.ne;e++)if(CI.efam[e]==f)t.push_back(e); int n=0; for(u32 e:t)n+=!!ev(e,0,0);
#if SG_==2
 n+=sig_tests();
#endif
 static V y[NSY][8]; if(FA){for(int h=HB+1;h<BETA;h++)for(int o=0;o<RP_*PR_;o+=PR_)for(int a=0;a<64;a++){if(a%8==0)syms(h,o+RG_-1,3,a,1<<yOa,y); auto&g=RW[GR(h,o+RG_,1)]; u64 I=RW[GR(h,o+RG_,0)][22][a],x=I>>DB_; if(FA==3){u64 y=0; for(int i=10;i>=0;i-=2)y=3*y+(x>>i&3); x=y;} const u64*r=RW[GR(h,o+RG_,2)][0][a]>>63?s->R[(64*(h-HB-1)+a)%KS]:CI.Rs; if(r==CI.Rs&&FA<2)x=0; u64 d=(~g[11][a]^g[19][a]^(&g)[-GR(0,0,1)][19][a]|g[7][a]^g[23][a]^(&g)[-GR(0,0,1)][19][a])>>63|RW[GR(h,o+2,0)][25][a]>>62==3|x>=TN_|(FA>1&&x>=r[9])|(FA==3&&I&I>>1&0x555555&msk(2*FL_)); for(int l=0;l<EN_&&!d;l++)d|=(x<r[9]?r[10+EN_*x+l]:CI.Rs[l])^y[FA>1?yON:l<2?yOa:l<4?yOb:yOc][l][a&7]; n+=!!d;} return n;}
 for(int h=HB+1;h<BETA;h++)for(int a=0;a<64;a++){if(a%8==0)syms(h,30,3,a,1<<yOa,y); auto&g=RW[GR(h,31,1)]; const u64*r=RW[GR(h,31,2)][0][a]>>63?s->R[64*((h-HB-1)%RB)+a]:CI.Rs; u64 d=(~g[11][a]^g[19][a]^(&g)[-GR(0,0,1)][19][a]|g[7][a]^g[23][a]^(&g)[-GR(0,0,1)][19][a])>>63|RW[GR(h,2,0)][25][a]>>62==3; for(int l=0;l<8;l++)d|=r[l]^y[l<2?yOa:l<4?yOb:yOc][l][a&7]; n+=!!d;} return n;}
