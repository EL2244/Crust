// circuit.cpp: tables, fill and bit checker of the payment relation (n = 2)
#include "rows.h"
#include "signature.h"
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
typedef std::function<void(Q&)> Op; static u64 (*SLACK)(int k,u64 d);
static Op add(Op x,Op y,const char*f="adder in",int n=64,int d=0){Al g=al(1); Piece p=PRE(1024+64*g.u,0,64); u32 e[2]; for(int k=0;k<2;k++){Q q(f); q.w(g.c,8*k+g.u,1).a(g.c,p).is(); (k?y:x)(q); q.end(); e[k]=q.e;} u32 a=e[0],b=e[1]; PG.push_back([=]{u64 x=ev(a,1,0),y=ev(b,1,0); u64 c=(x+y)^x^y; LN(g.c,g.u)=x^c;LN(g.c,8+g.u)=y^c;}); mul(g,1); return[=](Q&q){q.a(g.c,CP(64*g.u,d,n)).a(g.c,CP(512+64*g.u,d,n)).a(g.c,PRE(1024+64*g.u,d,n));};} // the sum on bits 0..n-1
static Op num(Cell c,int p,int n){return[=](Q&q){q.a(c,CP(p,0,n));};} static Op pb(int i){return[=](Q&q){q.pub(i);};} static void same(const char*f,Op a,Op b){Q q(f); a(q); q.is(); b(q); q.end();}
#define OW(f) offsetof(Wit,f)
#define OI(f) (o+offsetof(Inp,f))
#if RT==2
// class W: In row (2k, 0), Out row (2k, 1), call at place 2k + 1; strip s holds input s (0 nk, 1 rcm, 2 pad, 3 rv, 4-6 cm), 7 the pin of output s, 8 B or D; numbers in row (0, 2)
static Cell wi(int s,int k){return{HB,aW+s,2*k,0};} static Cell wo(int s,int k){return{HB,aW+s,2*k,1};} static Cell nm(int s){return{HB,aW+s,0,2};}
static void wrun(int s,int k){PG.push_back([=]{u64 A[25]; for(int l=0;l<25;l++)A[l]=LN(wi(s,k),l); half(A,HB,aW+s,2*k+1); for(int l=0;l<25;l++)LN(wo(s,k),l)=A[l];});}
static void seed(int s,int k,int t,int w){Cell c=wi(s,k); if(!w)pw("pin pid",c,4,uPID,2); for(int l=w?4:8;l<16;l+=2)Q("seed zero").w(c,l).is().def(); tag(c,t,w,"seed tag"); for(int l=17;l<25;l+=2)Q("first cap").w(c,l).is().def(); wrun(s,k);} // lanes 0-3 are set
static Q&pin(Q&q,Cell o,int e){for(int i=2*e;i<2*e+2&&i<9;i++){q.w(o,i,1,i&1); for(int j=0;j<8;j++)q.a(o,{u16(576+64*j),u16(64*(i&1)),64,u16(pMUL+i-j+7)});} return q;} // lanes 2e, 2e + 1
static Q&dat(Q&q,int s,int x,int n){q.w(wi(s,4+x/17),x%17,n).is(); if(x>16)q.w(wo(s,3+x/17),x%17,n); return q;} // data lanes x.. of cm
static Cell note(int s,Cell ak,size_t o){set(wi(s,0),0,256,OI(nk),"nk"); seed(s,0,4,0); set(wi(s,1),0,256,OI(rcm),"rcm"); seed(s,1,6,0); cpw("pad key",wi(s,2),0,wo(s,1),9,2); seed(s,2,6,1); cpw("rv",wi(s,3),0,wo(s,1),13,2); seed(s,3,5,0);
 set(nm(s),0,51,OI(v),"v"); Op vx=add(num(nm(s),0,51),num(wo(s,3),576,51),"vx in",51);
 for(int e=0;e<5;e++){Q q("ow pin"); pin(dat(q,s,2*e,e<4?2:1),wo(s,1),e).def();} for(int t=0;t<8;t+=2){Q q("ow key"); dat(q,s,9+t,2).w(ak,17+t).w(wo(s,2),t).def();} for(int l=17;l<25;l+=2)Q("first cap").w(wi(s,4),l).is().def(); wrun(s,4);
 for(int e=0;e<5;e++){Q q("ow name"); pin(dat(q,s,17+2*e,e<4?2:1),wo(s,0),e).w(wo(s,2),8+2*e,e<4?2:1).def();} for(int e=0;e<5;e++){if(e==4)cpw("later cap",wi(s,5),17,wo(s,4),17,4),wrun(s,5); Q q("tv pin"); pin(dat(q,s,26+2*e,e<4?2:1),wo(s,3),e).def();}
 Cell c=wi(s,6),d=wo(s,5); set(c,64,256,OI(a0),"maker a"); set(c,320,8,OI(j),"maker j"); PG.push_back([=]{for(int l=1;l<6;l++)LN(c,l)^=LN(d,l)&(l<5?~0ULL:255);}); // free bits: the block is In + Out before
 Q("note pid").a(c,CP(328,8,120)).is().a(d,CP(328,8,120)).pub(uPB).def(); {Q q("note pid"); dat(q,s,41,2).pub(uPB+1).def();} for(int x=43;x<50;x+=2){Q q("note zero"); dat(q,s,x,x<49?2:1).def();} {Q q("vx, tag"); dat(q,s,50,1).k(PAD(7,0)); vx(q); q.def();} cpw("later cap",c,17,d,17,4); wrun(s,6); return wo(s,6);}
constexpr int CO=0;
#else
constexpr int CO=17; // first Out lane of the call cm
#endif
static void cw(const char*f,Cell d,int l,Cell cm){cpw(f,d,l,cm,CO,3); Q(f).w(d,l+6).is().a(cm,CP(64*CO+384,0,BO-384)).k(0,1ULL<<56).def();}
static Cell YB[2],PB0[2],TOPB[2],VO[2],JB[2]; static Al RG[2];
static void cell(){int vk=nb(),kd=nb(); set(bx(vk),0,256,OW(vk),"vk"); zw(bx(vk),4,6); tag(bx(vk),1,32); run(vk); sig_cross(bx(vk)); cpw("key link",bx(kd),0,bx(vk),17,4); set(bx(kd),512,512,OW(uw),"uw"); tag(bx(kd),2,0); run(kd); Al rc[2]; Op vin[2],vo[2]; std::vector<std::vector<std::pair<Cell,Piece>>> sw[3]; auto lanes=[&](int k,Cell c,int l,int n){while(n--)sw[k].push_back({{c,LL(l++,0,1)}});};
 for(int i=0;i<2;i++){size_t o=OW(in)+i*sizeof(Inp);
  int k[11]; Cell c[11]; enum{ak,nk,pk,ow,cm,k1,k2,y0,y1,w1,w2}; for(int j=0;j<11;j++)if(RT==1||j<nk||j>cm)c[j]=bx(k[j]=nb()); Cell re=bx(k[y0],3); set(re,512,1,OI(re),"real"); YB[i]=c[y0];
  set(c[ak],0,256,OI(bl),"bl"); zw(c[ak],4,2); cpw("account",c[ak],8,bx(kd),17,4); tag(c[ak],3,0); run(k[ak]);
#if RT==2
  c[cm]=note(i,c[ak],o); c[nk]=wo(i,0); c[ow]=wo(i,1); vin[i]=num(nm(i),0,51);
#else
  vin[i]=num(c[cm],1024,51); set(c[nk],0,256,OI(nk),"nk"); zw(c[nk],4,2); pw("pid",c[nk],8,uPID,2); zw(c[nk],12,2); tag(c[nk],4,0); run(k[nk]);
  cpw("key link",c[pk],0,c[ak],17,4); cpw("key link",c[pk],8,c[nk],17,4); tag(c[pk],5,0); run(k[pk]); set(c[ow],0,256,OI(rcm),"rcm"); zw(c[ow],4,2); cpw("key link",c[ow],8,c[pk],17,4); tag(c[ow],6,0); run(k[ow]);
  cpw("key link",c[cm],0,c[ow],17,4); set(c[cm],512,256,OI(a0),"maker a"); set(c[cm],768,8,OI(j),"maker j"); Q("pid").a(c[cm],CP(776,8,120)).is().pub(uPB).def(); pw("pid",c[cm],14,uPB+1,1); set(c[cm],1024,51,OI(v),"v"); vtag(c[cm]); run(k[cm]);
#endif
  for(int j=0;j<2;j++){cpw("kx key",c[k1+j],0,c[j?ow:nk],RT==2?9:0,2); zw(c[k1+j],4,2); cw("kx note",c[k1+j],8,c[cm]); tag(c[k1+j],8+j,0); run(k[k1+j]);}
  rc[i]=al(8); cw("c word",rc[i].c,8,c[cm]); gate(rc[i],8,re,0,0); wfree(c[y0],0,256,"kx or s"); {Cell a=c[k1],b=c[k2],y=c[y0]; PG.push_back([=]{for(int l=0;l<4;l++)LN(y,l)=(W_->in[i].re&3)==1?LN(a,17+l)^LN(b,17+l):W_->in[i].s[l];});}
  pw("pid",c[y0],4,uPID,2); cpw("y note",c[y0],8,rc[i].c,16,4); cpw("y1 words",c[y1],0,c[y0],0,8); for(int d=0;d<2;d++){Q("y era, tag").w(c[y0+d],16,1).is().pub(uE+d).k(PAD(11,0)).a(re,CP(512,51,1)).def(); run(k[y0+d]); for(int t=0;t<4;t++){Q q(d?"port y1":"port y0"); q.a(c[y0+d],LL(17+2*t,0,2),d); q.dport(8*d+4*i+t);}}
  Al g=al(4); for(int t=0;t<4;t+=2)Q("kx gate in").w(g.c,8+g.u+t).is().w(c[y0],t).w(c[k1],17+t).w(c[k2],17+t).def(); gate(g,4,re,0,"kx gate");
  for(int t=0;t<4;t+=2)Q("wrap key").w(c[w1],t).is().w(c[k1],17+t).w(c[k2],17+t).def(); cpw("wrap key",c[w2],0,c[ak],0,2); for(int j=0;j<2;j++){zw(c[w1+j],4,2); pw("port nu",c[w1+j],8,tNU,2,1); zw(c[w1+j],12,2); tag(c[w1+j],20+j,i+1); run(k[w1+j]);}
  {Cell a=c[w1],b=c[w2]; PG.push_back([=]{for(int l=0;l<4;l++)P_->wr[i][l]=(W_->in[i].re&5)==1?LN(sig_key(),l)^LN(a,17+l)^LN(b,17+l):W_->in[i].wr[l];});} g=al(4); for(int t=0;t<4;t+=2)Q("wrap gate in").w(g.c,8+g.u+t).is().w(sig_key(),t).w(c[w1],17+t).w(c[w2],17+t).port(tWR+2*i+t/2).def(); gate(g,4,re,0,"wrap gate");
  Cell pv=c[cm]; for(int j=0;j<39;j++){int b=nb(); Cell x=bx(b),d=bx(b,3); if(j)cpw("path link",d,0,pv,17,4); else{PB0[i]=d; cpw("leaf",d,0,pv,CO,3); Q("leaf").a(d,CP(384,0,BO-384)).a(d,CP(BO+12,BO-372,500-BO)).is().a(pv,CP(64*CO+384,0,BO-384)).k(0,1ULL<<56).def(); set(d,BO,12,OI(b),"birth");}
   wfree(x,0,1024,"path pair"); PG.push_back([=]{int s=SEL[b]=W_->in[i].dir>>j&1; for(int l=0;l<8;l++)LN(x,8*s+l)=LN(d,l),LN(x,8-8*s+l)=W_->in[i].sib[j][l];}); tag(x,23,j+1,"path tag"); run(b); pv=x;}
  TOPB[i]=pv; RG[i]=g=al(8); for(int t=0;t<4;t++)Q("root gate in").w(g.c,8+2*t).is().w(pv,17+2*t).pub(uRT+t).def(); gate(g,8,re,0,"root gate"); g=al(1); {Q q("dummy v in"); q.w(g.c,8+g.u,1).is(); vin[i](q); q.def();} gate(g,1,re,1,"dummy v");
  if(RT==1){g=al(1); Q("dummy era in").w(g.c,8+g.u,1).is().a(PB0[i],CP(BO,0,12)).pub(uE).def(); gate(g,1,re,1,"dummy era"); for(int j:{ak,nk,ow,y0})lanes(1+i,c[j],0,4); lanes(1+i,c[cm],8,4); sw[1+i].push_back({{c[cm],CP(1024,0,51)},{PB0[i],CP(BO,51,12)},{re,CP(512,63,1)}}); JB[i]=c[cm];}}
#if RT==2
 Cell f=nm(0),d=nm(1); PG.push_back([]{for(int j=0;j<2;j++)memcpy(P_->out[j].ow,W_->ow[j],208);});
 for(int j=0;j<2;j++){set(wi(j,7),0,256,OW(rv)+32*j,"rv out"); seed(j,7,5,0); set(nm(j),64,51,OW(vo)+8*j,"v out"); vo[j]=num(nm(j),64,51); Op vx=add(vo[j],num(wo(j,7),576,51),"vx out in",51,64); for(int e=0;e<5;e++){Q q(e<4?"port tv":"port vx"); if(e==4)vx(q); pin(q,wo(j,7),e).dport(tO+18*j+13+e);}}
 set(f,512,51,OW(w),"w");set(f,576,56,OW(cap),"cap");set(f,640,56,OW(lmax),"lmax"); set(wi(0,8),0,256,OW(th),"th"); seed(0,8,13,0); cpw("plan key",wi(1,8),0,wo(0,8),9,2); seed(1,8,14,1);
 for(int e=0;e<14;e++){Q q(e<4?"port B pin":e<6?"port B numbers":"port B notes"); if(e==4)q.a(f,CP(512,64,51)).w(wo(0,8),13,1,1); if(e<5)pin(q,wo(0,8),e); else if(e==5)q.a(f,CP(576,0,56)).a(f,CP(640,64,56)).w(wo(0,8),14); else q.w(rc[(e-6)/4].c,16+2*((e-6)&3)).w(wo(1,8),2*(e-6)); q.dport(tB+e);}
 {for(Cell c:{wi(0,8),wi(0,0),wi(0,1),wi(1,0),wi(1,1),wi(0,7),wi(1,7)})for(int t=0;t<4;t+=2)Q("omega").w(c,t).omega();} for(int s=0;s<2;s++)for(int k=9;k<16;k++)wfree(wi(s,k),0,1600,"idle"),wrun(s,k);
#else
 for(int j=0;j<2;j++){int k=nb(); Cell c=VO[j]=bx(k); vo[j]=num(c,1024,51); lanes(1+j,c,0,8); sw[1+j].push_back({{c,CP(1024,0,51)},{JB[j],CP(768,51,8)}}); set(c,0,512,OW(ow)+64*j,"ow out"); pw("out a",c,8,uA,2); Q("out j, pid").w(c,12).is().pub(uPB).k(j).def(); pw("out j, pid",c,14,uPB+1,1); set(c,1024,51,OW(vo)+8*j,"v out"); vtag(c); run(k); for(int t=0;t<4;t++)Q("out cm").a(c,CP(1088+128*t,0,t<3?128:BO-384)).pub(uCM+4*j+t).end();}
 int k=nb(); Cell f=bx(k),d=bx(k,3),pv=f; cpw("plan change",f,0,VO[0],0,4); set(f,512,51,OW(w),"w");set(f,576,56,OW(cap),"cap");set(f,640,56,OW(lmax),"lmax"); Q("plan range").a(f,CP(563,51,13)).a(f,CP(632,120,8)).is().def(); Q("plan range").a(f,CP(696,56,72)).is().def(); zw(f,12,2); tag(f,15,0); run(k);
 for(int j=0;j<3;j++){Cell c=bx(k=nb()); cpw("plan link",c,0,pv,17,4); if(j)cpw("plan input",c,8,rc[j-1].c,16,4); else pw("plan id",c,8,uID,2),zw(c,12,2); tag(c,j?14:15,j?j:1); run(k); pv=c;}
 {Cell c=bx(k=nb()); set(c,0,256,OW(th),"th"); zw(c,4,2); cpw("plan link",c,8,pv,17,4); tag(c,13,2); run(k); for(int t=0;t<4;t++){Q q("port B"); q.w(c,17+2*t); q.dport(tB+t);} if(LK)lanes(0,bx(kd),17,8); else lanes(0,bx(vk),0,4),lanes(0,bx(kd),8,8),lanes(0,sig_key(),0,4); lanes(0,c,0,4);lanes(0,f,8,3);}
 for(int j=1;j<3;j++)sw[0].insert(sw[0].end(),sw[j].begin(),sw[j].end()); if(sw[0].size()!=83+LD)DIE("sw") for(int t=0;t<46+LD/2;t++){Q q(t<4?"port tg":"port ce"); for(int x=2*t;x<2*t+2&&x<91+LD;x++){q.w(St(21,x/17+1),x%17,1,x&1); if(x>7)for(auto y:sw[0][x-8])y.second.dst+=64*(x&1),q.a(y.first,y.second);} q.dport(tTG+t);}
#endif
 Op w=num(f,512,51),cap=num(f,576,56),lm=num(f,640,56); for(int j=0;j<3;j++)wfree(d,512+64*j,56,"slack"); PG.push_back([=]{u64 x[3]={LN(f,9)-S_->fee,LN(f,8)-LN(f,9),LN(f,10)-S_->l}; for(int j=0;j<3;j++)LN(d,8+j)=(SLACK?SLACK(j,x[j]):x[j])&msk(56);});
 Op s=add(add(vin[0],vin[1]),pb(uVN)),t=add(add(vo[1],w),pb(uVP)); same("balance",s,t); same("change value",add(vo[0],pb(uFEE)),w); same("fee <= cap",add(pb(uFEE),num(d,512,56)),cap); same("cap <= w",add(cap,num(d,576,56)),w); same("l <= lmax",add(pb(uL),num(d,640,56)),lm);
 for(int b=nbox;b<NBOX;b++)wfree(bx(b),0,1088,"idle"),run(b); for(int r=0;r<2*(aW-aX);r++)for(int u=0;u<8;u++)if(!AUSE[r][u])for(int j=0;j<2;j++)wfree({HB,aX+r/2,0,1+(r&1)},512*j+64*u,64,"idle");
 for(int h=13;h<BETA;h++)for(int a=0;a<64;a++){int i=(h-13)/RB,fi=64*((h-13)%RB)+a,e=(SIGROWS+9*(h-13))*64+a; Cell r={h,a,31,0}; for(int t=0;t<8;t++)Q("read key",e+64*t).w(r,2*t).is().w(YB[i],2*t).def(); Q("read era, birth",e+512).w(r,20).is().k(fi).a(PB0[i],CP(BO,64,12)).def(); CI.cls[h][a]=cR; CI.P.push_back({(u8)h,(u8)a,31,2,30,13,63,(u16)fi,(u16)fam("read root")});}}
static void classes(){int c=cX; for(int i=1;i<32;i+=2){inner(c,i); entry(c,i,"box in","box in","box cap"); Lo(c,i-1,0,i,10,{LL(0,0,8)},"box in");Lo(c,i-1,0,i,11,{LL(8,0,8)},"box in");Lo(c,i-1,0,i,12,{LL(16,0,1)},"box cap"); out8(c,i,i,13,"box out"); Lo(c,i-1,0,i,13,{LL(17,0,8)},"box out"); Tm(c,i,0,yIa,i,14,0,"box mux");Tm(c,i,0,yMX,i,14,0,"box mux"); Lo(c,i-1,3,i,14,{LL(0,0,8)},"box mux");} androw(c,0,1,"cell and");androw(c,0,2,"cell and");
 c=cW; if(RT==2)for(int i=1;i<32;i+=2){inner(c,i); entry(c,i,"wide in","wide in","wide in"); for(int g=0;g<4;g++){Lo(c,i-1,0,i,g<3?10+g:9,{g<3?LL(8*g,0,8):LL(24,3,1)},"wide in"); Lo(c,i-1,1,i,g<3?13+g:9,{g<3?LL(8*g,0,8):LL(24,4,1)},"wide out");} out8(c,i,i,13,"wide out"); Tm(c,i,3,yOd,i,14,0,"wide out");Tm(c,i,3,yOe,i,15,0,"wide out");Tm(c,i,3,yOf,i,15,0,"wide out");Tm(c,i,3,yOg,i,9,4,"wide out");}
 c=cR; for(int i=0;i<31;i++){inner(c,i); const char*f=!i?"read in":i==1?"name in":i==2?"window":"read link",*t=i<2?"read tag":"file tag"; entry(c,i,f,i<2?f:0,t); if(i>1)Tm(c,i,0,yMX,i,10,0,f); if(i&&i!=2)out8(c,i-1,i,10,f); Ko(c,i,12,0,!i?PAD(10,0):i==1?PAD(12,0):i==2?PAD(24,0):PAD(25,i-2),t);}
 Lo(c,31,0,0,10,{LL(0,0,8)},"read in");Lo(c,31,0,0,11,{LL(8,0,8)},"read in");Lo(c,31,0,0,12,{LL(20,0,1)},"read tag"); out8(c,1,1,13,"name out",2); Lo(c,31,0,1,13,{LL(16,0,4)},"name out");
 Tm(c,2,0,yM2,2,10,0,"window"); Tm(c,2,0,yQ,2,9,5,"one gap"); Lo(c,31,1,2,10,{LL(0,0,4),LL(12,4,4),PRE(1024,0,256),PRE(1280,256,256)},"window"); Ko(c,2,10,0,~0ULL,"window",4);
 out8(c,30,30,13,"read root"); {LocC k={cR,30,13,(u16)fam("read root")}; memcpy(k.w,CI.Rs,64); CI.C.push_back(k);} androw(c,31,1,"gap and"); androw(c,31,2,"age and");
 Lo(c,31,1,31,4,{LL(8,0,4),LL(4,4,4),PRE(1024,0,256),PRE(1280,256,256)},"gap name"); Lo(c,31,0,31,4,{CP(1025,1,254),CP(1025,257,254)},"gap name"); Ko(c,31,4,0,1,"gap name");Ko(c,31,4,4,~1ULL,"gap name");Ko(c,31,4,5,~0ULL,"gap name",3);
 Lo(c,31,1,31,5,{CP(767,0,1),CP(1279,0,1)},"lo < name"); Ko(c,31,5,0,1,"lo < name"); Lo(c,31,1,31,5,{CP(511,64,1),CP(1535,64,1)},"name < hi");
 Lo(c,31,2,31,6,{LL(0,0,1),PRE(1024,0,64),LL(8,1,1),PRE(1024,64,64)},"age in"); Lo(c,31,0,31,6,{LL(20,0,2)},"age in"); Ko(c,31,6,0,~0ULL,"age in");}
AI void cmp(const V*x,const V*y,int n,u64(*r)[64],int a){V c=bc(0); for(int i=0;i<n;i++){V d=x[i]-y[i]-c,b=x[i]^y[i]^d,p=~x[i]^b,q=y[i]^b; c=_mm512_srli_epi64(_mm512_ternarylogic_epi64(x[i],y[i],d,0x8e),63); *(V*)&r[i][a]=p;*(V*)&r[8+i][a]=q;*(V*)&r[16+i][a]=p&q;}}
static void reads(int h){V ix=_mm512_setr_epi64(0,1,2,3,4,5,6,7)*bc(sizeof(Read)/8); for(int a=0;a<64;a+=8){const Read*r=W_->in[(h-13)/RB].r+64*((h-13)%RB)+a; auto&cp=RW[GR(h,31,0)]; V A[25],y[4],w[8],z=bc(0),f[2]={*(V*)&cp[20][a],*(V*)&cp[21][a]};
#define GA(p) _mm512_i64gather_epi64(ix,p,8)
  for(int l=0;l<25;l++)A[l]=l<16?*(V*)&cp[l][a]:z; A[16]=bc(PAD(10,0))^f[0]; half8(A,h,a,0,z,255); for(int l=8;l<25;l++)A[l]=z; A[16]=bc(PAD(12,0)); half8(A,h,a,1,z,255); for(int l=0;l<4;l++)*(V*)&cp[16+l][a]=y[l]=A[l]; y[0]|=bc(1); y[3]&=bc(~0ULL>>1);
  V gp=_mm512_srli_epi64(GA(r),32),dr=GA(&r->dir); __mmask8 s2=_mm512_test_epi64_mask(gp,bc(1)),s1=_mm512_test_epi64_mask(gp,bc(2)); for(int l=0;l<25;l++)A[l]=l<16?GA(r->key+l):z; A[16]=bc(PAD(24,0)); for(int l=0;l<8;l++)w[l]=A[l]^_mm512_maskz_xor_epi64(s2,A[l],A[4+l])^_mm512_maskz_xor_epi64(s1,A[l],A[8+l]);
  cmp(w,y,4,RW[GR(h,31,1)],a); cmp(y,w+4,4,RW[GR(h,31,1)]+4,a); cmp(f,f+1,1,RW[GR(h,31,2)],a); half8(A,h,a,2,_mm512_slli_epi64(gp,62),255);
  for(int j=0;j<28;j++){__mmask8 m=_mm512_test_epi64_mask(dr,bc(1ULL<<j)); for(int l=0;l<8;l++){V s=GA(r->sib[j]+l),x=A[l]; A[l]=_mm512_mask_blend_epi64(m,x,s); A[8+l]=_mm512_mask_blend_epi64(m,s,x);} for(int l=17;l<25;l++)A[l]=z; A[16]=bc(PAD(25,j+1)); half8(A,h,a,3+j,_mm512_maskz_set1_epi64(m,1ULL<<63),255);}}}
static const u8 UM[NSY]={255,255,255,1,255,255,255,1,255,255,255,1,255,255,1,3,12,240,255,1,254,1,255}; static short FT[8][32][16][8]; static std::vector<int> TL[8][32][4],LLc[8],LDK[8],LPh[BETA];
static void syms(int h,int i,int s,int a,u32 m,V(*y)[8]){auto&g=RW[GR(h,i,s)]; V x[26],A[25],B[25]; for(int l=0;l<26;l++)x[l]=*(V*)&g[l][a];
 if(m&0x7ff0){chv(x,B); for(int l=0;l<25;l++)y[yX+l/8][l&7]=B[l]; if(m&0x7f00){linv(B,A); for(int l=0;l<25;l++)y[yIa+l/8][l&7]=A[l]; V s1=_mm512_srai_epi64(x[25],63),s2=_mm512_srai_epi64(x[25]+x[25],63); for(int u=0;u<8;u++)y[yMX][u]=s1&(A[u]^A[8+u]),y[yM2][u]=s2&(A[u]^A[4+u]); y[yQ][0]=s1&s2;}}
 if(m&0x3f800f){const u64*rc=RC+rcix(h,i,s,0); for(int l=0;l<25;l++)A[l]=x[l]; A[0]^=bc(rc[0]); rd8(A); A[0]^=bc(rc[1]); rd8(A); A[0]^=bc(rc[2]); for(int l=0;l<25;l++)y[l<2?yOa:l<4?yOb:l<8?yOc:l<16?yOd:l<17?yOe:l<24?yOf:yOg][l&7]=A[l]; if(m&15){lin(A,B); for(int l=0;l<25;l++)y[yLF+l/8][l&7]=B[l];}}
 if(m>>yAN)for(int u=0;u<8;u++)y[yAN][u]=x[u]&x[8+u];}
static int chk8(int h,int a,int*cnt){static thread_local V E[32][16][8],y[NSY][8]; memset(E,0,sizeof E); __mmask8 cm[8]={}; for(int u=0;u<8;u++)cm[CI.cls[h][a+u]]|=1<<u;
 for(int i=0;i<32;i++)for(int s=0;s<4;s++){u32 m=0; for(int c=0;c<8;c++)if(cm[c])for(int k:TL[c][i][s])m|=1<<CI.T[k].y; if(!m)continue; syms(h,i,s,a,m,y); for(int c=0;c<8;c++)if(cm[c])for(int k:TL[c][i][s]){Term&t=CI.T[k]; V*e=E[t.to][t.pl]+t.sh; for(int u=0;u<8;u++)if(UM[t.y]>>u&1)e[u]=_mm512_mask_xor_epi64(e[u],cm[c],e[u],y[t.y][u]);}}
 for(int u=0;u<8;u++){int c=CI.cls[h][a+u]; for(int k:LLc[c]){Loc&l=CI.L[k]; app(CI.lp[l.pat],&RW[GR(h,l.i,l.s)][0][a+u],(u64*)E[l.to][l.pl]+u,8);} for(int k:LDK[c])for(int j=0;j<8;j++)E[CI.C[k].to][CI.C[k].pl][j][u]^=CI.C[k].w[j];}
 for(int k:LPh[h]){LocP&p=CI.P[k]; if(p.a>>3==a>>3&&getb(&RW[GR(h,p.i,p.s)][0][p.a],p.bit,1))for(int j=0;j<8;j++)E[p.to][p.pl][j][p.a&7]^=S_->R[p.f][j]^CI.Rs[j];}
 int n=0; V*e=(V*)E; for(int k=0;k<4096;k++){__mmask8 m=_mm512_test_epi64_mask(e[k],e[k]); if(m)for(int u=0;u<8;u++)if(m>>u&1){int f=((short*)FT[CI.cls[h][a+u]])[k]; if(f!=DELF)n++,cnt[f]=1;}} return n;}
static void own(int c,int to,int pl,int u,int f){if(to>31||pl>15||u>7)DIE("address range") short&x=FT[c][to][pl][u]; if(x>=0&&x!=f)DIE("two families: %s, %s",CI.fam[x],CI.fam[f]) x=f;}
static void tpat(const Pat&P,int w,int c,int i){if(CALL[c][i])DIE("linear read of a call row") for(auto&p:P)if(!p.len||p.dst+p.len>w||p.src+(p.mode==pBC?1:p.len)>1600||p.mode==3||p.mode>=pMUL&&(w>128||p.mode>pMUL+15||p.len!=64||(p.src|p.dst)&63))DIE("piece range")}
}
using namespace circ;
void pubs(const Stm*s,u64(*w)[2]){memset(w,0,16*NPUB); memcpy(w[uPID],s->pid,31); memcpy((u8*)w[uPB]+1,s->pid,31);
#if RT==1
 memcpy(w[uA],s->a,32); memcpy(w[uID],s->idw,32); for(int j=0;j<2;j++)memcpy(w[uCM+4*j],s->cm[j],OM);
#endif
 memcpy(w[uRT],s->rt,64); w[uE][0]=s->e;w[uE1][0]=s->e+1;w[uFEE][0]=s->fee;w[uL][0]=s->l;w[uVP][0]=s->vpos;w[uVN][0]=s->vneg; sig_pubs(s,w);}
void circ_init(const u64*mu){if(RT==2)memcpy(CI.mu,mu,128); for(int k=0;k<1024;k++)MT[k/64][k%64]=circ::tm(CI.mu[k/64],1ULL<<k%64); static_assert(BETA<=31&&KS%64==0&&sizeof(Ports)==16*NPW,""); size_t n=(size_t)NGR*26*512+(4<<20); u8*p=(u8*)mmap(0,n,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); p=(u8*)(((u64)p+(2<<20)-1)&~(u64)((2<<20)-1)); madvise(p,n-(2<<20),MADV_HUGEPAGE); RW=(u64(*)[26][64])p;
 {u64 a[16],d[16]; memset(d,255,128); memcpy(a,d,128); memset(a,0,32); hh(a,PAD(24,0),a); hh(d,PAD(24,0),d); for(int j=1;j<29;j++){memcpy(a+8,d,64);memcpy(d+8,d,64);hh(a,PAD(25,j),a);hh(d,PAD(25,j),d);} memcpy(CI.Rs,a,64);}
 neq=64*(SIGROWS+18*RB); sig_classes(); classes(); cell(); CI.ne=neq; CI.npub=NPUB; if((neq+63)/64>544||e0.size()!=neq)DIE("NP") for(u32 e=0;e<neq;e++)if(CI.efam[e]==0xffff)DIE("hole") memset(FT,255,sizeof FT);
 static u8 seen[8][32][4][NSY][32][16]; for(size_t k=0;k<CI.T.size();k++){Term&t=CI.T[k]; if(UM[t.y]<<t.sh>255||seen[t.cl][t.i][t.s][t.y][t.to][t.pl]++||(t.y==yAN)==!!CALL[t.cl][t.i])DIE("term %zu",k) for(int u=0;u<8;u++)if(UM[t.y]>>u&1)own(t.cl,t.to,t.pl,u+t.sh,t.fam); TL[t.cl][t.i][t.s].push_back(k);}
 for(size_t k=0;k<CI.L.size();k++){Loc&l=CI.L[k]; tpat(CI.lp[l.pat],512,l.cl,l.i); for(auto&p:CI.lp[l.pat])for(int u=p.dst>>6;u<=(p.dst+p.len-1)>>6;u++)own(l.cl,l.to,l.pl,u,l.fam); LLc[l.cl].push_back(k);}
 for(size_t k=0;k<CI.C.size();k++){LocC&l=CI.C[k]; for(int u=0;u<8;u++)if(l.w[u]&&FT[l.cl][l.to][l.pl][u]!=l.fam)DIE("constant alone") LDK[l.cl].push_back(k);} for(size_t k=0;k<CI.P.size();k++)LPh[CI.P[k].h].push_back(k); for(auto&x:CI.E)tpat(CI.xp[x.pat],128,CI.cls[x.h][x.a],x.i); static u8 os[NGR]; for(auto&x:CI.O)if(x.s&1||os[GR(x.h,x.i,x.s)]++)DIE("omega cell")}
void fill(const Stm*s,const Wit*w,Ports*p){S_=s;W_=w;P_=p; pubs(s,PUB); memset(p,0,sizeof*p); memcpy(p->nu,w->nu,32); for(int h=0;h<BETA;h++)for(int k=0;k<4;k++){int i=h<12?30:h==12?0:31; memset(RW[GR(h,i,k)],0,(32-i)*sizeof*RW);} for(auto&f:PG)f();
#pragma omp parallel for schedule(dynamic)
 for(int h=0;h<BETA;h++){if(h<12)sig_block(h); else if(h>12)reads(h); _mm_sfence();} for(auto&f:PG2)f();}
int chk(const Stm*s,const Ports*p,std::vector<int>*bad){S_=s;P_=(Ports*)p; pubs(s,PUB); static int cnt[256]; memset(cnt,0,sizeof cnt); int n=0;
#pragma omp parallel for reduction(+:n) schedule(dynamic)
 for(int h=0;h<BETA;h++)for(int a=0;a<64;a+=8)n+=chk8(h,a,cnt); for(u32 e=0;e<CI.ne;e++)if(CI.efam[e]!=DELF&&ev(e,0,0))n++,cnt[CI.efam[e]]++; if(bad){bad->clear(); for(int f=0;f<256;f++)if(cnt[f])bad->push_back(f);} return n;}
// chkq: right after fill, only the equations that fill does not define (the tests); same verdict as chk there
int chkq(const Stm*s,const Ports*p){static std::vector<u32> t; if(t.empty())for(auto x:{"sig root","root gate","kx gate","wrap gate","dummy v",
#if RT==1
"out cm","dummy era",
#endif
"balance","change value","fee <= cap","cap <= w","l <= lmax"})for(u32 e=0,f=fam(x);e<CI.ne;e++)if(CI.efam[e]==f)t.push_back(e); int n=0; for(u32 e:t)n+=!!ev(e,0,0);
 static V y[NSY][8]; for(int h=13;h<BETA;h++)for(int a=0;a<64;a++){if(a%8==0)syms(h,30,3,a,1<<yOa,y); auto&g=RW[GR(h,31,1)]; const u64*r=RW[GR(h,31,2)][0][a]>>63?s->R[64*((h-13)%RB)+a]:CI.Rs; u64 d=(~g[11][a]^g[19][a]|g[7][a]^g[23][a])>>63|RW[GR(h,2,0)][25][a]>>62==3; for(int l=0;l<8;l++)d|=r[l]^y[l<2?yOa:l<4?yOb:yOc][l][a&7]; n+=!!d;} return n;}
