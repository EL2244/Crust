// signature_sha2.h: SLH-DSA-SHA2-128f: classes C (chains), F (general calls), L (stream), cross lists, fill
namespace circ{
struct Fs{int n=-1,id,all; u32 x;}; static Fs FS; static int fsn,fsl=-1; // test hook: xor x at point id of call n (general n < 546, chain step 546+15q+s)
typedef u32 U8 __attribute__((vector_size(32))); AI u32 fx(int i,u32 w){return fsn==FS.n&&i==FS.id?w^FS.x:w;} AI U8 fx(int i,U8 w){if(fsl>=0&&i==FS.id)w[fsl]^=FS.x; return w;}}
#define FX(i,w) circ::fx(i,w)
#include "sha_symbols.h"
namespace circ{
constexpr int aF=2,aL=41,aX=49,SIGROWS=96;
#define YS(y) (ySH+sh::y)
static Cell Cp(int q){return{q>>6,q&63,30,0};} static Cell Pq(int q){return{q>>6,q&63,30,1};} static int sl_(int n){return n<6?14*n+13:n<237?302+n:n<246?14*(n-231)+13:n<532?(n-246)/13*14+(n-246)%13:n<539?14*(n-517)+13:n;} // a layer a strip, two trees a strip
static Cell Gs(int n){n=sl_(n); return{HB,aF+n/14,2*(n%14),0};} static Cell Gp(int n){n=sl_(n); return{HB,aF+n/14,28+n%14/4,n%14&3};} static Cell Fi(int t){return{HB,aF+t,31,3};}
static Cell Lc(int l){return{HB,aF+l,31,2};} static Cell St(int g,int k){return{HB,aL+g,k<16?2*k:30,k/16};}
static int be(int o){return 32*(o>>2)+24-8*(o&3);} static int hb_(int l,int o){return 64*(l+(o>>2))+56-8*(o&3);} constexpr int CV[8]={40,41,42,49,43,44,45,46},FQ[8]={0,1,2,4,5,6,7,3};
typedef std::vector<std::pair<int,int>> BM_; // (dst, src) bits
static Pat mrg(BM_ m){std::sort(m.begin(),m.end()); Pat p; for(auto[d,s]:m)if(p.size()&&p.back().dst+p.back().len==d&&p.back().src+p.back().len==s)p.back().len++; else p.push_back(CP(s,d,1)); return p;}
static Q&bt(Q&q,Cell c,BM_ m){for(auto&p:mrg(m))q.a(c,p); return q;}
template<class F> static Q&by(Q&q,Cell c,int n,F f,int le=0,int d=0){BM_ m; for(int b=0;b<n;b++)for(int k=0;k<8;k++)m.push_back({(le?8*(d+b):be(d+b))+k,f(b)+k}); return bt(q,c,m);}
static Q&blk(Q&q,int n,int o,int len,int le=0){n+=o>>6; o&=63; int a=std::min(len,64-o); by(q,Gs(n),a,[o](int b){return be(o+b);},le); if(a<len)by(q,Gs(n+1),len-a,be,le,a); return q;} // bytes o.. of the blocks from call n
static Q&outq(Q&q,int n,int o=0,int le=0){return by(q,Gp(n),16,[o](int b){return hb_(8,o+b);},le);} static Q&chq(Q&q,int n,int le=0){return by(q,Gp(n),16,[](int b){return hb_(16,b);},le);}
static Q&kb_(Q&q,int o,u64 v){int p=be(o); return p<64?q.k(v<<p):q.k(0,v<<(p-64));}
static void sigw(Q&q,int w){int x=2*w,n=x/17,o=x%17; if(o<16)q.w(St(n/16,n%16+1),o); else q.w(St(n/16,n%16+1),16,1).w(St((n+1)/16,(n+1)%16+1),0,1,1); q.dport(tCT+w);}
static void shacall(int c,int i,int pi,int ps){for(int k=0;k<2;k++){int j=i+k; for(int s=1;s<4;s++){int p=4*s-4; Tm(c,j,s,YS(yRL0),j,p,0,"round T e");Tm(c,j,s,YS(yRL1),j,p+1,0,"round a carry"); Tm(c,j,s,YS(yRZ),j,p+2,0,"Z");Tm(c,j,0,(k?YS(yZe):YS(yZb))+s-1,j,p+2,0,"Z");
   const char*f=k||s>1?"state":"prefix"; Tm(c,j,s,YS(yRI),j,p+3,0,f); if(k||s>1)Tm(c,s>1?j:i,s>1?s-1:3,YS(yRO),j,p+3,0,f); else{Pat q; constexpr int l[8]={13,12,11,18,17,16,15,10}; for(int w=0;w<8;w++)q.push_back(CP(64*l[w],32*w,32)); Lo(c,pi,ps,j,3,q,f);}}
  Tm(c,j,0,YS(ySW0),j,12,0,"schedule");Tm(c,j,0,YS(ySW1),j,13,0,"schedule"); Tm(c,j,0,k?YS(yCK2):YS(yCK1),j,14,0,"K carry"); Tm(c,j,0,k?YS(yWI):YS(yWO),i+1,15,0,"W copy");}}
static void prow(int c,int pi,int ps,int p,int i){Tm(c,pi,ps,YS(yPL0),pi,p,0,"P T e");Tm(c,pi,ps,YS(yPL1),pi,p+1,0,"P a carry");Tm(c,pi,ps,YS(yPZ),pi,p+2,0,"P Z");Tm(c,i,0,YS(yZa),pi,p+2,0,"P Z");Tm(c,pi,ps,YS(yPF),pi,p+3,0,"P out d");}
static void sig_classes(){int c=cC; prow(c,30,1,0,0);
 for(int s=0;s<16;s++){int i=2*s,k=s>>2,yi=30+k/2,p=8+4*(k&1),d=128*(s&3); Pat x,a; for(int j=0;j<4;j++)x.push_back(CP(160+32*j,d+32*j+16,16)),x.push_back(CP(208+32*j,d+32*j,16)),a.push_back(CP(64*(14-j)+32,d+32*j,32));
  if(s==14)Lo(c,30,0,yi,p+1,{CP(640,d,128)},"chain x"); else Lo(c,(i+2)&31,0,yi,p+1,x,"chain x"); if(s==15)break; Lo(c,i+1,3,yi,p+2,a,"chain a");
  shacall(c,i,30,1); Tm(c,i,0,YS(yWA),i,15,0,"chain in"); Lo(c,30,0,i,15,{CP(0,0,160)},"chain in"); if(s)Ko(c,i,15,2,(u64)s<<48,"chain in"); Ko(c,i,15,4,0x8000ULL<<32,"chain in"); Ko(c,i,15,7,816ULL<<32,"chain in");}
 for(int k=0;k<4;k++){int yi=30+k/2,ys=2+(k&1),p=8+4*(k&1); Tm(c,yi,ys,YS(yYF),yi,p,0,"chain y"); Tm(c,yi,ys,YS(yYX),yi,p+1,0,"chain x"); Lo(c,yi,ys,yi,p+2,{LL(0,0,k<3?8:6)},"chain a");
  Lo(c,yi,ys,yi,p+3,{LL(16,0,2)},"chain mid"); Lo(c,30,1,yi,p+3,{CP(1280,0,96),CP(1568,96,32)},"chain mid"); Lo(c,yi,ys,yi,p+3,{LL(18,2,2)},"chain sig"); Lo(c,30,0,yi,p+3,{LL(6,2,2)},"chain sig"); Lo(c,yi,ys,yi,p+3,{CP(1280,256,4)},"chain gate"); Lo(c,30,0,yi,p+3,{CP(512+4*k,256,k<3?4:3)},"chain gate");}
 androw(c,31,0,"chain and"); Lo(c,31,0,31,4,{LL(0,0,6)},"and idle"); Lo(c,31,0,31,3,{LL(8,0,6)},"and idle");
 Lo(c,31,0,31,5,{LL(6,0,1),LL(14,1,1)},"mono in"); Lo(c,30,0,31,5,{CP(512,0,14),CP(513,64,14)},"mono in"); Ko(c,31,5,1,0x3fff,"mono in"); Lo(c,31,0,31,5,{LL(22,2,1)},"mono");
 {Pat p={LL(9,0,1)}; for(int s=0;s<15;s++)p.push_back(BC(512+s,0,__builtin_ctz(s+1)+1)); Lo(c,30,0,31,6,p,"readout");}
 Lo(c,31,0,31,7,{LL(7,0,1),PRE(1472,0,64),LL(15,1,1),PRE(1472,64,64)},"acc in"); Lo(c,30,0,31,7,{LL(12,0,1),LL(9,1,1)},"acc in"); Lo(c,31,0,31,7,{LL(7,2,1),LL(15,2,1),PRE(1472,128,64)},"acc sum"); Lo(c,30,0,31,7,{CP(832,128,9)},"acc sum");
 c=cF; for(int j=0;j<14;j++){int i=2*j,pi=28+j/4,ps=j&3,t=j<13?i+2:31; shacall(c,i,pi,ps); prow(c,pi,ps,4*ps,i); Pat q; for(int w=0;w<8;w++)q.push_back(CP(64*FQ[w]+32,32*w,32)); Tm(c,i+1,3,YS(yRO),t,15,0,"final"); Lo(c,pi,ps,t,15,q,"final");
  Tm(c,i,0,YS(ySM),i,13,4,"side mux"); constexpr int d[8]={16,96,48,0,80,32,112,64}; q.clear(); for(int w=0;w<8;w++)q.push_back(CP(1056+64*(w>>1)+16*(w&1),256+d[w],16)); Lo(c,pi,ps,i,13,q,"side mux");}
 c=cL; for(int i=1;i<32;i+=2){inner(c,i); entry(c,i,"stream in","stream in","stream in"); for(int g=0;g<4;g++){Lo(c,i-1,0,i,g<3?10+g:9,{g<3?LL(8*g,0,8):LL(24,3,1)},"stream in"); Lo(c,i<31?i+1:30,i/31,i,g<3?13+g:9,{g<3?LL(8*g,0,8):LL(24,4,1)},"stream out");} out8(c,i,i,13,"stream out"); Tm(c,i,3,yOd,i,14,0,"stream out");Tm(c,i,3,yOe,i,15,0,"stream out");Tm(c,i,3,yOf,i,15,0,"stream out");Tm(c,i,3,yOg,i,9,4,"stream out");}
 for(int h=0;h<13;h++)for(int a=0;a<64;a++)CI.cls[h][a]=h<12||a<aF?cC:a<aL?cF:a<aX?cL:cX;}
struct L8{V v; static constexpr int D2=0; AI L8 x(L8 a,L8 b){return{a.v^b.v};} AI L8 mu(L8 a,L8 b,u64){return{a.v&b.v};} AI L8 ck(L8 a,u64 c){return{a.v^circ::bc(c)};} AI L8 mk(L8 a,u64 m){return{a.v&circ::bc(m)};} AI L8 ro(L8 a,int n,u64 m){return{_mm512_rorv_epi32(a.v,_mm512_set1_epi32(n))&circ::bc(m)};}
 AI L8 pr(L8 a,int i,L8 b,int j){return{(i?_mm512_srli_epi64(a.v,32):a.v&circ::bc(sh::LO))|(j?b.v&circ::bc(sh::HI):_mm512_slli_epi64(b.v,32))};} static L8 pm(L8 a,int t){V r=circ::bc(0); for(int z=0;z<64;z++)if(sh::src(t,z)>=0)r|=rol(a.v,z-sh::src(t,z))&circ::bc(1ULL<<z); return{r};} AI L8 bc(L8 a,int z){return{_mm512_srai_epi64(rol(a.v,63-z),63)};}};
struct O8{V(*y)[8]; int n[sh::NS]; void put(int s,int u,L8 a){y[s][u]=a.v;n[s]=u+1;} void low(int s,int t){for(int u=0;u<n[t];u++)y[s][u]=y[t][u]&bc(sh::LO);}};
static void shbits(const V*x,u64 m,V(*y)[8]){int g=0; for(int s=0;s<sh::NS;s++)if(m>>s&1)g|=sh::GRP[s]; O8 o{y}; sh::syms((const L8*)x,o,g);}
static u64 (*GATE)(int q,u64 g);
AI u32&WD_(Cell c,int k){return ((u32*)&LN(c,k>>1))[k&1];} static u8&BY_(Cell c,int o){return ((u8*)&WD_(c,o>>2))[3-(o&3)];}
AI V pr8(U8 a,U8 b){return _mm512_cvtepu32_epi64((__m256i)a)|_mm512_slli_epi64(_mm512_cvtepu32_epi64((__m256i)b),32);} AI U8 w8(int h,int i,int s,int a,int k){return (U8)_mm512_cvtepi64_epi32(_mm512_srli_epi64(*(V*)&RW[GR(h,i,s)][k>>1][a],32*(k&1)));}
static const u8 RI_[9]={0,0,0,0,1,1,1,0,1},RS_[9]={0,1,2,3,1,2,3,0,0};
static void cmp8(const U8*cv,U8*W,U8*s,U8*o){using sh::rr; U8 a=cv[0],b=cv[1],c=cv[2],d=cv[3],e=cv[4],f=cv[5],g=cv[6],k=cv[7]; for(int r=0;r<64;r+=16)UN for(int j=0;j<16;j++){if(r){U8 x=W[(j+14)&15],y=W[(j+1)&15]; W[j]+=(rr(x,17)^rr(x,19)^x>>10)+W[(j+9)&15]+(rr(y,7)^rr(y,18)^y>>3);}
  U8 T=k+W[j]+sh::KK[r+j]+(rr(e,6)^rr(e,11)^rr(e,25))+(g^(e&(f^g))),n=T+(rr(a,2)^rr(a,13)^rr(a,22))+(a^((a^b)&(a^c))); k=g,g=f,f=e,e=d+T,d=c,c=b,b=a,a=n;} s[0]=a;s[1]=b;s[2]=c;s[3]=d; for(int j=0;j<4;j++)o[j]=s[j]+cv[j];}
static void sig_block(int h){if(FS.n<0)for(int s=0;s<15;s++)for(int a=0;a<64;a+=8){U8 H[9][50],cv[8],w[16]={},x[4],fin[8],o[8],m=-(w8(h,30,0,a,16)<<1>>s&1); for(int j=0;j<8;j++)cv[j]=w8(h,30,1,a,CV[j]); for(int j=0;j<5;j++)w[j]=w8(h,30,0,a,j); int t=s?s-1:0;
  for(int j=0;j<4;j++)x[j]=w8(h,30,0,a,12+j),x[j]^=m&(x[j]^w8(h,30+t/8,2+(t>>2&1),a,16+4*(t&3)+j)); w[5]=x[0]>>16|s<<16; for(int j=1;j<4;j++)w[5+j]=x[j-1]<<16|x[j]>>16; w[9]=x[3]<<16|0x8000; w[15]+=816; sh::fillc(cv,w,H,fin,o);
  for(int r=!!s;r<9;r++){auto&g=RW[GR(h,r?2*s+RI_[r]:30,r?RS_[r]:1)]; if(r){UN for(int l=0;l<26;l++)_mm512_stream_si512((V*)&g[l][a],l<25?pr8(H[r][2*l],H[r][2*l+1]):bc(0));}else for(int l=0;l<25;l++)*(V*)&g[l][a]=pr8(H[r][2*l],H[r][2*l+1]);}}} // step rows of blocks 0-11, from the glue
static void chains(int q0,int q1){for(int g=q0&~7;g<q1;g+=8){int h=g>>6,a=g&63; __mmask8 m=0; for(int u=0;u<8;u++)if(g+u>=q0&&g+u<q1){m|=1<<u; Cell c=Cp(g+u),r={h,a+u,31,0}; u64 nd=LN(c,9),x=LN(c,12),t=0x7fff&~msk(15^(nd&15)); if(GATE)t=GATE(g+u,t); LN(c,8)=t; fsn=546+15*(g+u); x+=FX(741,0u); u64 ci=(x+nd)^x^nd; LN(r,7)=x^ci;LN(r,15)=nd^ci;LN(r,23)=(x^ci)&(nd^ci); LN(r,6)=t&0x3fff;LN(r,14)=~t>>1&0x3fff;LN(r,22)=t&~t>>1&0x3fff; if(FX(742,0u))LN(r,22)=0; if(FX(743,0u))LN(r,6)=LN(r,22)=0;}
  static U8 H[9][50]; U8 cv[8],w[16]={},x[4],sg[4],md[4],fin[8],o[8],gt=w8(h,30,0,a,16); for(int j=0;j<8;j++)cv[j]=w8(h,30,1,a,CV[j]); for(int j=0;j<5;j++)w[j]=w8(h,30,0,a,j); for(int j=0;j<4;j++)x[j]=sg[j]=w8(h,30,0,a,12+j),md[j]=cv[j]; w[15]+=816;
  auto st=[&](int i,int s,int l,V v){_mm512_mask_store_epi64(&RW[GR(h,i,s)][l][a],m,v);};
  for(int s=0;s<16;s++){int yi=30+s/8,ys=2+(s>>2&1),u=2*(s&3); if(s<15){int n=FS.n-546-(FS.all?0:s); fsl=n>=0&&n%15==0&&n/15>>3==g>>3?n/15&7:-1; for(int j=0;j<4;j++)x[j]=FX(700+j,x[j]); if(!u)gt=FX(730,gt),sg[1]=FX(731,w8(h,30,0,a,13)),md[2]=FX(732,cv[2]); w[5]=x[0]>>16|s<<16; for(int j=1;j<4;j++)w[5+j]=x[j-1]<<16|x[j]>>16; w[9]=x[3]<<16|0x8000; U8 v[16]; for(int j=0;j<16;j++)v[j]=FX(710+j,w[j]); int fu=FS.n>=0||h==12; if(fu)sh::fillc(cv,v,H,fin,o); else cmp8(cv,v,fin,o); o[2]+=md[2]-cv[2]; fsl=-1;
    for(int r=fu?!!s:9;r<9;r++)UN for(int l=0;l<26;l++)st(r?2*s+RI_[r]:30,r?RS_[r]:1,l,l<25?pr8(H[r][2*l],H[r][2*l+1]):bc(0));} else for(int j=0;j<4;j++)fin[j]=w[10],o[j]=md[j];
   for(int k=0;k<2;k++){st(yi,ys,u+k,pr8(fin[2*k],fin[2*k+1])); st(yi,ys,8+u+k,pr8(o[2*k],o[2*k+1])); if(!u)st(yi,ys,16+k,pr8(md[2*k],md[2*k+1])),st(yi,ys,18+k,pr8(sg[2*k],sg[2*k+1]));} if(!u)st(yi,ys,20,pr8(gt>>s&15,w[10]));
   if(s<15)for(int j=0;j<4;j++)x[j]=sg[j]^(-(gt>>s&1)&(sg[j]^o[j]));} for(int k=0;k<2;k++)st(30,0,10+k,pr8(x[2*k],x[2*k+1]));}}
static void gcall(int n){Cell S=Gs(n),P=Gp(n); u32 cv[8],w[16],fin[8],o[8]; alignas(8) u32 H[9][50]; for(int j=0;j<8;j++)cv[j]=WD_(P,CV[j]); for(int j=0;j<16;j++)w[j]=WD_(S,j); fsn=n; sh::fillc(cv,w,H,fin,o); int k=5+4*(LN(S,25)>>63); for(int j=0;j<4;j++)H[0][33+2*j]=FX(700+j,w[k+j]<<16|w[k+j+1]>>16);
 for(int r=0;r<9;r++){Cell c=r?Cell{HB,S.a,S.i+RI_[r],RS_[r]}:P; for(int l=0;l<25;l++)LN(c,l)=((u64*)H[r])[l];}}
static void stream(int g){u64 A[25]; for(int l=0;l<25;l++)A[l]=LN(St(g,0),l); for(int k=1;k<17;k++){half(A,HB,aL+g,2*k-1); for(int l=0;l<25;l++)LN(St(g,k),l)=A[l];}}
static Cell sig_key(){return St(0,0);}
static void sig_pubs(const Stm*s,u64(*w)[2]){u8 b[80]={}; b[1]=31; memcpy(b+2,s->pid,31); memcpy(b+33,s->m,32); b[65]=0x80; b[78]=904>>8; b[79]=904&255; for(int i=0;i<80;i++)((u8*)w[uHM])[i^3]=b[i];}
static void cvq(Cell P,int from,const char*f,int e=-1){for(int t=0;t<2;t++){Q q(f,e<0?e:e+64*t); for(int j=0;j<4;j++)q.a(P,CP(32*CV[4*t+j],32*j,32)); q.is(); if(from<0)q.k(sh::IV[4*t]|(u64)sh::IV[4*t+1]<<32,sh::IV[4*t+2]|(u64)sh::IV[4*t+3]<<32); else outq(q,from,16*t); q.def();}}
static void run(int n,int from,int climb=0){cvq(Gp(n),from,from<0?"cv IV":from?"cv link":"cv mid"); wfree(Gp(n),256,32,"idle"); if(!climb)wfree(Gs(n),1663,1,"idle"); PG.push_back([n]{gcall(n);});}
static void padq(int n,int o,int pre,const char*f){int e=(o+72)/64*64,bits=8*(o+pre); for(int p=o;p<e;p+=16){int l=std::min(16,e-p); Q q(f); blk(q,n,p,l).is(); if(p==o)kb_(q,0,0x80); for(int b=e-2;b<e;b++)if(b>=p&&b<p+l)kb_(q,b-p,b&1?bits&255:bits>>8); q.def();}}
static void sigin(int n,int o,int w){PG.push_back([=]{for(int b=0;b<16;b++)BY_(Gs(n),o+b)=((u8*)W_->sig)[16*w+b];}); for(int b=0;b<16;b++)wfree(Gs(n),be(o+b),8,"sig");}
static void sig_cross(Cell vk){auto le=[](int b){return 8*b;};
 PG.push_back([]{for(int l=0;l<4;l++)LN(St(0,0),l)=W_->k[l];}); wfree(St(0,0),0,256,"k"); for(int t=2;t<13;t++)Q("stream key").w(St(0,0),2*t,t<12?2:1).is().k(t==8?PAD(22,0):0).def();
 for(int g=0;g<8;g++){if(g)for(int t=0;t<13;t++)Q("stream link").w(St(g,0),2*t,t<12?2:1).is().w(St(g-1,16),2*t,t<12?2:1).def(); PG.push_back([g]{stream(g);});}
 for(int t=0;t<4;t++){Q q(t?"seed pad":"seed"); q.w(Gs(0),2*t).is(); if(!t)by(q,vk,16,le); q.def();} run(0,-1);
 sigin(1,0,0); {Q q("ct R"); blk(q,1,0,16,1); sigw(q,0);} for(int t=1;t<8;t++){Q q(t<3?"hmsg vk":"hmsg m"); blk(q,1,16*t,16).is(); if(t<3)by(q,vk,16,[t](int b){return 128*t-128+8*b;}); else q.pub(uHM+t-3); q.def();} run(1,-1); run(2,1);
 for(int t=0;t<4;t++){Q q(t<2?"mgf head":"mgf digest"); q.w(Gs(3),2*t).is(); if(t<2)q.w(Gs(1),2*t); else outq(q,2,16*t-32); q.def();} run(3,-1);
 for(int n=4;n<6;n++){{Q q("mgf counter"); blk(q,n,0,4).is().k(n-4).def();} padq(n,4,64,"mgf pad"); run(n,3);}
 auto tb=[](int k){return be(8-k/8)+(k&7);};
 for(int l=0;l<22;l++){BM_ m[2]; for(int k=-3;k<63-3*!!l;k++){int d=k<0?be(13)+k+3:tb(k),o=k<0?33:32-k/8; if(l)m[0].push_back({d,tb(k+3)}); else m[o>>5].push_back({d,hb_(8,o&31)+(k<0?k+3:k&7)});} Q q("layer address"); q.w(Lc(l),0).is(); kb_(q,0,l); bt(bt(q,l?Lc(l-1):Gp(4),m[0]),Gp(5),m[1]).def();}
 auto adr=[&](int n,int l,int ty,int ht,u32 k,Cell c,BM_ m,const char*f){Q q(f),r(f); q.w(Gs(n),0).is(); by(q,Lc(l),ty==2?9:16,be); kb_(q,9,ty).def(); blk(r,n,16,6).is(); kb_(r,1,ht); kb_(r,5,k); bt(r,c,m).def();}; // index bit j at 48+j
 auto climb=[&](int n,int w,Cell c,int bit){{Q q("child"); chq(q,n).is(); outq(q,n-1).def();} Q("side").a(Gs(n),CP(1663,0,1)).is().a(c,CP(bit,0,1)).def(); padq(n,54,64,"climb pad"); for(int b=22;b<54;b++)wfree(Gs(n),be(b),8,"sig");
  PG.push_back([=]{int s=LN(Gs(n),25)>>63; for(int b=0;b<16;b++)BY_(Gs(n),38-16*s+b)=((u8*)W_->sig)[16*w+b],BY_(Gs(n),22+16*s+b)=BY_(Gp(n),132+8*(b>>2)+(b&3));}); run(n,0,1); Q q("ct path"); chq(blk(blk(q,n,22,16,1),n,38,16,1),n,1); sigw(q,w);};
 auto mb=[](int t,int k){int p=6*t+5-k; return hb_(8,p>>3)+7-(p&7);};
 for(int t=0;t<33;t++)for(int j=0;j<7;j++){int n=6+7*t+j; BM_ m; if(!j){for(int k=0;k<6;k++)m.push_back({k,mb(t,k)}); Q q("fors index"); bt(q.a(Fi(t),CP(0,0,12)).is().k(t<<6),Gp(4),m).def(); m.clear();} for(int k=j;k<12;k++)m.push_back({48+k-j,k}); adr(n,0,3,j,0,Fi(t),m,"fors address"); if(j)climb(n,1+7*t+j,Fi(t),j-1); else{sigin(n,22,1+7*t); padq(n,38,64,"fors pad"); run(n,0); Q q("ct fors"); blk(q,n,22,16,1); sigw(q,1+7*t);}}
 adr(237,0,4,0,0,vk,{},"T address"); for(int t=0;t<33;t++){Q q("fors root"); blk(q,237,22+16*t,16).is(); outq(q,12+7*t).def();} padq(237,550,64,"T pad"); for(int n=237;n<246;n++)run(n,n>237?n-1:0);
 for(int l=0;l<22;l++){int n=246+13*l; auto E=[](int q,int k){return q<768?(8*(q>>6)+k)*64+(q&63):-1;};
  for(int w=0;w<35;w++){int q=35*l+w; Cell c=Cp(q); cvq(Pq(q),0,"chain cv",E(q,0)); Q("chain tree",E(q,2)).w(c,0).is().w(Lc(l),0).def(); Q("chain addr",E(q,7)).a(c,CP(128,0,32)).is().k(w<<16).def();
   Q d(w<32?"digit":"checksum",E(q,3)); d.a(c,CP(576,0,4)).is().k(15); if(w<32)d.a(Gp(n-1),CP(hb_(8,w>>1)+4-4*(w&1),0,4)); else d.a(Cp(35*l+31),CP(832+4*(34-w),0,w==32?1:4)); d.def();
   Q x(w&&w<32?"acc link":"acc start",E(q,4)); x.w(c,12,1).is(); if(w&&w<32)x.a(Cp(q-1),CP(832,0,9)); x.def(); int o=16*(232+38*l+w); PG.push_back([c,o,q]{for(int b=0;b<16;b++)BY_(c,48+b)=((u8*)W_->sig)[o+b]; fsn=546+15*q; LN(c,13)=(LN(c,12)+LN(c,9)+FX(740,0u)+FX(741,0u))&511;});
   wfree(c,384,128,"sig"); wfree(c,512,15,"gates"); wfree(Pq(q),256,32,"idle"); for(int j=0;j<8;j++)wfree(Pq(q),64*j+32,32,"idle"); wfree({c.h,c.a,31,3},384,128,"idle"); Q s("ct chain",E(q,5)); by(s,c,16,[](int b){return be(48+b);},1); sigw(s,o/16);}
  PG.push_back([l]{chains(35*l,35*l+35);}); adr(n,l,1,0,0,vk,{},"T address"); for(int w=0;w<35;w++){Q q("chain to T",E(35*l+w,6)); blk(q,n,22+16*w,16).is().w(Cp(35*l+w),10).def();} padq(n,582,64,"T pad"); for(int j=0;j<10;j++)run(n+j,j?n+j-1:0);
  for(int j=0;j<3;j++){BM_ m; for(int k=j+1;k<3;k++)m.push_back({48+k-j-1,be(13)+k}); adr(n+10+j,l,2,j+1,0,Lc(l),m,"tree address"); climb(n+10+j,232+38*l+35+j,Lc(l),be(13)+j);}}
 for(int n=532;n<546;n++){wfree(Gs(n),0,512,"idle"); run(n,-1);}
 Q q("sig root"); outq(q,531,0,1).w(vk,2).end();}
}
