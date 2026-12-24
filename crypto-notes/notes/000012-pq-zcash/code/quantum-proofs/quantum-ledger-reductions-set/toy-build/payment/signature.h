// signature.h: SLH-DSA-SHAKE-128f: classes C, F, L (with the stream), cross lists, fill
namespace circ{
constexpr int aF=2,aL=19,aX=43,aW=RT==2?62:64,SIGROWS=84; // strips of block 12; bulk rows of cross equations
static Cell Cp(int q){return{q>>6,q&63,30,0};} static Cell Fc(int t){return{HB,aF+t/2,28,t&1};} static Cell Fa(int t,int j){int n=(6*(t&1)+j)/4+2; return{HB,aF+t/2,28+n/4,n&3};} static int Fu(int t,int j){return 2*((6*(t&1)+j)&3);}
static Cell Lc(int l){return{HB,aL+l,26,1};} static Cell La(int l){return{HB,aL+l,28,1};} static Cell Bk(int l,int j){return{HB,aL+l,16+2*j,1};} static Cell St(int g,int k){return{HB,aL+g,16+2*k,0};}
static Q&tw(Q&q,int l,int t){int x=2*t; if(x%17<16)return q.w(Bk(l,x/17),x%17); q.w(Bk(l,x/17),16,1); if(x<84)q.w(Bk(l,x/17+1),0,1,1); return q;}
static void sigw(Q&q,int w){int x=2*w,n=x/17,o=x%17; if(o<16)q.w(St(n/6,n%6+1),o); else q.w(St(n/6,n%6+1),16,1).w(St((n+1)/6,(n+1)%6+1),0,1,1); q.dport(tCT+w);}
static void sig_classes(){int c=cC; auto ai=[](int s){return s<12?30:31;}; auto as=[](int s){return s<12?1+s/4:0;};
 for(int s=0;s<15;s++){int i=2*s,u=2*(s&3); call24(c,i); entry(c,i,"chain in","chain pad","chain cap"); Lo(c,30,0,i,10,{LL(0,0,8)},"chain in"); if(s)Ko(c,i,10,5,(u64)s<<56,"chain in"),Lo(c,ai(s-1),as(s-1),i,10,{LL(16+2*((s-1)&3),6,2)},"chain in"); Ko(c,i,11,0,0x1F,"chain pad"); Ko(c,i,12,0,TOP,"chain cap");
  out8(c,i+1,i+1,13,"chain out",1); Lo(c,ai(s),as(s),i+1,13,{LL(8+u,0,2)},"chain out"); Lo(c,30,0,i+1,13,{LL(6,0,2)},"chain out");}
 for(int k=0;k<4;k++){androw(c,ai(4*k),as(4*k),"chain and"); Pat p; for(int s=4*k;s<4*k+4&&s<15;s++)p.push_back(BC(512+s,128*(s&3),128)); Lo(c,30,0,30,4+k,p,"chain gate"); Lo(c,ai(4*k),as(4*k),30,4+k,{LL(0,0,k<3?8:6)},"chain gate");}
 Lo(c,30,0,31,4,{LL(10,0,2),LL(6,0,2)},"chain end"); Lo(c,31,0,31,4,{LL(20,0,2)},"chain end");
 Lo(c,31,0,31,5,{LL(6,0,1),LL(14,1,1)},"mono in"); Lo(c,30,0,31,5,{CP(512,0,14),CP(513,64,14)},"mono in"); Ko(c,31,5,1,0x3fff,"mono in"); Lo(c,31,0,31,5,{LL(22,2,1)},"mono");
 {Pat p={LL(9,0,1)}; for(int s=0;s<15;s++)p.push_back(BC(512+s,0,__builtin_ctz(s+1)+1)); Lo(c,30,0,31,6,p,"readout");}
 Lo(c,31,0,31,7,{LL(7,0,1),PRE(1472,0,64),LL(15,1,1),PRE(1472,64,64)},"acc in"); Lo(c,30,0,31,7,{LL(12,0,1),LL(9,1,1)},"acc in"); Lo(c,31,0,31,7,{LL(7,2,1),LL(15,2,1),PRE(1472,128,64)},"acc sum"); Lo(c,30,0,31,7,{CP(832,128,9)},"acc sum");
 c=cF; for(int t=0;t<2;t++)for(int j=0;j<7;j++){int i=14*t+2*j; call24(c,i); entry(c,i,"fors in","fors pad","fors cap"); Pat p={LL(0,0,5),CP(320+j,376,std::min(8,12-j))}; if(j<4)p.push_back(CP(328+j,368,4-j)); p.push_back(LL(6+2*j,6,2)); Lo(c,28,t,i,10,p,"fors in"); Ko(c,i,10,4,3<<24,"fors in"); if(j)Ko(c,i,10,5,j<<24,"fors in");
   Ko(c,i,11,j?2:0,0x1F,"fors pad"); Ko(c,i,12,0,TOP,"fors cap"); if(j){Cell a=Fa(t,j-1); Lo(c,28,t,i,11,{LL(6+2*j,0,2)},"fors pad"); Lo(c,a.i,a.s,i,11,{LL(8+Fu(t,j-1),0,2)},"fors pad");}
   out8(c,i+1,i+1,13,"fors out",1); Lo(c,28,t,i+1,13,{LL(8+2*j,0,2)},"fors out"); if(j<6){Cell a=Fa(t,j); int u=Fu(t,j),k=(6*t+j)/4; Lo(c,a.i,a.s,i+1,13,{LL(16+u,0,2)},"fors out"); Lo(c,28,t,30,k,{BC(320+j,64*u,128)},"fors side");}}
 for(int k=0;k<3;k++){int n=k+2; androw(c,28+n/4,n&3,"fors and"); Lo(c,28+n/4,n&3,30,k,{LL(0,0,8)},"fors side");}
 c=cL; for(int j=0;j<5;j++){int i=2*j; call24(c,i); entry(c,i,"T in","T in","T cap"); Lo(c,16+i,1,i,10,{LL(0,0,8)},"T in"); Lo(c,16+i,1,i,11,{LL(8,0,8)},"T in"); Lo(c,16+i,1,i,12,{LL(16,0,1)},"T cap"); if(j){out8(c,i-1,i,10,"T in"); Tm(c,i-1,3,yOd,i,11,0,"T in"); Tm(c,i-1,3,yOe,i,12,0,"T cap");Tm(c,i-1,3,yOf,i,12,0,"T cap");Tm(c,i-1,3,yOg,i,9,3,"T cap");}}
 out8(c,1,1,13,"digest"); Lo(c,16,1,1,13,{LL(17,0,8)},"digest");
 for(int j=0;j<4;j++){int i=10+2*j; out8(c,i-1,i-1,13,"climb out",1); Lo(c,26,1,i-1,13,{LL(6+2*j,0,2)},"climb out"); if(j==3)break; Lo(c,28,1,i-1,13,{LL(16+2*j,0,2)},"climb out"); call24(c,i); entry(c,i,"climb in","climb pad","climb cap");
  Pat p={LL(0,0,4),LL(6+2*j,6,2)}; if(j<2)p.push_back(CP(313+j,376,2-j)); Lo(c,26,1,i,10,p,"climb in"); Ko(c,i,10,4,2<<24,"climb in"); Ko(c,i,10,5,(j+1)<<24,"climb in"); Lo(c,26,1,i,11,{LL(6+2*j,0,2)},"climb pad"); Lo(c,28,1,i,11,{LL(8+2*j,0,2)},"climb pad"); Ko(c,i,11,2,0x1F,"climb pad"); Ko(c,i,12,0,TOP,"climb cap");}
 androw(c,28,1,"climb and"); Lo(c,28,1,30,0,{LL(0,0,8)},"climb side"); Lo(c,26,1,30,0,{BC(312,0,128),BC(313,128,128),BC(314,256,128)},"climb side");
 for(int i=17;i<28;i+=2){inner(c,i); entry(c,i,"stream in","stream in","stream in"); for(int g=0;g<4;g++){Lo(c,i-1,0,i,g<3?10+g:9,{g<3?LL(8*g,0,8):LL(24,3,1)},"stream in"); Lo(c,i+1,0,i,g<3?13+g:9,{g<3?LL(8*g,0,8):LL(24,4,1)},"stream out");} out8(c,i,i,13,"stream out"); Tm(c,i,3,yOd,i,14,0,"stream out");Tm(c,i,3,yOe,i,15,0,"stream out");Tm(c,i,3,yOf,i,15,0,"stream out");Tm(c,i,3,yOg,i,9,4,"stream out");}
 for(int h=0;h<13;h++)for(int a=0;a<64;a++)CI.cls[h][a]=h<12||a<aF?cC:a<aL?cF:a<aX?cL:a<aW?cX:cW;}
static void climb(u64*A,Cell cp,int lL,Cell an,int u,int bit,const u64*sib){for(int k=0;k<2;k++){u64 y=A[k],b=y^sib[k],m=-(u64)bit,c=m&b; LN(an,u+k)=m; LN(an,8+u+k)=b; LN(an,16+u+k)=c; LN(cp,lL+k)=A[6+k]=y^c; A[8+k]=A[6+k]^b;} for(int l=10;l<25;l++)A[l]=0; A[10]=0x1F; A[16]=TOP;}
static void chains(int q0,int q1){for(int g=q0&~7;g<q1;g+=8){int h=g>>6,a=g&63; __mmask8 m=0; for(int u=0;u<8;u++)if(g+u>=q0&&g+u<q1){m|=1<<u; Cell c=Cp(g+u),r={h,a+u,31,0}; u64 nd=LN(c,9),x=LN(c,12),t=0x7fff&~msk(15^(nd&15)); LN(c,8)=t; u64 ci=(x+nd)^x^nd; LN(r,7)=x^ci;LN(r,15)=nd^ci;LN(r,23)=(x^ci)&(nd^ci); LN(r,6)=t&0x3fff;LN(r,14)=~t>>1&0x3fff;LN(r,22)=t&~t>>1&0x3fff;}
  auto&cp=RW[GR(h,30,0)]; V in[9],A[25],x[2]; for(int l=0;l<9;l++)in[l]=*(V*)&cp[l][a]; x[0]=in[6];x[1]=in[7];
  for(int s=0;s<15;s++){for(int l=0;l<25;l++)A[l]=l<6?in[l]:bc(0); A[5]^=bc((u64)s<<56); A[6]=x[0];A[7]=x[1];A[8]=bc(0x1F);A[16]=bc(TOP); if(h==12)half8(A,h,a,2*s,bc(0),m),half8(A,h,a,2*s+1,bc(0),m); else kf8(A); auto&r=RW[GR(h,s<12?30:31,s<12?1+s/4:0)]; V t=_mm512_maskz_set1_epi64(_mm512_test_epi64_mask(in[8],bc(1<<s)),-1);
   for(int k=0;k<2;k++){int u=2*(s&3)+k; V b=A[k]^in[6+k]; _mm512_mask_store_epi64(&r[u][a],m,t);_mm512_mask_store_epi64(&r[8+u][a],m,b);_mm512_mask_store_epi64(&r[16+u][a],m,t&b); x[k]=in[6+k]^(t&b);}} for(int k=0;k<2;k++)_mm512_mask_store_epi64(&cp[10+k][a],m,x[k]);}}
static void sig_block(int h){for(int s=0;s<15;s++)for(int a=0;a<64;a+=8){auto&cp=RW[GR(h,30,0)]; V A[25]; for(int l=0;l<25;l++)A[l]=l<8?*(V*)&cp[l][a]:bc(0); A[5]^=bc((u64)s<<56); A[8]=bc(0x1F);A[16]=bc(TOP); if(s)for(int k=0;k<2;k++)A[6+k]^=*(V*)&RW[GR(h,s<13?30:31,s<13?1+(s-1)/4:0)][16+2*((s-1)&3)+k][a]; half8(A,h,a,2*s,bc(0),255); half8(A,h,a,2*s+1,bc(0),255);}} // call rows of blocks 0-11, from the glue
static void fors(int t){static const u64 z[14]={}; const u64*w=t<33?W_->sig+2+14*t:z; Cell c=Fc(t); u64 A[25]={},I=LN(c,5)&0xfff; A[6]=LN(c,6)=w[0];A[7]=LN(c,7)=w[1];A[8]=0x1F;A[16]=TOP; for(int j=0;j<7;j++){if(j)climb(A,c,6+2*j,Fa(t,j-1),Fu(t,j-1),I>>(j-1)&1,w+2*j); for(int l=0;l<5;l++)A[l]=LN(c,l); A[4]^=3<<24; A[5]=j<<24|__builtin_bswap64(I>>j); half(A,HB,c.a,14*(t&1)+2*j);half(A,HB,c.a,14*(t&1)+2*j+1);} LN(c,20)=A[0];LN(c,21)=A[1];}
static void layer(int l){static const u64 z[6]={}; const u64*w=l<22?W_->sig+2*(232+38*l+35):z; Cell c=Lc(l); u64 A[25]={},kp=LN(c,4)>>56&7; for(int j=0;j<5;j++){for(int k=0;k<17;k++)A[k]^=LN(Bk(l,j),k); half(A,HB,c.a,2*j);half(A,HB,c.a,2*j+1); if(!j)for(int k=0;k<8;k++)LN(Bk(l,0),17+k)=A[k];}
 for(int j=0;j<3;j++){climb(A,c,6+2*j,La(l),2*j,kp>>j&1,w+2*j); for(int k=0;k<4;k++)A[k]=LN(c,k); A[4]=2<<24; A[5]=(j+1)<<24|kp>>(j+1)<<56; half(A,HB,c.a,10+2*j);half(A,HB,c.a,11+2*j);} LN(c,12)=A[0];LN(c,13)=A[1];}
static void stream(int g){u64 A[25]; for(int l=0;l<25;l++)A[l]=LN(St(g,0),l); for(int k=1;k<7;k++){half(A,HB,aL+g,15+2*k); for(int l=0;l<25;l++)LN(St(g,k),l)=A[l];}}
static Cell sig_key(){return St(0,0);} // k in lanes 0-3
static void sig_pubs(const Stm*s,u64(*w)[2]){u8*b=(u8*)w[uHM]; memset(b,0,80); b[1]=31; memcpy(b+2,s->pid,31); memcpy(b+33,s->m,32); b[65]=0x1F;}
static void sig_cross(Cell vk){ // vk: lanes 0-1 seed, 2-3 root
 PG.push_back([]{for(int l=0;l<4;l++)LN(St(0,0),l)=W_->k[l];}); wfree(St(0,0),0,256,"k"); for(int t=2;t<13;t++)Q("stream key").w(St(0,0),2*t,t<12?2:1).is().k(t==8?PAD(22,0):0).def();
 for(int g=0;g<24;g++){if(g&&g<21)for(int t=0;t<13;t++)Q("stream link").w(St(g,0),2*t,t<12?2:1).is().w(St(g-1,6),2*t,t<12?2:1).def();
#if RT==1
  if(g==21){PG.push_back([]{for(int l=0;l<4;l++)LN(St(21,0),l)=W_->ke[l];}); wfree(St(21,0),0,256,"ke"); for(int t=2;t<13;t++){Q q(t/2==2?"key salt":t==8?"key tag":"key zero"); q.w(St(21,0),2*t,t<12?2:1).is(); if(t/2==2)q.port(tNU+t-4); q.k(t==8?PAD(22,1):0).def();} if(KR)for(int t=0;t<4;t+=2)Q("omega").w(St(21,0),t).omega();}else
#endif
  if(g>20)wfree(St(g,0),0,1600,"idle"); PG.push_back([g]{stream(g);});}
 Cell D=Bk(23,0); PG.push_back([D]{LN(D,0)=W_->sig[0];LN(D,1)=W_->sig[1];}); wfree(D,0,128,"sig"); {Q q("ct R"); q.w(D,0); sigw(q,0);} for(int t=1;t<9;t++){Q q(t<3?"hmsg vk":"hmsg m"); q.w(D,2*t,t<8?2:1).is(); if(t<3)q.w(vk,2*t-2); else if(t<8)q.pub(uHM+t-3); else q.k(TOP); q.def();}
 for(int j=1;j<5;j++)wfree(Bk(23,j),0,1088,"idle"); for(int l=22;l<24;l++)wfree(Lc(l),0,320,"idle"); for(int l=0;l<24;l++)wfree(La(l),512,384,l<22?"sig":"idle"),wfree(La(l),896,128,"idle"); PG.push_back([]{layer(23);});
 for(int l=0;l<22;l++){Q("layer seed").w(Lc(l),0).is().w(vk,0).def(); Q q("tree index"),r("leaf index"); q.w(Lc(l),2).is().k((u64)l<<24); r.w(Lc(l),4,1).is(); if(!l)q.a(D,CP(1288,64,7)).a(D,CP(1296,72,56)),r.a(D,CP(1352,56,3)); else{for(int b=0;b<8;b++){q.a(Lc(l-1),CP(195+8*b,64+8*b,5)); if(b)q.a(Lc(l-1),CP(184+8*b,69+8*b,3));} r.a(Lc(l-1),CP(248,56,3));} q.def(); r.def();}
 for(int t=0;t<34;t++){Cell c=Fc(t); wfree(c,384,128,t<33?"sig":"idle"); for(int j=0;j<6;j++)wfree(Fa(t,j),512+64*Fu(t,j),128,t<33?"sig":"idle"); if(t==33){wfree(c,0,384,"idle"); PG.push_back([]{fors(33);}); break;}
  Q("fors seed").w(c,0).is().w(vk,0).def(); Q("fors tree").w(c,2).is().w(Lc(0),2).def(); Q q("fors index"); q.w(c,4).is().w(Lc(0),4,1).k(0,t<<6); for(int k=0,n;k<6;k+=n){int p=6*t+5-k; n=std::min(6-k,(p&7)+1); q.a(D,CP(1088+(p&~7)+7-(p&7),64+k,n));} q.def(); PG.push_back([t]{fors(t);});
  {Q s("ct fors"); s.w(c,6); sigw(s,1+7*t);} for(int j=0;j<6;j++){Q s("ct path"); s.w(c,8+2*j).w(Fa(t,j),8+Fu(t,j)).w(Fa(t,j),16+Fu(t,j)); sigw(s,2+7*t+j);}}
 auto head=[](int l,int src,int ty,int n){for(int t=0;t<43;t++)if(t<3||t>=3+n){Q q(t<3?"T head":"T pad"); tw(q,l,t).is(); if(t<3)q.w(Lc(src),2*t,t<2?2:1); q.k(t==2?ty<<24:t==3+n?0x1F:t==42?TOP:0).def();}};
 head(22,0,4,33); for(int t=0;t<33;t++){Q q("fors root"); tw(q,22,3+t).is().w(Fc(t),20).def();} PG.push_back([]{layer(22);});
 for(int l=0;l<22;l++){Cell L=Lc(l); {Q q("layer msg"); q.w(L,14).is(); if(l)q.w(Lc(l-1),12); else q.w(Lc(22),6).w(La(22),16); q.def();} auto E=[](int q,int k){return q<768?(7*(q>>6)+k)*64+(q&63):-1;};
  for(int w=0;w<35;w++){int q=35*l+w; Cell c=Cp(q); Q("chain seed",E(q,0)).w(c,0).is().w(L,0).def(); Q("chain tree",E(q,1)).w(c,2).is().w(L,2).def(); Q("chain addr",E(q,2)).w(c,4).is().w(L,4,1).k(0,w<<24).def();
   Q d(w<32?"digit":"checksum",E(q,3)); d.a(c,CP(576,0,4)).is().k(15); if(w<32)d.a(L,CP(896+4*(w^1),0,4)); else d.a(Cp(35*l+31),CP(832+4*(34-w),0,w==32?1:4)); d.def();
   Q x(w&&w<32?"acc link":"acc start",E(q,4)); x.w(c,12,1).is(); if(w&&w<32)x.a(Cp(q-1),CP(832,0,9)); x.def(); int o=2*(232+38*l+w); PG.push_back([c,o]{LN(c,6)=W_->sig[o];LN(c,7)=W_->sig[o+1];LN(c,13)=(LN(c,12)+LN(c,9))&511;}); wfree(c,384,128,"sig"); wfree(c,512,15,"gates"); Q s("ct chain",E(q,5)); s.w(c,6); sigw(s,o/2);}
  PG.push_back([l]{chains(35*l,35*l+35);}); head(l,l,1,35); for(int w=0;w<35;w++){Q q("chain to T",E(35*l+w,6)); tw(q,l,3+w).is().w(Cp(35*l+w),10).def();} PG.push_back([l]{layer(l);});
  for(int j=0;j<3;j++){Q s("ct path"); s.w(L,6+2*j).w(La(l),8+2*j).w(La(l),16+2*j); sigw(s,232+38*l+35+j);}}
 Q("sig root").w(Lc(21),12).w(vk,2).end();}
}
