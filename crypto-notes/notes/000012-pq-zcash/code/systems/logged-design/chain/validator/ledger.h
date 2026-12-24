// ledger.h: net record, state, forms, log, block rules.
#include "hashes.h"
#include "slh_dsa.h"
typedef __int128 I;
struct J{B s;vector<J> a;map<B,J> o;const J&operator[](const char*k)const{auto i=o.find(k);if(i==o.end()){fprintf(stderr,"json %s\n",k);exit(2);}return i->second;}u64 n()const{return stoull(s);}};
static J jp(const char*&p){J j;auto ws=[&]{while(*p==' '||*p=='\n'||*p==','||*p==':')p++;if(!*p)exit(2);};ws();if(*p=='"'){for(p++;*p&&*p!='"';)j.s+=*p++;if(!*p++)exit(2);}else if(*p=='['){for(p++;ws(),*p!=']';)j.a.push_back(jp(p));p++;}else if(*p=='{'){for(p++;ws(),*p!='}';){B k=jp(p).s;j.o[k]=jp(p);}p++;}else while(!strchr(" ,]}\n",*p))j.s+=*p++;return j;}
static const char*RN[]={"E","LAG","LA","MD","RIPE","PRC","RS","ROOM","SUB","BCAP","GROUPS","NSEAL","SLOW","XN","TCAP","NIT","SCAP","HCAP","RCAP","BURN","ROUTES","UG","UA","UB","US","DS","UL","UT","UE","DE","DT","UN","UK","DN","USIG","UID","NC","NZ"};
enum{E_,G0,LAM,MD,RIPE,PRC,RS,ROOM,SUB,BCAP,GROUPS,NSEAL,SLOW,XN,TCAP,NIT,SCAP,HCAP,RCAP,BURN,ROUTES,UG,UA,UB_,US,DS,UL,UT,UE,DE,DT,UN,UK,DN,USIG,UID,NC,NZ,NRULE};
struct Br{u64 t0,r[NRULE];bool Q;vector<u32> K;B bd,f0,n0;};
static B PID,P0;static u64 T0,EE,GG0,LA;static vector<Br> BR;
static Br&brat(u64 t){size_t i=BR.size()-1;while(i&&BR[i].t0>t)i--;return BR[i];}
static u64 idx(u64 l){return min<u64>((l>GG0?l-GG0:0)/EE,1023);}
struct Rd{const B&s;size_t p=0;const char*e;Rd(const B&x,const char*er="parse"):s(x),e(er){}bool end(){return p==s.size();}B get(size_t n){if(s.size()-p<n)NO(e);p+=n;return s.substr(p-n,n);}u64 n(int k){return LE(get(k).data(),k);}
 u64 leb(u64 cap){u64 x=0;for(int i=0;;i+=7){u8 c=n(1);if(i>28)NO(e);x|=(u64)(c&127)<<i;if(c<128){if(i&&!c)NO("canon");break;}}if(x>=cap)NO(e);return x;}void fin(){if(!end())NO(e);}};
static B leb(u64 x){B s;for(;x>127;x>>=7)s+=(char)(x|128);return s+(char)x;}
static B nm(const B&y){B s=H(12,0,y,32);s[0]=(s[0]&~1)|(~s[0]>>1&1);return s;}
static B hc(u64 c,const B&x){return H(31,1ull<<48|c<<40|x.size(),x,32);} static B tq(u64 c,const B&x){return H(31,2ull<<48|c<<40|x.size(),x,32);}
static B Zc(const char*r,u64 pl,const B&d){return G(r,le(pl,8)+d,2,40);}
static B mkcm(const B&ow,const B&al,int j,u64 v){return H2(7,v,ow,al+(char)j+PID,62);}
struct File{B rec,nr,fw;u64 N,T;shared_ptr<File> up;u32 n;}; // after n files
typedef shared_ptr<File> FP;struct Mint{B ow;u64 v;};
struct St{int up;u64 t;B hh,rt,lw;vector<B> fr;I pool;vector<Mint> mints;vector<B> names;FP f;};
struct Coin{int b;u64 v,ripe;B aw;};
static vector<St> ST;static vector<int> CH;static vector<File*> FL;static map<B,int> BYH;static unordered_map<B,vector<int>> NAMES,SPENT;static unordered_map<B,vector<Coin>> MADE;static B ZN[41],PADN[29];
static bool on(int b){u64 h=ST[b].t-T0;return h<CH.size()&&CH[h]==b;}
static void setch(int b){CH.resize(ST[b].t-T0+1,-1);for(int x=b;x>=0&&CH[ST[x].t-T0]!=x;x=ST[x].up)CH[ST[x].t-T0]=x;File*f=ST[b].f.get();FL.resize(f->n+1,0);for(;f&&FL[f->n]!=f;f=f->up.get())FL[f->n]=f;}
static bool filed(u64 e,const B&n){auto i=NAMES.find(n+le(e,2));if(i!=NAMES.end())for(int b:i->second)if(on(b))return 1;return 0;}
static const Coin*held(const B&id){auto i=MADE.find(id);if(i==MADE.end())return 0;const Coin*c=0;int k=0;for(auto&x:i->second)if(on(x.b)){k++;if(!c||ST[x.b].t>=ST[c->b].t)c=&x;}auto j=SPENT.find(id);if(j!=SPENT.end())for(int b:j->second)k-=on(b);return k>0?c:0;}
static FP addfile(FP u,const B&rec,u64 N,const B&fw){auto f=make_shared<File>();f->rec=rec;f->N=N;f->up=u;f->n=u->n+1;f->nr=G("nr",le(u->n,4)+u->nr+G("rec",rec));f->T=u->T+LE(&rec[6],2);f->fw=fw;return f;}
static vector<u8> up1(int tag,int ht,const vector<u8>&x,const B&pad){size_t n=x.size()/64,h=(n+1)/2;vector<u8> o(64*h);for(size_t i=0;i<n/2;i++)hr(tag,ht,&x[128*i],128,&o[64*i]);if(n&1){u8 b[128];memcpy(b,&x[64*(n-1)],64);memcpy(b+64,pad.data(),64);hr(tag,ht,b,128,&o[64*(h-1)]);}return o;}
static FP closef(FP u,vector<array<u64,4>>&k,bool Q){u64 N=k.size(),f=u->n;sort(k.begin(),k.end(),[](auto&a,auto&b){for(int i=4;i--;)if(a[i]!=b[i])return a[i]<b[i];return false;});B fw=u->fw;
 if(Q){fw=Zc("c.zn",f,fw+le(N,8));for(u64 i=0;i<N;i+=2)fw=Zc("c.zf",f<<32|i,fw+B((char*)&k[i],i+1<N?64:32));}
 k.insert(k.begin(),array<u64,4>{});k.resize(N+4,{~0ull,~0ull,~0ull,~0ull});vector<u8> x(64*(N/3+1));for(u64 j=0;j<=N/3;j++)hr(24,0,&k[3*j],128,&x[64*j]);B tops;for(int h=0;h<28;h++){if(h==19)tops.assign(x.begin(),x.end());x=up1(25,h+1,x,PADN[h]);}
 return addfile(u,le(f,4)+'\1'+(char)19+le(tops.size()/64,2)+B(64,0)+B(x.begin(),x.end())+tops,N,fw);}
static B zid(const St&s,File*fe){return Zc("c.zt",min<u64>(s.t,1<<25),s.lw+fe->fw).substr(0,32);}
struct Form{u32 n,R,C,l,e,p,ex,step,route=0;u64 fee,floor;i64 vb;B tp,ev,a,cm,nf,stubs,m,lam;vector<B> ids;vector<pair<B,u64>> outs;vector<u32> pl;size_t tl;};
struct Cont{u32 e,step;bool pair;File*tab;};
struct Node{int ty,mk[4]={},f,nr;B omb;struct{B root;int dep,pl;u64 v;}r[8];struct{int ty=0,pi=0,ch=-1;B name,nv;}s[4];u32 S=0;bool live=0;};
struct Item{int k,i;}; // 0 full, 1 head, 2 top
static const int GB4[8]={10,20,14,14,14,9,18,17},GB1[8]={10,19,14,14,17,20};
struct Log{vector<Node> N;vector<vector<Item>> L;vector<u32> ord;vector<pair<u32,u32>> mv;};
static int NCN; // generate only: write a non-canonical log
static B wlog(Log&g){map<pair<int,B>,u32> rn;map<vector<pair<int,B>>,u32> bn;B re,tr,bits;u32 ne=0,nbit=0;auto pb=[&](int x){if(!(nbit&7))bits+='\0';bits.back()|=x<<(7-(nbit++&7));};
 function<void(int)> w=[&](int i){auto&n=g.N[i];vector<pair<int,B>> t;bool same=1,nw=1;for(int k=0;k<n.nr;k++){t.push_back({n.r[k].dep,n.r[k].root});same&=n.r[k].dep==n.r[0].dep&&n.r[k].pl==n.r[0].pl;nw&=!rn.count(t[k]);int b=(n.f==4?GB4:GB1)[k]-6;for(u64 q=n.r[k].v>>b;q--;)pb(1);pb(0);while(b--)pb(n.r[k].v>>b&1);}
  nw&=set<pair<int,B>>(t.begin(),t.end()).size()==t.size();B pt;bool reg=NCN!=1&&same&&(nw||bn.count(t));if(reg){if(nw){u32 k=bn.size();bn[t]=k;ne++;re+=(char)(16*n.nr+t[0].first);for(auto&x:t){u32 k=rn.size();rn[x]=k;re+=x.second;}}pt=leb(bn[t])+(char)n.r[0].pl;}
  else for(int k=0;k<n.nr;k++){if(!rn.count(t[k])||NCN==2){u32 q=rn.size();rn[t[k]]=q;ne++;re+=(char)(16+t[k].first)+t[k].second;}pt+=leb(rn[t[k]])+(char)n.r[k].pl;}
  int m=NCN==3&&n.f==1?64:0;for(int c=0;c<n.f;c++)m|=n.mk[c]<<2*c;tr+=(char)((n.ty^(NCN==10))+128*!reg);tr+=(char)m+n.omb+pt;for(int c=0;c<n.f;c++)if(n.mk[c]==2)w(n.s[c].ch);else if(n.mk[c]==3)tr+=(char)n.s[c].ty+le(n.s[c].pi,2)+n.s[c].name+n.s[c].nv;};
 for(auto&l:g.L){tr+=leb(l.size());for(size_t i=0;i<l.size();){size_t k=i;while(k<l.size()&&!l[k].k)k++;tr+=leb(k-i);i=k;if(i<l.size())w(l[i++].i);}}
 if(NCN==4)ne++,re+=B(65,16);if(NCN==5)bits+='\0';if(NCN==6&&nbit&7)bits.back()|=1;if(NCN==8)bits.clear();B o=leb(g.L.size())+leb(ne)+re+leb(bits.size())+bits;bool id=NCN!=7&&NCN!=9;if(NCN==9&&g.ord.size())g.ord.pop_back();for(size_t i=0;i<g.ord.size();i++)id&=g.ord[i]==i;o+=leb(id?0:g.ord.size());if(!id)for(u32 x:g.ord)o+=le(x,2);o+=leb(g.mv.size());for(auto&x:g.mv)o+=le(x.first,2)+(char)x.second;return o+tr;}
static Log rlog(Br&b,const B&s){Log g;Rd r(s,"log");g.L.resize(r.leb(256));vector<pair<int,B>> rs;vector<pair<u32,u32>> bt;for(u64 k=r.leb(1<<28);k--;){int x=r.n(1),c=x>>4;if(!c)NO("vlog");if(c>1)bt.push_back({rs.size(),c});while(c--)rs.push_back({x&15,r.get(64)});}
 B bits=r.get(r.leb(1<<28));size_t bp=0;auto gb=[&]{if(bp>=8*bits.size())NO("log.bits");int x=(u8)bits[bp/8]>>(7-bp%8)&1;bp++;return x;};vector<u32> od(r.leb(s.size()));for(auto&x:od)x=r.n(2);g.mv.resize(r.leb(s.size()));for(auto&x:g.mv)x.first=r.n(2),x.second=r.n(1);
 auto nx=[&]{u32 k=g.ord.size();if(od.size()){if(k>=od.size())NO("vcover");k=od[k];}else if(k>>16)NO("vcover");g.ord.push_back(k);return (int)k;};
 function<int(u64)> t=[&](u64 d){if(d>b.r[HCAP])NO("vnode.h");Node n;int x=r.n(1),m=r.n(1);n.ty=x&127;if(b.Q||!(n.ty&2)||n.ty/4>=(int)b.K.size())NO("vnode.ty");n.f=n.ty&1?1:4;n.nr=n.ty&1?6:8;n.omb=r.get(16);
  if(x>>7)for(int k=0;k<n.nr;k++){auto&q=rs[rs.size()?r.leb(rs.size()):(NO("vlog"),0)];n.r[k].dep=q.first;n.r[k].root=q.second;n.r[k].pl=r.n(1);}else{if(bt.empty())NO("vlog");auto q=bt[r.leb(bt.size())];if((int)q.second!=n.nr)NO("vlog");int pl=r.n(1);for(int k=0;k<n.nr;k++)n.r[k].dep=rs[q.first+k].first,n.r[k].root=rs[q.first+k].second,n.r[k].pl=pl;}
  for(int k=0;k<n.nr;k++){u64 v=0;while(gb())if(++v>255)NO("vnode.nonce");for(int q=(n.f==4?GB4:GB1)[k]-6;q--;)v=2*v+gb();n.r[k].v=v;}
  int me=g.N.size();g.N.push_back(n);for(int c=0;c<n.f;c++){n.mk[c]=m>>2*c&3;if(n.mk[c]==1)n.s[c].ch=nx();else if(n.mk[c]==2)n.s[c].ch=t(d+1);else if(n.mk[c]==3)n.s[c].ty=r.n(1),n.s[c].pi=r.n(2),n.s[c].name=r.get(32),n.s[c].nv=r.get(16);else n.s[c].name=B(32,0);}g.N[me]=n;return me;};
 for(auto&l:g.L){u64 n=r.leb(1<<14);while(l.size()<n){for(u64 k=r.leb(n-l.size()+1);k--;)l.push_back({0,nx()});if(l.size()<n)l.push_back({2,t(1)});}}r.fin();if(wlog(g)!=s)NO("vlog.canon");return g;}
static u64 cd(u64 a,u64 b){return (a+b-1)/b;}
static bool FIX;static vector<B> due(u64 t){u64*R=brat(t).r;vector<B> lv;if(t>=T0+R[MD]){auto&M=ST[CH[t-R[MD]+1-T0]].mints;B al;for(size_t i=0;i<M.size();i++){if(!(i&255))al=H(31,sub(4)+(1ull<<38)+i/256,le(t-R[MD],8),32);lv.push_back(mkcm(M[i].ow,al,i&255,M[i].v));}}return lv;}
static B adv(St&o,int up,vector<B>&lv){const St&s=ST[up];u64 t=s.t,era=t/EE;Br&b1=brat(t+1);
 o.up=up;o.t=t+1;o.fr=s.fr;o.lw=s.lw;o.rt=s.rt;o.f=s.f;if(!(t>>25)){vector<u8> x(64*max<size_t>(lv.size(),1));for(size_t i=0;i<lv.size();i++){lv[i]+=le(era+4096,2);memcpy(&x[64*i],lv[i].data(),64);if(b1.Q)o.lw=Zc("c.zl",t<<15|i,o.lw+lv[i]);}
  B z=ZN[15];if(lv.size()){for(int h=0;h<15;h++)x=up1(23,h+1,x,ZN[h]);z.assign(x.begin(),x.end());}bool kept=0;for(int h=0;h<25;h++)if(t>>h&1)z=H2(23,16+h,o.fr[h],z);else{if(!kept)o.fr[h]=z;kept=1;z=H2(23,16+h,z,ZN[15+h]);}o.rt=z;}
 if(o.t%EE==0&&era<1023){vector<array<u64,4>> k;auto ad=[&](const St&q){for(auto&n:q.names){k.emplace_back();memcpy(&k.back(),n.data(),32);}};ad(o);for(u64 h=max(era*EE,T0)+1;h<=t;h++)ad(ST[CH[h-T0]]);o.f=closef(s.f,k,b1.Q);}
 File*fe=o.f.get();while(fe->n>idx(o.t))fe=fe->up.get();return o.rt+fe->nr+(b1.Q?zid(o,fe):B());}
#ifdef PROOFS
#include "proofs/block.h"
#endif
static B check(const B&blk,int up){setch(up);St o;const St&s=ST[up];u64 t=s.t,era=t/EE;Br&b=brat(t),&b1=brat(t+1);u64*R=b.r;if(blk.size()>R[BCAP])NO("vcap.bytes");Rd r(blk);u64 y=r.n(4);if(y!=t+1)NO("parent");r.get(32);B hrt=r.get(64),hnr=r.get(32),hz=b1.Q?r.get(32):B(),dg=r.get(32),hd=blk.substr(0,r.p),col[12],cs;int NCOL=12;
 for(int i=0;i<NCOL;i++){col[i]=r.get(r.leb(1<<28));cs+=hc(i,col[i]);}r.fin();if(hc(NCOL,cs)!=dg)NO("vhead.col");B bw=b.bd;o.hh=hc(NCOL+1,bw+hd);
 auto coin=[&](Rd&q){u64 v=q.n(8);if(!v||v>>51)NO("tr.v");q.get(12);return make_pair(q.get(32),v);};
 Rd c0(col[0]),c1(col[1]),c2(col[2]),c3(col[3]),c4(col[4]),c5(col[5]),c6(col[6]),c7(col[7]),c8(col[8]),c11(col[11]);vector<pair<B,u64>> cb(c0.leb(1025));size_t p0=c0.p;for(auto&x:cb)x=coin(c0);B cbb=col[0].substr(p0,c0.p-p0);o.mints.resize(c0.leb(1025));I ms=0;for(auto&m:o.mints){m.ow=c0.get(64);c0.get(12);m.v=c0.n(7);if(m.v>>51)NO("vsum.mv");ms+=m.v;}c0.fin();
 vector<B> lv=due(t);
 vector<Form> Fm;vector<Cont> C;unordered_set<B> nb,tk;map<B,Coin> mk;I fees=0,burn=0;o.pool=s.pool+ms;u64 room=lv.size(),us=0;
 auto make=[&](const B&id,pair<B,u64>&x,u64 ripe){if(mk.count(id)||(held(id)&&!tk.count(id)))NO("tr.made");mk[id]={(int)ST.size(),x.second,ripe,x.first};};
 while(!c1.end()){Form f;size_t q0=c1.p;u64 w0=c1.n(8),w1=c1.n(1);f.fee=w0>>15|(w1&3)<<49;int cl=w1>>2&3;if(w1>>7)NO("canon");u64 dl=(t-w0)&32767;if(dl>t-T0||dl>=LA)NO("vanchor.life");f.l=t-dl;
  if(cl==3){u32 x=c1.n(2);f.n=x&4095;f.R=(x>>12)+1;if(f.n<2)NO("vform.n");}else f.n=cl+2;f.C=(f.n+1)/2;u32 lo=min<u64>(f.C,R[RS]);if(cl<3)f.R=lo;else if(f.n<5&&f.R==lo)NO("canon");if(f.R<lo||f.R>min(f.C,16u))NO("vform.R");
  f.vb=w1&64?(i64)(c1.n(7)<<8)>>8:0;f.ex=w1&16?c1.n(4):0;f.tl=w1&32?c1.leb(1<<20):0;if((w1&64&&!f.vb)||(w1&16&&!f.ex)||(w1&32&&!f.tl))NO("canon");if(llabs(f.vb)>>51)NO("vform.vbal");if(f.ex&&f.ex<t)NO("vform.exp");
  f.pl.resize(f.n);for(auto&x:f.pl)x=c1.leb(1<<19);f.e=idx(f.l);f.p=(f.l+LA-1)/EE>f.e;f.step=0;while(f.step<b.K.size()&&b.K[f.step]<f.e)f.step++;if(f.step==b.K.size())NO("vform.step");
  B sig;if(f.tl){size_t a=c7.p;f.route=c7.n(1);f.ids.resize(c7.n(1));for(auto&x:f.ids)x=c7.get(38);f.outs.resize(c7.n(1));for(auto&x:f.outs)x=coin(c7);f.tp=col[7].substr(a,c7.p-a);size_t k=f.ids.size();
   if(!k&&f.outs.empty())NO("canon.tp");if(f.route>2||!f.route!=!k||!(R[ROUTES]>>f.route&1))NO("tr.route");f.ev=c7.get((f.route==1?164:f.route?64:0)+64*k);if(f.route==2)sig=c11.get(17088);
   if(f.tl!=f.tp.size()+f.ev.size()+sig.size())NO("canon.ts");}
  f.a=c2.get(32*f.C);f.cm=c3.get(62*f.n);f.nf=c4.get(32*f.n<<f.p);u32 sh=(f.C+7)/8;f.stubs=c8.get(420*sh+180*f.R);u64 by=c1.p-q0+f.tl+f.a.size()+f.cm.size()+f.nf.size()+f.stubs.size();B lam;
  for(u32 x:f.pl){u32 k=min(20u,x);B tl=c5.get(k),d=H(31,sub(0)+x,c6.get(x-k)+tl,32);lam+=d;by+=x;}f.floor=by*R[PRC];if(f.fee<f.floor)NO("vform.floor");
  B nR=le(f.n+65536*f.R,4),cm1=f.cm.substr(62),d=P0+bw+nR+le(f.vb,8)+H(31,sub(0)+(1ull<<38)+f.tp.size(),le(f.ex,8)+f.tp,32)+f.a+cm1+lam;f.m=H(16,d.size(),d,32);f.lam=lam;
  File*fe=FL[f.e];
  for(u32 i=0;i<f.n;i++){for(u32 k=0;k<=f.p;k++){B x=f.nf.substr(32*(k*f.n+i),32);if(filed(f.e+k,x))NO(k?"vname.1":"vname.0");if(f.e+k==era&&nb.count(x))NO("vname.blk");}B x=f.nf.substr(32*((era-f.e)*f.n+i),32);nb.insert(x);o.names.push_back(x);}
  for(u32 i=0;i<f.n;i++)lv.push_back(f.cm.substr(62*i,62));room+=f.n;if(room>=R[ROOM])NO("vcap.room");
  I bal=0;B kd,LS;if(f.route==1){kd=f.ev.substr(100,64);if(nm(H2(13,f.n,f.ev.substr(0,32)+B(8,0)+f.ev.substr(32,4),H2(14,3,f.ev.substr(36,64),kd)))!=f.a.substr(0,32))NO("tr.ring");}if(f.route==2)LS=tq(1,'\1'+f.ev.substr(0,64));
  for(size_t i=0;i<f.ids.size();i++){auto&x=f.ids[i];if(!tk.insert(x).second)NO("tr.once");auto q=mk.find(x);const Coin*c=q!=mk.end()?&q->second:held(x);if(!c)NO("tr.once");if(c->ripe>t)NO("tr.ripe");bal-=c->v;
   size_t a=f.ev.size()-64*(f.ids.size()-i);B bb=f.ev.substr(a,32),ot=f.ev.substr(a+32,32);if(c->aw!=tq(2,f.route==1?tq(0,bb+PID+kd)+ot:ot+tq(4,bb+LS)))NO("tr.aw");}
  if(f.route==2&&!f.ex)NO("tr.exp");if(f.route==2&&!slh(f.ev.substr(0,32),"pq clear",f.m+LS,sig))NO("tr.sig");
  for(size_t i=0;i<f.outs.size();i++){bal+=f.outs[i].second;make(f.m+le(i,2)+le(f.ids.empty()?y:0,4),f.outs[i],0);}if(bal!=f.vb)NO("tr.bal");fees+=f.fee;burn+=f.floor;o.pool-=(I)f.vb+f.fee;us+=R[UG]*f.C+R[UA]*f.R+R[USIG]*(f.route==2)+R[UID]*f.ids.size();
  for(u32 g=0;g<f.C;g++){Cont c;c.e=f.e;c.step=f.step;c.pair=g<f.R;c.tab=fe;C.push_back(c);}if(C.size()>R[GROUPS])NO("vcap.groups");Fm.push_back(move(f));}
 c2.fin();c3.fin();c4.fin();c5.fin();c6.fin();c7.fin();c8.fin();c11.fin();if(room>=R[ROOM])NO("vcap.room");
 if((Fm.size()||o.mints.size())&&((t+R[MD])>>25||(t+R[MD])/EE>=1023))NO("vcap.end");
 {B tx=tq(3,cbb);I tk=ms;for(size_t i=0;i<cb.size();i++){tk+=cb[i].second;make(tx+le(i,2)+le(y,4),cb[i],t+R[RIPE]);}u64 k=o.mints.size()+cb.size();if(k)burn+=(I)R[PRC]*R[BURN]*(k-1);if(tk>R[SUB]+fees-burn)NO("vsum.cb");if(o.pool<0)NO("vsum.pool");}
 {B w=adv(o,up,lv);if(FIX)throw w;if(w.compare(0,64,hrt))NO("vhead.rt");if(w.compare(64,32,hnr))NO("vhead.nr");if(w.substr(96)!=hz)NO("vhead.zid");}
 if(Fm.empty()){if(col[9].size()||col[10].size())NO("vcover.empty");}
 else{Log g=rlog(b,col[9]);auto&N=g.N;size_t ns=g.L.size();if(ns>R[NSEAL])NO("vcap.seals");if(N.size()>C.size()+R[XN])NO("vcap.nodes");{Rd q(col[10]);for(size_t i=ns;i--;)q.get(q.leb(1<<28));q.fin();}
  vector<u8> seen(C.size());for(u32 x:g.ord){if(x>=C.size())NO("vcover");if(seen[x]++)NO("vcover.once");}if(g.ord.size()!=C.size())NO("vcover.all");map<u32,u32> mv;for(auto&x:g.mv){if((mv.size()&&mv.rbegin()->first>=x.first)||x.second>=ns)NO("vcover.move");mv.insert(x);}
  vector<vector<Item>> it(ns);size_t used=0;function<void(int,u32)> hw=[&](int i,u32 j){auto&n=N[i];for(int c=0;c<n.f;c++)if(n.mk[c]==2)hw(n.s[c].ch,j);else if(n.mk[c]==1){auto q=mv.find(n.s[c].ch);if(q!=mv.end()){if(q->second==j)NO("vcover.move");used++;}it[q!=mv.end()?q->second:j].push_back({1,n.s[c].ch});}};
  for(u32 j=0;j<ns;j++)for(auto&x:g.L[j]){it[j].push_back(x);if(x.k)hw(x.i,j);}if(used!=mv.size())NO("vcover.move");
  for(size_t i=N.size();i--;){auto&n=N[i];int u=n.ty|3;n.S=0;n.live=0;set<u32> ks,es;for(int k=0;k<n.nr;k++){if(n.r[k].dep!=n.r[0].dep)NO("vnode.one");if((u64)n.r[k].dep>R[RCAP]||n.r[k].pl>>n.r[k].dep)NO("vnode.pl");}
   for(int c=0;c<n.f;c++){auto&q=n.s[c];if(n.mk[c]==1){auto&x=C[q.ch];q.ty=4*x.step+(x.pair?4:1);q.pi=8;n.live=1;ks.insert(x.step);if(es.insert(x.e).second)us+=cd(x.tab->T,R[DN]);}if(n.mk[c]==2){auto&x=N[q.ch];q.ty=x.ty;q.pi=x.S+cd(x.S,32);n.live=1;}
    if(n.mk[c]){if(!(q.ty>0&&q.ty<=u+1&&(q.ty&2||q.ty>u-7)))NO("vnode.list");if(q.ty&2?q.pi<9:q.pi!=8)NO("vnode.pi");}n.S+=q.pi;}if(!n.live)NO("vnode.live");if(n.S<8||n.S>R[SCAP])NO("vnode.S");us+=R[UN]+R[UK]*ks.size();}
  u64 slow=0;for(auto&l:it){if(l.empty()||l.size()>R[NIT])NO("vseal.items");map<int,int> k;set<u32> es;set<pair<int,u32>> te;for(auto&x:l)if(!x.k)k[2*C[x.i].step+C[x.i].pair]++;us+=R[UL];for(auto&x:k)if(x.second>2)us+=R[UT];
   for(auto&x:l)if(x.k==2)slow++,us+=R[US];else if(!x.k){auto&c=C[x.i];int y=2*c.step+c.pair;u64 T=c.tab->T;if(es.insert(c.e).second)us+=R[UE]+cd(T,R[DE]);if(k[y]>2){us+=R[UB_];if(te.insert({y,c.e}).second)us+=cd(T,R[DT]);}else slow++,us+=R[US]+cd(T,R[DS]);}}
  if(t%EE<GG0&&era>=1&&era<=1023)us+=cd(FL[era]->N*(R[NC]+(b.Q?R[NZ]:0)),1000*GG0);if(slow>R[SLOW])NO("vcap.slow");if(us>R[TCAP])NO("vcap.time");
#ifdef PROOFS
  if(getenv("FILES"))checkProofs(b,Fm,g,it,col[10]);
#endif
 }
 if(!BYH.count(o.hh)){int me=ST.size();for(auto&n:o.names)NAMES[n+le(era,2)].push_back(me);for(auto&x:tk)SPENT[x].push_back(me);for(auto&x:mk)MADE[x.first].push_back(x.second);BYH[o.hh]=me;ST.push_back(o);}return o.hh;}
static B mkpid(u64 E,u64 g,u64 L,u64 M){auto S=[](B s){return "S"+le(s.size(),4)+s;};auto N=[](u64 x){return "I"+le(x,16);};map<B,u64> t;u64 i=0,z=31ull<<51;for(auto n:{"vk","kd","ak","nk","pk","ow","cm","k1","k2","nf","dm","nm","B","D","fe","tx","en","ch","pd","w1","w2","st","nd","fl","fn"})t[n]=++i<<51;t["fm"]=z+sub(0);t["po"]=z+sub(1);t["pn"]=z+sub(2);t["pp"]=z+sub(3);t["bn"]=z+sub(4);t["hc"]=z+(1ull<<48);t["tq"]=z+(2ull<<48);
 B d=S("net toy")+S("TurboSHAKE256 1F; G one-block BLAKE2b-512")+"L"+le(t.size(),4);for(auto&x:t)d+="L"+le(2,4)+S(x.first)+N(x.second);return G("c.pid",d+N(62)+N(15)+S("logged")+N(1)+N(E)+N(g)+N(L)+N(M),1,31);}
// the ranges that the rules and the proofs rely on
static bool inrange(const Br&b){const u64*x=b.r;bool k=b.K.size()&&b.K.size()<5&&b.K.back()<1023;for(size_t i=1;i<b.K.size();i++)k&=b.K[i-1]<b.K[i];
 return k&&!(b.t0>>32)&&!(x[E_]>>32)&&x[G0]&&x[LAM]<=1<<15&&x[G0]<=x[E_]&&x[LAM]<=x[E_]-x[G0]&&x[PRC]&&x[RS]&&x[RS]<=16&&x[ROOM]<=1<<14&&x[BCAP]<=1<<28&&x[NIT]<=1<<13&&x[SCAP]<=1<<14&&x[HCAP]<=16&&x[RCAP]<=8&&x[DS]&&x[DE]&&x[DT]&&x[DN];}
static void net(const J&j){s2init();PID=unhex(j["pid"].s);P0=PID+'\0';T0=j["T0"].n();B pb(32,0);
 for(auto&x:j["BR"].a){Br b{};b.t0=x["t0"].n();b.Q=x["stage"].s=="Q";for(auto&k:x["K"].a)b.K.push_back(k.n());auto&rr=x["rules"];B d=P0+pb+le(b.t0,4)+(char)(2-b.Q)+(char)b.K.size();for(u32 k:b.K)d+=le(k,2);for(int i=0;i<NRULE;i++)d+=le(b.r[i]=rr[RN[i]].n(),8);b.f0=unhex(x["f0"].s);b.n0=unhex(x["n0"].s);pb=b.bd=G("br",d+b.f0+b.n0);if(hex(b.bd)!=x["bd"].s){fprintf(stderr,"bd differs\n");exit(2);}
  if(!inrange(b)||b.f0.size()!=32||b.n0.size()!=32||(BR.size()&&BR.back().t0>=b.t0)){fprintf(stderr,"branch record out of range\n");exit(2);}
  BR.push_back(b);if(b.r[E_]!=BR[0].r[E_]||b.r[G0]!=BR[0].r[G0]||b.r[LAM]!=BR[0].r[LAM]||b.r[MD]!=BR[0].r[MD]){fprintf(stderr,"timing rules must agree on every branch\n");exit(2);}}
 if(BR.empty()){fprintf(stderr,"no branch record\n");exit(2);}if(PID!=mkpid(BR[0].r[0],BR[0].r[1],BR[0].r[2],BR[0].r[3])){fprintf(stderr,"pid differs\n");exit(2);}EE=BR[0].r[E_];GG0=BR[0].r[G0];LA=BR[0].r[LAM];ZN[0]=B(64,0);for(int h=0;h<40;h++)ZN[h+1]=H2(23,h+1,ZN[h],ZN[h]);PADN[0]=H(24,0,B(128,-1));for(int h=0;h<28;h++)PADN[h+1]=H2(25,h+1,PADN[h],PADN[h]);
 St g;g.up=-1;g.t=T0;g.hh=B(32,0);g.rt=ZN[40];g.lw=zf(P0,40);g.fr.assign(ZN+15,ZN+40);g.pool=0;g.f=make_shared<File>();g.f->nr=G("nr",P0);g.f->fw=g.lw;g.f->n=g.f->N=g.f->T=0;bool ok=j["pre"].a.size()>=min<u64>(T0/EE,1023);for(auto&x:j["pre"].a)ok&=x.s.size()>=272;if(!ok){fprintf(stderr,"records of earlier eras are missing or short\n");exit(2);}for(auto&x:j["pre"].a)g.f=addfile(g.f,unhex(x.s),0,g.lw);ST.push_back(g);BYH[g.hh]=0;}
