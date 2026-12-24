// Toy extractor for the masked merge tree: ideal IOPs, a lazily sampled G with replays, and a toy hash that is additive in its first word,
// so that the attacker programs can make collisions. This file holds the objects, the verifier and the key reader.
// -DNODE_ABOVE puts a one-slot node above the cap.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef vector<u64> W;
const u64 P=(1ULL<<61)-1; u64 ad(u64 a,u64 b){return (a+b)%P;} u64 sb(u64 a,u64 b){return (a+P-b)%P;} u64 ml(u64 a,u64 b){return (__uint128_t)a*b%P;}
u64 inv(u64 a){u64 r=1,e=P-2; while(e){if(e&1)r=ml(r,a); a=ml(a,a); e>>=1;} return r;}
u64 mx(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^x>>31;}
u64 mix(initializer_list<u64> l){u64 h=7; for(u64 x:l)h=mx(h*0x9e3779b97f4a7c15ULL+x+1); return h%P;}
struct Call{u64 x0,rest,out;}; typedef vector<Call> CL;
u64 H(u64 x0,u64 rest,CL*c=0){u64 o=ad(x0,rest); if(c)c->push_back({x0,rest,o}); return o;}   // rest = mix(tag, words): h opens twice by the first word
bool pairin(const CL&a,const CL&b){for(auto&x:a)for(auto&y:b)if(x.out==y.out&&x.rest!=y.rest)return 1; return 0;}
int EPS=24,ELL=16,ZB=2,OFF=0; enum{R_=2,LST=4,DEP=3,CAPS=256,NU=6}; const double A0=1./16;
enum{oCLIMB=1,oORD=2,oESC=4,oCHG=8,oPAIR=16,oTAG=32,oESCE=64,oNAME=128,oSZ=256,oA=512,oUNF=1024,oLATE=2048,oPIN=4096,vANY=8192,oPORT=16384,oTWO=32768,oHP=65536,oOMK=131072}; // switches; the last four act at the node above. oPIN|oCLIMB: no climb, but an entry pins the child's header; vANY: variant in which any slot takes a content, values of all rounds hold the header, and R comes from the value listed at s_2
bool bad(u64 pre,u64 coin){return mix({99,pre,coin})%EPS==0;}
struct En{int k=0; u64 lb=0,j=0,om=0,a[2]={0,0},hh=0; u64 h()const{return mix({1,(u64)k,lb,j,om,(OFF&oA)?0:a[0],(OFF&oA)?0:a[1],hh});} u64 full()const{return mix({1,(u64)k,lb,j,om,a[0],a[1],hh});} u64 nm()const{return mix({2,(u64)k,lb,j,om});}};
struct An{u64 lk,aux,a[2];};
struct Tu{int d,ht,pi[2]; u64 D[3],q[3],lb,ql; An r[3]; int S()const{return pi[0]+pi[1];}};
struct Wd{u64 om[2]; En r0[2]; u64 nonce;};
struct Hd{u64 k; En en[2]; u64 eta(CL*c=0)const{return H(k,mix({3,en[0].h(),en[1].h()}),c);} u64 id()const{return mix({k,en[0].h(),en[1].h()});}};
struct LB{Hd hd; u64 t[3],m1,m2,om,e[2],sib[3]; u64 rest(int i)const{return i==0?mix({4,m1}):i==1?mix({5,m1,m2}):mix({6,m1,m2,om,e[0],e[1]});} u64 dig(int i,CL*c=0)const{return H(t[i],rest(i),c);}
 u64 val(int i)const{return mix({i&&!(OFF&vANY)?0:hd.id(),t[i],rest(i)});} u64 id()const{return mix({hd.id(),hd.en[0].full(),hd.en[1].full(),t[0],t[1],t[2],rest(2),sib[0],sib[1],sib[2]})|1;}};
unordered_map<u64,Tu> TU; unordered_map<u64,Wd> WD; unordered_map<u64,LB> BD; unordered_map<u64,int> CT; unordered_map<u64,char> MEMO; unordered_map<u64,u64> XD; // XD: record words solved after a parent's coins
u64 up(u64 x,u64 s,int j,int i,CL*c=0){return j?H(s,mix({7,(u64)i,x}),c):H(x,mix({7,(u64)i,s}),c);}
u64 leaf1(u64 eta,u64 dig,CL*c=0){return H(eta,mix({8,dig}),c);}
u64 kap(const Tu&t,int i){return mix({9,t.r[1].aux,(u64)i})|1;}
u64 F(const En&e,const Tu&t){u64 u=mix({10,(u64)e.k,e.lb,t.r[1].aux}); if(!XD.empty()){auto x=XD.find(u); if(x!=XD.end())return ad(u,x->second);} if(e.k==2)u=ad(ad(ad(u,ml(kap(t,0),e.a[0])),ad(ml(kap(t,1),e.a[1]),ml(kap(t,2),e.om))),ad(ml(kap(t,3),e.j),ml(kap(t,4),e.hh))); return u;}
u64 tv(u64 lb){return mix({11,lb})|1;} u64 ev(const Wd&w,const Tu&t){return ad(ml(w.om[0],t.r[1].a[0]),ml(w.om[1],t.r[1].a[1]));}
bool valid(u64 sl,const En&e);
u64 hone(const LB&b,const Tu&t,int c){const Wd&w=WD[b.m1]; return valid(w.om[c],w.r0[c])?F(w.r0[c],t):mix({12,b.m1,t.r[1].aux,(u64)c});}
u64 coin(const Tu&t,int i){return mix({t.r[i].aux,t.r[i].a[0],t.r[i].a[1]});}
bool iop(const LB&b,const Tu&t){for(int i=0;i<3;i++)if(bad(b.rest(i),coin(t,i)))return 1; return b.om==ev(WD[b.m1],t)&&b.e[0]==hone(b,t,0)&&b.e[1]==hone(b,t,1);}
void lcalls(const LB&b,const Tu&t,int j,int i,CL&c){u64 x=b.dig(i,&c); if(!i)x=leaf1(b.hd.eta(&c),x,&c); if(!i||t.d)up(x,b.sib[i],j,i,&c);}
bool check0(const Tu&t,u64 j,u64 om,u64 sl){auto it=BD.find(sl); if(it==BD.end()||j>>t.d)return 0; const LB&b=it->second; if(b.om!=om)return 0;
 for(int i=0;i<3;i++){u64 x=b.dig(i); if(!i)x=leaf1(b.hd.eta(),x); if(!i||t.d)x=up(x,b.sib[i],j,i); if(x!=t.D[i])return 0;} return iop(b,t);}
bool valid(u64 sl,const En&e){if(e.k==1){auto i=CT.find(e.lb); return i!=CT.end()&&i->second&&sl==tv(e.lb);} if(e.k!=2)return 0; u64 k=mix({sl,e.full()}); auto m=MEMO.find(k); if(m!=MEMO.end())return m->second;
 auto i=TU.find(e.lb); bool r=i!=TU.end()&&check0(i->second,e.j,e.om,sl)&&BD[sl].e[0]==e.a[0]&&BD[sl].e[1]==e.a[1]&&(!(OFF&oPIN)||BD[sl].hd.id()==e.hh); return MEMO[k]=r;}
struct PR{int t,j,p,c; u64 om;}; struct Pl{vector<PR> r; vector<array<int,2>> cp; u64 id()const{u64 h=13; for(auto&x:r)h=mix({h,(u64)x.t,(u64)x.j,(u64)x.p,(u64)x.c,x.om}); for(auto&x:cp)h=mix({h,(u64)x[0],(u64)x[1]}); return h;}};
struct Row{Hd hd; u64 dig,sib,a[2];}; struct K3{u64 x[3]; bool operator==(const K3&o)const{return !memcmp(x,o.x,24);}};
struct CW{K3 ke,m[R_]; Pl pl; vector<Row> r; u64 body; u64 id()const{u64 h=mix({14,ke.x[0],ke.x[1],ke.x[2],pl.id(),body}); for(auto&k:m)h=mix({h,k.x[0],k.x[1],k.x[2]}); for(auto&x:r)h=mix({h,x.hd.id(),x.hd.en[0].full(),x.hd.en[1].full(),x.dig,x.sib,x.a[0],x.a[1]}); return h;}};
unordered_map<u64,Pl> PL; unordered_map<u64,CW> CWS;
u64 tgf(const K3&k,CL*c=0){return H(k.x[0],mix({15,k.x[1],k.x[2]}),c);} u64 pad(const K3&k){return ad(k.x[2],mix({16,k.x[1]}));}
K3 line(const K3&k,const K3&m,u64 z){K3 y; for(int i=0;i<3;i++)y.x[i]=ad(k.x[i],ml(z,m.x[i])); return y;}
#ifndef NODE_ABOVE
struct View{W list,tb; u64 E,tg,root,t[4],c0,c1,idx,n[4],d[4],q[4],col; An r[4]; u64 z[R_]; K3 y[R_]; int pos;
#else
struct View{W list,tb; u64 E,tg,root,t[4],c0,c1,idx,n[4],d[4],q[4],col; An r[4]; u64 z[R_]; K3 y[R_]; int pos; u64 hE,htg,ht,omk,sw[2],st[3],sn[3],sd[3],sq[3],som; An sr[3]; u64 hrest()const{return mix({20,hE,htg,root,hn});} u64 hn; u64 bid()const{return mix({71,val(0),val(1),val(2),val(3)})|1;} u64 srest(int i)const{return i?mix({73,srest(i-1),sn[i]}):mix({72,sw[0],sw[1],sn[0]});} u64 sval(int i)const{return mix({st[i],srest(i)});} u64 sc(int i)const{return mix({sr[i].aux,sr[i].a[0],sr[i].a[1]});} u64 cc(int i)const{return mix({r[i].aux,r[i].a[0],r[i].a[1]});}
#endif
 u64 rest(int i)const{return i==0?mix({20,E,tg,root,n[0]}):i==1?mix({21,rest(0),c0,c1,idx,n[1]}):mix({22,rest(i-1),n[i]});} u64 val(int i)const{return mix({t[i],rest(i)});} u64 elk()const{return r[OFF&oESC?0:1].lk;}};
int So(int pi){return pi/2;} int need_pi(int S){return 2*S;}
bool shape(const Pl&p,const View&v){int n=p.r.size(); if(!n||p.r[0].t||p.r[0].j||p.cp.size()!=v.list.size())return 0; set<pair<int,int>> s;
 for(int i=0;i<n;i++){auto&x=p.r[i]; if((size_t)x.t>=v.tb.size())return 0; const Tu&t=TU[v.tb[x.t]]; if(x.j>>t.d)return 0; if(!i)continue; if(!(OFF&oORD)&&make_pair(p.r[i-1].t,p.r[i-1].j)>=make_pair(x.t,x.j))return 0;
  if(x.p<0||x.p>=n||x.c>>1||(size_t)p.r[x.p].t>=v.tb.size()||!s.insert({x.p,x.c}).second)return 0; const Tu&u=TU[v.tb[p.r[x.p].t]]; if(u.pi[x.c]<9||t.ht>=u.ht||!(OFF&oSZ)&&u.pi[x.c]<need_pi(t.S()))return 0;}
 for(auto&x:p.cp)if(x[0]<0||x[0]>=n||x[1]>>1||!s.insert({x[0],x[1]}).second||(TU[v.tb[p.r[x[0]].t]].pi[x[1]]!=8&&!(OFF&vANY)))return 0; return 1;}
En rowen(const CW&w,const View&v,int i){En e; e.k=2; e.lb=v.tb[w.pl.r[i].t]; e.j=w.pl.r[i].j; e.om=w.pl.r[i].om; e.a[0]=w.r[i].a[0]; e.a[1]=w.r[i].a[1]; if(OFF&oPIN)e.hh=w.r[i].hd.id(); return e;}
void rcalls(const Row&r,int j,CL&c){up(leaf1(r.hd.eta(&c),r.dig,&c),r.sib,j,0,&c);}
bool rel(const CW&w,const View&v,int pts=1){if(!shape(w.pl,v)||w.r.size()!=w.pl.r.size()||tgf(w.ke)!=v.tg||ad(w.pl.id(),pad(w.ke))!=v.E)return 0; for(int i=0;i<R_*pts;i++)if(!(line(w.ke,w.m[i],v.z[i])==v.y[i]))return 0; int n=w.r.size();
 auto edge=[&](int p,int c,const En&e){return w.r[p].hd.en[c].h()==e.h()&&w.r[p].a[c]==F(e,TU[v.tb[w.pl.r[p].t]]);};
 for(int i=0;i<n;i++){auto&x=w.pl.r[i]; if(!(OFF&oCLIMB)&&up(leaf1(w.r[i].hd.eta(),w.r[i].dig),w.r[i].sib,x.j,0)!=TU[v.tb[x.t]].D[0])return 0; if(i&&!edge(x.p,x.c,rowen(w,v,i)))return 0;}
 for(size_t g=0;g<v.list.size();g++){En e; e.k=1; e.lb=v.list[g]; if(!edge(w.pl.cp[g][0],w.pl.cp[g][1],e))return 0;} return valid(w.body,rowen(w,v,0));}
#ifndef NODE_ABOVE
bool capok(const View&v){for(int i=0;i<4;i++)if(H(v.t[i],v.rest(i))!=v.d[i])return 0; if(v.col!=ad(v.c0,ml(v.c1,v.pos+1)))return 0; for(int i=0;i<3;i++)if(bad(v.rest(i),v.r[i].aux))return 1; auto w=CWS.find(v.c0); return w!=CWS.end()&&rel(w->second,v);}
#else
bool capok(const View&v){for(int i=0;i<4;i++)if(H(v.t[i],v.rest(i))!=v.d[i])return 0; for(int i=0;i<4;i++)if(bad(v.rest(i),v.cc(i)))return 1; auto w=CWS.find(v.c0); return w!=CWS.end()&&rel(w->second,v)&&((OFF&oOMK)||v.omk==ad(ml(v.c0,v.r[1].a[0]),ml(v.c1,v.r[1].a[1])));}
unordered_map<u64,View> CB; View on(const View&b,const View&r){View y=r; y.E=b.E;y.tg=b.tg;y.root=b.root;y.c0=b.c0;y.c1=b.c1;y.idx=b.idx; memcpy(y.t,b.t,32); memcpy(y.n,b.n,32); return y;} bool bok(u64 id,const View&r){auto b=CB.find(id); return b!=CB.end()&&capok(on(b->second,r));}
u64 sev(const u64*w,const View&v){return ad(ml(w[0],v.sr[1].a[0]),ml(w[1],v.sr[1].a[1]));} bool shok(const View&v){for(int i=0;i<3;i++)if(bad(v.srest(i),v.sc(i)))return 1; return bok(v.sw[0],v)&&v.som==sev(v.sw,v);}
#endif
mt19937_64 RG; long RUNS;
struct Eq{u64 lk; int i; u64 z; K3 y;};
struct It{int leaf,view,c,par,row; u64 key,lb,j,om,name,child;}; // par: item index, -1 cap, -2 blank cap
struct Run{W st; size_t pos=0,fpos=-1; u64 fa[2]; unordered_map<u64,pair<int,An>> lg; vector<Eq> eq; vector<View> vw; vector<int> rd; vector<K3> rk; vector<Pl> pl; vector<It> it; vector<char> nd; double nb=0,nn=0,nc=0,n4=0; u64 glb=0; int gpos=-1;
 u64 rnd(){if(pos==st.size())st.push_back(RG()%P); return st[pos++];} bool pr(double p){return rnd()%10000<p*10000;}
 An G(u64 k){auto i=lg.find(k); if(i!=lg.end())return i->second.second; int p=pos; An a; a.lk=rnd();a.aux=rnd();a.a[0]=rnd();a.a[1]=rnd(); if((size_t)p==fpos)st[p+2]=a.a[0]=fa[0],st[p+3]=a.a[1]=fa[1]; lg[k]={p,a}; return a;}
 bool esc(u64 lk,int i,u64 z,const K3&y){u64 k=mix({30,lk,(u64)i,z,y.x[0],y.x[1],y.x[2]}); if(!lg.count(k))eq.push_back({lk,i,z,y}); return G(k).aux%(1<<ZB)==0;}
 int find(u64 key){for(size_t i=0;i<it.size();i++)if(it[i].key==key)return i; return -1;}
#ifndef NODE_ABOVE
 void read(){set<u64> seen; for(size_t v=0;v<vw.size();v++){View&x=vw[v]; int ok=0; K3 ke{}; for(int i=0;i<R_&&!ok;i++)for(auto&e:eq)if(e.lk==x.elk()&&e.i==i&&e.z!=x.z[i]){u64 s=inv(sb(x.z[i],e.z)); for(int k=0;k<3;k++)ke.x[k]=sb(x.y[i].x[k],ml(x.z[i],ml(s,sb(x.y[i].x[k],e.y.x[k])))); if(tgf(ke)==x.tg){ok=1;break;}}
   Pl p; if(ok){auto f=PL.find(sb(x.E,pad(ke))); if(f!=PL.end()&&shape(f->second,x))p=f->second,ok=2;} rd.push_back(ok); rk.push_back(ke); pl.push_back(p); nd.push_back(0);
#else
 void read(){set<u64> seen; for(size_t v=0;v<vw.size();v++){View&x=vw[v]; int ok=0; K3 ke{}; for(int i=0;i<R_&&!ok;i++)for(auto&e:eq)if(e.lk==x.elk()&&e.i==i&&e.z!=x.z[i]){u64 s=inv(sb(x.z[i],e.z)); for(int k=0;k<3;k++)ke.x[k]=sb(x.y[i].x[k],ml(x.z[i],ml(s,sb(x.y[i].x[k],e.y.x[k])))); if(tgf(ke)==x.htg){ok=1;break;}}
   Pl p; if(ok){auto f=PL.find(sb(x.hE,pad(ke))); if(f!=PL.end()&&shape(f->second,x))p=f->second,ok=2;} rd.push_back(ok); rk.push_back(ke); pl.push_back(p); nd.push_back(0);
#endif
   for(size_t g=0;g<x.list.size();g++)if(seen.insert(x.list[g]).second){nd[v]=1; En e; e.k=1; e.lb=x.list[g]; It u{1,(int)v,0,-2,0,mix({40,e.lb}),e.lb,0,0,e.nm(),0}; it.push_back(u); if(ok<2)continue; int cur=it.size()-1,r=p.cp[g][0],c=p.cp[g][1];
    for(;;){const Tu&t=TU[x.tb[p.r[r].t]]; u64 key=mix({41,t.q[0],(u64)p.r[r].j,(u64)c}); int f=find(key); if(f>=0){it[cur].par=f;break;} En n; n.k=2;n.lb=t.lb;n.j=p.r[r].j;n.om=p.r[r].om; it.push_back({0,(int)v,c,-1,r,key,t.lb,n.j,n.om,n.nm(),it[cur].name}); it[cur].par=it.size()-1; cur=it.size()-1; if(!r)break; c=p.r[r].c; r=p.r[r].p;}}}}};
