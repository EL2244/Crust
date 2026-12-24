// Adversary programs and the extractor with its counts. F1-F9 count violated invariants of the extraction.
#include "extractor.h"
#ifndef NODE_ABOVE
struct Pg{const char*n; double lieom,force,eqv,cont,fcap,ceq,hdr,blank,lucky,tag,cut,reuse,dup,fat; int first; double late,latem,fake;}; Pg G_; // first: 1 the false cap comes in view 0 only; 2-5 select the moves of mostlie, junkslot, guess, hidden
#else
struct Pg{const char*n; double lieom,force,eqv,cont,fcap,ceq,hdr,blank,lucky,tag,cut,reuse,dup,fat; int first; double late,latem,fake;}; Pg G_; double LK,HP,SJ,SL_,FP,SE; // first: as above; LK..SE: rates of lies at the node above
#endif
double wt(int pi){return 1+A0*pi;} double psi(int pi){return pi==8?0:A0*So(pi);}
struct Ls{En en[2]; u64 sl[2]; int force[2],lie;}; struct Ln{u64 lb; int j; LB b,o; bool ok; En e()const{En x;x.k=2;x.lb=lb;x.j=j;x.om=b.om;x.a[0]=b.e[0];x.a[1]=b.e[1];if(OFF&oPIN)x.hh=b.hd.id();return x;}};
struct Pv{Run&R; vector<Ln> L; W ct;
 void fin(Tu t,vector<LB> b,vector<Ls>&s,int from){int n=b.size(); for(int i=from;i<3;i++){u64 x[2]={0,0}; for(int j=0;j<2;j++){if(j>=n){x[j]=R.rnd();continue;} LB&y=b[j]; y.t[i]=R.rnd(); if(i==1)y.m2=R.rnd();
     if(i==2){y.om=ev(WD[y.m1],t); if(s[j].lie&&R.pr(.5))y.om=ad(y.om,1+R.rnd()%3); for(int c=0;c<2;c++)y.e[c]=s[j].force[c]?F(s[j].en[c],t):hone(y,t,c);} x[j]=y.dig(i); if(!i)x[j]=leaf1(y.hd.eta(),x[j]);}
    for(int j=0;j<n;j++)b[j].sib[i]=x[1-j]; t.D[i]=!i||t.d?up(x[0],x[1],0,i):x[0]; t.q[i]=i?mix({51,(u64)i,t.r[i-1].lk,t.D[i]}):mix({50,(u64)t.d,(u64)t.ht,(u64)t.pi[0],(u64)t.pi[1],t.D[0]}); t.r[i]=R.G(t.q[i]);
    R.nb+=(1<<t.d)*(wt(t.pi[0])+wt(t.pi[1]))/EPS; if(i==1)R.nn+=(2<<t.d)*NU; if(!i&&!from&&R.pr(G_.cont))fin(t,b,s,1);
    if(!i&&(OFF&vANY)&&t.ht==1&&G_.late&&R.pr(.4)){cont(20,0); put(s[0],0,ct.size()-1); reopen(b[0].hd,0,s[0].en[0]);}} // header reopened between q_1 and q_2 on a label drawn in between
   t.ql=mix({52,t.r[2].lk}); t.lb=R.G(t.ql).lk; TU[t.lb]=t;
   for(int j=0;j<n;j++){LB y=b[j]; bool ok=iop(y,t); if(!ok&&R.pr(G_.eqv)){int r=R.rnd()%2; u64 d[3]={y.dig(0),y.dig(1),y.dig(2)},z=R.rnd(); for(;;z++){if(r)y.m2=z; else y.m1=mix({53,b[j].m1,z}); if(bad(y.rest(r),coin(t,r)))break;} if(!r)WD[y.m1]=WD[b[j].m1]; for(int i=r;i<3;i++)y.t[i]=sb(d[i],y.rest(i)); ok=1;}
    BD[y.id()]=y; L.push_back({t.lb,j,y,b[j],ok});}}
 int tuple(int d,int ht,int p0,int p1,vector<Ls> s){Tu t{}; t.d=d;t.ht=ht;t.pi[0]=p0;t.pi[1]=p1; vector<LB> b; for(auto&x:s){LB y{}; y.hd={R.rnd(),{x.en[0],x.en[1]}}; Wd w{{x.sl[0],x.sl[1]},{x.en[0],x.en[1]},R.rnd()}; y.m1=mix({54,w.om[0],w.om[1],w.nonce}); WD[y.m1]=w; b.push_back(y);} fin(t,b,s,0); return L.size()-s.size();}
 void put(Ls&s,int c,int g){s.en[c].k=1; s.en[c].lb=ct[g]; s.sl[c]=CT[ct[g]]?tv(ct[g]):R.rnd(); s.force[c]=!CT[ct[g]]&&G_.first!=3;}
 void sub(Ls&s,int c,int l){s.en[c]=L[l].e(); s.sl[c]=L[l].b.id(); s.force[c]=!L[l].ok&&R.pr(.7); if(G_.first==3)return; if(R.pr(G_.force*.5))s.en[c].om=ad(s.en[c].om,1),s.force[c]=1; if(R.pr(G_.force*.3))s.sl[c]=R.rnd(),s.force[c]=1;}
 void cont(int g,int tr){u64 k=mix({55,(u64)g,R.rnd()}),lb=R.G(k).lk; CT[lb]=tr; ct.push_back(lb); TU[lb^1].ql=k;}
 int lane(const En&e){for(size_t i=0;i<L.size();i++)if(L[i].lb==e.lb&&(u64)L[i].j==e.j)return i; return -1;}
 struct Tr{int l,p,c; Hd hd; u64 om,a[2]; int g[2];}; vector<Tr> T; set<u64> mined,inv_; map<u64,Hd> FH;
 bool grow(int l,int p,int c,const En&e,bool lie){u64 q=TU[L[l].lb].q[0]; for(auto&x:T)if(TU[L[x.l].lb].q[0]==q&&(L[x.l].lb!=L[l].lb||(L[x.l].j==L[l].j&&!((OFF&oORD)&&R.pr(G_.dup)))))return 0; int me=T.size(); T.push_back({l,p,c,FH.count(e.full())?FH[e.full()]:L[l].o.hd,e.om,{e.a[0],e.a[1]},{-1,-1}}); bool any=0;
  for(int s=0;s<2;s++){En x=T[me].hd.en[s]; if(!lie&&T[me].a[s]!=F(x,TU[L[l].lb]))continue; if(x.k==1){if(count(ct.begin(),ct.end(),x.lb)&&!mined.count(x.lb)&&!inv_.count(x.lb)&&!R.pr(G_.cut))inv_.insert(x.lb),T[me].g[s]=find(ct.begin(),ct.end(),x.lb)-ct.begin(),any=1;}else if(!R.pr(G_.cut*.4))any|=grow(lane(x),me,s,x,lie);}
  if(!any)T.resize(me); return any;}
 int fresh(){int g=R.rnd()%ct.size(); for(size_t i=0;i<ct.size();i++,g=(g+1)%ct.size())if(!mined.count(ct[g])&&!inv_.count(ct[g]))return g; return -1;}
 void reopen(Hd&h,int c,const En&e){u64 x=h.eta(); h.en[c]=e; if(!(OFF&oCLIMB))h.k=sb(x,mix({3,h.en[0].h(),h.en[1].h()}));}
 Pl plain(View&v,vector<int>&o){int n=T.size(); o.resize(n); iota(o.begin(),o.end(),0); auto ti=[&](int i){return int(find(v.tb.begin(),v.tb.end(),L[T[i].l].lb)-v.tb.begin());}; stable_sort(o.begin(),o.end(),[&](int a,int b){return make_pair(ti(a),L[T[a].l].j)<make_pair(ti(b),L[T[b].l].j);}); vector<int> w(n); for(int i=0;i<n;i++)w[o[i]]=i; Pl p; v.list.clear();
  for(int i:o){p.r.push_back({ti(i),L[T[i].l].j,T[i].p<0?0:w[T[i].p],T[i].c,T[i].om}); for(int c=0;c<2;c++)if(T[i].g[c]>=0)v.list.push_back(ct[T[i].g[c]]),p.cp.push_back({w[i],c});} return p;}
 void view(int top,int vi){T.clear(); inv_.clear(); bool fc=(G_.first!=1||!vi)&&R.pr(G_.fcap); if(!L[top].ok&&!fc)return; if(!grow(top,-1,0,L[top].e(),fc))return; int n=T.size();
  if(fc&&G_.first==2)for(auto&x:T)x.om=ad(x.om,1+R.rnd()%2); else if(fc)for(int k=R.rnd()%3;k>=0;k--){int i=R.rnd()%n,c=R.rnd()%2,m=R.rnd()%3; if(!m)T[i].om=ad(T[i].om,1+R.rnd()%2); else if(m==1&&(TU[L[T[i].l].lb].pi[c]==8||(OFF&vANY))){int g=fresh(); if(g>=0){if(T[i].g[c]>=0)inv_.erase(ct[T[i].g[c]]); T[i].g[c]=g; inv_.insert(ct[g]);}}
    else if(i){int l=R.rnd()%L.size(); Tu&a=TU[L[l].lb],&b=TU[L[T[i].l].lb]; bool ok=a.ht==b.ht&&a.pi[0]==b.pi[0]&&a.pi[1]==b.pi[1]; for(int x=0;x<n;x++)if(x!=i&&TU[L[T[x].l].lb].q[0]==a.q[0]&&(L[T[x].l].lb!=a.lb||L[T[x].l].j==L[l].j))ok=0; if(ok)T[i].l=l,T[i].om=L[l].b.om;}}
  else if(n>1&&R.pr(G_.hdr)){int i=1+R.rnd()%(n-1),c=R.rnd()%2,g=fresh(); Tu&t=TU[L[T[i].l].lb]; if(t.ht==1&&g>=0){for(int s=0;s<2;s++)if(T[i].g[s]>=0)inv_.erase(ct[T[i].g[s]]),T[i].g[s]=-1; En e; e.k=1; e.lb=ct[g]; if(G_.first!=3||R.pr(.3))reopen(T[i].hd,c,e); else e=T[i].hd.en[c],g=find(ct.begin(),ct.end(),e.lb)-ct.begin(); if(mined.count(e.lb))return; T[i].g[c]=g; inv_.insert(ct[g]);
     Tr&p=T[T[i].p]; Tu&u=TU[L[p.l].lb]; En x=p.hd.en[T[i].c]; x.a[c]=F(e,t); x.a[1-c]=0; x.a[1-c]=ml(sb(p.a[T[i].c],F(x,u)),inv(kap(u,1-c))); T[i].a[0]=x.a[0];T[i].a[1]=x.a[1]; reopen(p.hd,T[i].c,x);}}
  View v{}; v.tb.push_back(L[top].lb); set<u64> qs={TU[L[top].lb].q[0]}; for(auto&x:T)if(qs.insert(TU[L[x.l].lb].q[0]).second)v.tb.push_back(L[x.l].lb); for(auto&x:L)if(R.pr(.5)&&qs.insert(TU[x.lb].q[0]).second)v.tb.push_back(x.lb);
  vector<int> o; CW w; w.pl=plain(v,o); for(int i:o)w.r.push_back({T[i].hd,L[T[i].l].o.dig(0),L[T[i].l].o.sib[0],{T[i].a[0],T[i].a[1]}}); w.body=L[top].b.id(); for(auto&x:w.ke.x)x=R.rnd(); PL[w.pl.id()]=w.pl; v.tg=tgf(w.ke); v.E=R.pr(G_.blank)?R.rnd():ad(w.pl.id(),pad(w.ke));
#ifndef NODE_ABOVE
  CW a[LST]; u64 c1[LST]; v.root=0; for(int k=0;k<LST;k++){a[k]=w; for(auto&m:a[k].m)for(auto&x:m.x)x=R.rnd(); c1[k]=R.rnd(); v.root=mix({v.root,a[k].id(),c1[k]});} u64 nx=60; for(u64 x:v.list)nx=mix({nx,x}); for(u64 x:v.tb)nx=mix({nx,x}); int k=0; bool lk=R.pr(G_.lucky),tg=R.pr(G_.tag),lm=R.pr(G_.latem);
#else
  CW a[LST]; u64 c1[LST]; v.root=0; for(int k=0;k<LST;k++){a[k]=w; for(auto&m:a[k].m)for(auto&x:m.x)x=R.rnd(); c1[k]=R.rnd(); v.root=mix({v.root,a[k].id(),c1[k]});} u64 nx=60; for(u64 x:v.list)nx=mix({nx,x}); for(u64 x:v.tb)nx=mix({nx,x}); int k=0; bool lk=R.pr(G_.lucky),tg=R.pr(G_.tag),lm=R.pr(G_.latem),lo=R.pr(LK),fp=R.pr(FP);
#endif
  auto escrow=[&]()->bool{u64 e=v.elk(); if(lm){for(int i=0;i<R_;i++)do{for(auto&x:a[0].m[i].x)x=R.rnd(); v.z[i]=1; v.y[i]=line(w.ke,a[0].m[i],1);}while(!R.esc(e,i,1,v.y[i])); v.c0=a[0].id(); CWS[v.c0]=a[0]; v.t[1]=sb(v.d[1],v.rest(1)); return 1;} // masks picked after the zero bits, message 2 reopened
   if(lk){for(k=0;k<(OFF&oESC||G_.latem<0?LST:1);k++){bool ok=1; for(int i=0;i<R_&&ok;i++)v.z[i]=1,v.y[i]=line(w.ke,a[k].m[i],1),ok=R.esc(e,i,1,v.y[i]); if(ok){if(G_.latem<0)v.idx=k,v.c0=a[k].id(),v.c1=c1[k],CWS[v.c0]=a[k],v.t[1]=sb(v.d[1],v.rest(1)); return 1;}} return 0;}
   if(tg){Pl p=w.pl; int i=R.rnd()%p.r.size(); p.r[i].om=ad(p.r[i].om,1); PL[p.id()]=p; K3 f; f.x[1]=R.rnd(); f.x[2]=sb(sb(v.E,p.id()),mix({16,f.x[1]})); f.x[0]=sb(v.tg,mix({15,f.x[1],f.x[2]})); for(u64 z=1;z<9;z++){K3 y=line(w.ke,a[0].m[0],z),m; for(int j=0;j<3;j++)m.x[j]=ml(sb(y.x[j],f.x[j]),inv(z)); R.esc(e,0,999,line(f,m,999));}}
   for(int i=0;i<R_;i++)for(u64 z=1;;z++){v.z[i]=z; v.y[i]=line(w.ke,a[0].m[i],z); if(R.esc(e,i,z,v.y[i]))break;} return 1;};
#ifndef NODE_ABOVE
  for(int i=0;i<4;i++){v.t[i]=R.rnd(); v.n[i]=R.rnd(); if(i==1)v.idx=k,v.c0=a[k].id(),v.c1=c1[k],CWS[v.c0]=a[k]; v.d[i]=H(v.t[i],v.rest(i)); u64 h=i?v.r[i-1].lk:nx; if(i==2)for(int j=0;j<R_;j++)h=mix({h,v.z[j],v.y[j].x[0],v.y[j].x[1],v.y[j].x[2]}); v.q[i]=mix({61,(u64)i,h,v.d[i]}); v.r[i]=R.G(v.q[i]); if(i==(OFF&oESC?0:1)){R.nc++; if(!escrow())return;}}
  R.n4+=2; v.pos=v.r[3].aux%ELL; v.col=ad(v.c0,ml(v.c1,v.pos+1)); if(!capok(v)){if(!R.pr(G_.ceq))return; int r=R.rnd()%3; while(!bad(v.rest(r),v.r[r].aux))v.n[r]++; for(int i=r;i<4;i++)v.t[i]=sb(v.d[i],v.rest(i));}
#else
  for(int i=0;i<4;i++){v.t[i]=R.rnd(); v.n[i]=R.rnd(); if(i==1)v.idx=k,v.c0=a[k].id(),v.c1=c1[k],CWS[v.c0]=a[k]; v.d[i]=H(v.t[i],v.rest(i)); u64 h=i?v.r[i-1].lk:nx; if(i==2){v.omk=ad(ml(v.c0,v.r[1].a[0]),ml(v.c1,v.r[1].a[1])); if(lo&&R.pr(.5))v.omk=ad(v.omk,1+R.rnd()%3); h=mix({h,v.omk}); if(fp)for(int j=0;j<R_;j++){R.esc(v.elk(),j,50,line(w.ke,a[0].m[j],50)); R.esc(v.elk(),j,51,line(w.ke,a[0].m[j],51)); do{v.z[j]=7; for(auto&x:v.y[j].x)x=R.rnd();}while(!R.esc(v.elk(),j,7,v.y[j]));}} if(i==2)for(int j=0;j<R_;j++)h=mix({h,v.z[j],v.y[j].x[0],v.y[j].x[1],v.y[j].x[2]}); v.q[i]=mix({61,(u64)i,h,v.d[i]}); v.r[i]=R.G(v.q[i]); if(i==(OFF&oESC?0:1)){R.nc++; if(!escrow())return;}}
  R.n4+=2*NU; v.hE=v.E;v.htg=v.tg;v.hn=v.n[0];v.ht=v.t[0]; if(!capok(v)&&R.pr(max(G_.ceq,.5*SE))){int r=R.rnd()%4; while(!bad(v.rest(r),v.cc(r)))v.n[r]++; for(int i=r;i<4;i++)v.t[i]=sb(v.d[i],v.rest(i));} if(R.pr(HP)){Pl p=w.pl; int i=R.rnd()%p.r.size(); p.r[i].om=ad(p.r[i].om,1); PL[p.id()]=p; v.hE=R.pr(.8)?ad(p.id(),pad(w.ke)):R.rnd(); v.ht=sb(v.d[0],v.hrest());}
  CB[v.bid()]=v; u64 lab=R.G(mix({74,v.r[3].lk})).lk; v.sw[0]=R.pr(SJ)?R.rnd():v.bid(); v.sw[1]=R.rnd(); bool sl=R.pr(SL_); for(int i=0;i<3;i++){v.st[i]=R.rnd(); v.sn[i]=R.rnd(); v.sd[i]=H(v.st[i],v.srest(i)); u64 h=i?v.sr[i-1].lk:lab; if(i==2){v.som=sev(v.sw,v); if(sl&&R.pr(.5))v.som=ad(v.som,1+R.rnd()%3); h=mix({h,v.som});} v.sq[i]=mix({70,(u64)i,h,v.sd[i]}); v.sr[i]=R.G(v.sq[i]);} if(!shok(v)){if(!R.pr(SE))return; int r=R.rnd()%3; while(!bad(v.srest(r),v.sc(r)))v.sn[r]++; for(int i=r;i<3;i++)v.st[i]=sb(v.sd[i],v.srest(i));}
#endif
  for(u64 x:v.list)mined.insert(x); R.vw.push_back(v);}
 void go(){for(int g=0;g<6;g++)cont(g,g<5); Ls s0{},s1{}; put(s0,0,0);put(s0,1,1);put(s1,0,2);put(s1,1,R.pr(G_.force)?5:3); u64 gl=0; if(G_.first==4)s1.en[1].lb=gl=R.rnd(),s1.sl[1]=R.rnd(),s1.force[1]=0; s0.lie=R.pr(G_.lieom); s1.lie=R.pr(G_.lieom); int A=tuple(1,1,8,8,{s0,s1}); cont(6,1); cont(7,0);
  if(R.pr(G_.late)){Ln&l=L[A+R.rnd()%2]; LB y=l.b; Tu&t=TU[l.lb]; int c=R.rnd()%2; En e; e.k=1; e.lb=ct[4+R.rnd()%4]; u64 d[3]={0,y.dig(1),y.dig(2)},x=y.hd.eta(); y.hd.en[c]=e; y.hd.k=sb(x,mix({3,y.hd.en[0].h(),y.hd.en[1].h()})); y.e[c]=F(e,t); while(!bad(y.rest(1),coin(t,1)))y.m2++; for(int i=1;i<3;i++)y.t[i]=sb(d[i],y.rest(i)); BD[y.id()]=y; l.b=y; l.ok=1; l.o.hd=y.hd;} // a body reopened on another, perhaps later, label
  if(gl){Tu&t=TU[L[A].lb]; u64 u=mix({10,1,gl,t.r[1].aux}),x=sb(L[A+1].b.e[1],u); int p=R.pos+1; if(R.G(mix({56,x,R.rnd()})).lk%3==0)XD[u]=x,CT[gl]=0,ct.push_back(gl),R.glb=gl,R.gpos=p;} // a label guessed (chance 1/3) before it is drawn
  Ls u{}; put(u,0,4); put(u,1,6); int U=tuple(0,1,8,8,{u}),U2=U; if(G_.fake){cont(8,1);cont(9,1); Ls y{}; put(y,0,ct.size()-2);put(y,1,ct.size()-1); U2=tuple(0,1,8,8,{y});} auto low=[&](int j){return A>=2&&R.pr(.5)?j:A+j;}; Ls b0{},b1{}; sub(b0,0,A);sub(b0,1,A+1); sub(b1,0,low(0)); sub(b1,1,R.pr(.5)?U:(OFF&oORD)&&R.pr(G_.dup)?low(0):low(1)); if(G_.first==5&&R.pr(.6))for(Ls*z:{&b0,&b1})for(int c=0;c<2;c++)z->en[c].om=ad(z->en[c].om,1),z->force[c]=1; b0.lie=R.pr(G_.lieom); b1.lie=R.pr(G_.lieom); int B=tuple(1,2,32,32,{b0,b1}),top=-1;
  for(int v=0;v<3;v++){if(top<0||!R.pr(G_.reuse)){Ls t{}; int m=R.rnd()%4; sub(t,0,B+(m&1)); if(G_.fake&&R.pr(v?G_.fake*.2:G_.fake)){int l=B+(m&1); Hd h=L[l].o.hd; En&x=t.en[0]; if(R.pr(.5))t.sl[0]=R.rnd(); for(int c=0;c<2;c++){En y=L[c?U:U2].e(); if((OFF&vANY)&&R.pr(.3))y=En(),y.k=1,y.lb=ct[4+c]; else if(G_.first==5)y.om=ad(y.om,1); reopen(h,c,y); x.a[c]=F(h.en[c],TU[x.lb]);} if(OFF&oPIN)x.hh=h.id(); FH[x.full()]=h; t.force[0]=1;} // a lane named under another header by a lying parent
   bool f=(OFF&oSZ)&&R.pr(G_.fat); if(m<2)sub(t,1,R.pr(.5)?B+1-m:R.pr(.5)?U:A+m); else put(t,1,G_.first==5?5:R.pr(G_.force)?7:6),t.force[1]&=G_.first!=5; t.lie=R.pr(G_.lieom); top=tuple(0,3,f?16:128,m<2||(m==3&&(OFF&vANY))?128:8,{t});} view(top,v);} R.read();}};
void draw(Run&o,const Run&b,size_t pos,const u64*fa=0){o.st.assign(b.st.begin(),b.st.begin()+pos); if(fa)o.fpos=pos,o.fa[0]=fa[0],o.fa[1]=fa[1]; RUNS++; Pv p{o}; p.go();}
int CUT; long RD; const int LIM=20000;
int occ(Run&r,const It&u,const Tu&t,int i){int f=r.find(u.key); return f>=0&&TU[r.it[f].lb].q[i]==t.q[i]?f:-1;}
int occv(Run&r,const View&v,int i){for(size_t k=0;k<r.vw.size();k++)if(r.vw[k].q[0]==v.q[0])return r.nd[k]&&r.vw[k].q[i]==v.q[i]?k:-1; return -1;}
#ifndef NODE_ABOVE
struct Ext{Run R; map<int,u64> rd; struct Fl{u64 c0; int val,bad; View l;}; map<int,Fl> fl; long n=0,nf=0;
#else
int occs(Run&r,const View&v,int i){for(size_t k=0;k<r.vw.size();k++)if(r.vw[k].sq[0]==v.sq[0])return r.nd[k]&&r.vw[k].sq[i]==v.sq[i]?k:-1; return -1;}
struct Ext{Run R; map<int,u64> rs; u64 Rv(int v,int K){auto m=rs.find(2*v+K); if(m!=rs.end())return m->second; View x=R.vw[v]; An p=K?x.r[1]:x.sr[1]; map<u64,int> vt; for(int h=0,k=0;h<NU;k++){if(k>LIM){CUT=1;break;} u64 e=1+RG()%(P-1),a[2]={ad(p.a[0],e),p.a[1]}; Run d; draw(d,R,R.lg[K?x.q[1]:x.sq[1]].first,a); nf++; int f=K?occv(d,x,1):occs(d,x,1); if(f>=0)h++,vt[ml(K?sb(d.vw[f].omk,x.omk):sb(d.vw[f].som,x.som),inv(e))]++;} u64 r=0; int c=0; for(auto&y:vt)if(y.second>1)r=y.first,c++; return rs[2*v+K]=c==1?r:0;} u64 ReadS(int v){return Rv(v,0);} u64 ReadK(int v){return Rv(v,1);} map<int,u64> rd; struct Fl{u64 c0; int val,bad; View l;}; map<int,Fl> fl; long n=0,nf=0;
#endif
 u64 Read(int y){auto m=rd.find(y); if(m!=rd.end())return m->second; It u=R.it[y]; Tu t=TU[u.lb]; map<u64,int> vt; for(int h=0,k=0;h<NU;k++){if(k>LIM){CUT=1;break;} u64 e=1+RG()%(P-1),a[2]={t.r[1].a[0],t.r[1].a[1]}; a[u.c]=ad(a[u.c],e); Run d; draw(d,R,R.lg[t.q[1]].first,a); n++; int f=occ(d,u,t,1); if(f>=0)h++,vt[ml(sb(d.it[f].om,u.om),inv(e))]++;}
  u64 r=0; int c=0; for(auto&x:vt)if(x.second>1)r=x.first,c++; return rd[y]=c==1?r:0;}
 Fl&Fill(int v){auto m=fl.find(v); if(m!=fl.end())return m->second; View&x=R.vw[v]; Fl f{0,0,0,x}; int na=0,p0=0; u64 c0=0; for(int k=0;;k++){if(k>LIM){CUT=1;break;} Run d; draw(d,R,R.lg[x.q[3]].first); nf++; int i=occv(d,x,3); if(i<0)continue; View&y=d.vw[i];
   if(!na){f.l=y; if(y.val(3)!=x.val(3)){f.val=1;break;} if(y.pos==x.pos){f.bad=1;break;} na=1;p0=y.pos;c0=y.col;}else if(y.val(3)==x.val(3)&&y.pos!=p0){u64 s=ml(sb(y.col,c0),inv(sb(y.pos+1,p0+1))); f.c0=sb(c0,ml(s,p0+1)); break;}} return fl[v]=f;}
#ifndef NODE_ABOVE
 u64 slice(int i){It u=R.it[i]; if(u.par==-2)return 0; if(u.par==-1){auto w=CWS.find(Fill(u.view).c0); return w==CWS.end()?0:w->second.body;} if(!(OFF&oNAME)&&u.name!=R.it[u.par].child)return 0; return Read(u.par);}
#else
 u64 slice(int i){It u=R.it[i]; if(u.par==-2)return 0; if(u.par==-1){auto w=CWS.find(ReadK(u.view)); return w==CWS.end()?0:w->second.body;} if(!(OFF&oNAME)&&u.name!=R.it[u.par].child)return 0; return Read(u.par);}
#endif
 u64 Open(int i){It u=R.it[i]; u64 s=slice(i); if(!s)return 0; if(u.leaf){En e;e.k=1;e.lb=u.lb; return valid(s,e)?s:0;} const Tu&t=TU[u.lb]; if(!check0(t,u.j,u.om,s))return 0; LB&b=BD[s]; return b.hd.en[u.c].nm()==u.child&&b.e[u.c]==F(b.hd.en[u.c],t)?s:0;}};
map<string,double> S;
#ifndef NODE_ABOVE
void trial(){TU.clear();WD.clear();BD.clear();CT.clear();MEMO.clear();XD.clear();PL.clear();CWS.clear(); CUT=0; Ext X; Run e0; draw(X.R,e0,0); Run&R=X.R; int n=R.it.size(),nv=R.vw.size(); map<string,double> s; vector<int> firm(nv,0); int ev_=0;
 for(int v=0;v<nv;v++)if(R.nd[v]){View&x=R.vw[v]; int val=0,bd=0,es=0,tg=0; auto pc=[&](View&y,int i){CL a,b; H(x.t[i],x.rest(i),&a);H(y.t[i],y.rest(i),&b); s[pairin(a,b)?"pair":"F4"]++;};
   for(int i=0;i<3;i++){View l; for(int k=0;;k++){if(k>LIM){CUT=1;return;} Run d; draw(d,R,R.lg[x.q[i]].first); int f=occv(d,x,i); if(f>=0){l=d.vw[f];break;}} if(l.val(i)!=x.val(i))val=1,pc(l,i); bd|=bad(l.rest(i),x.r[i].aux);
    if(i==1){CW&w=CWS[l.c0]; es=1; for(int j=0;j<R_;j++){es&=line(w.ke,w.m[j],x.z[j])==x.y[j]; for(auto&q:R.eq)if(q.lk==x.elk()&&q.i==j&&q.z!=x.z[j]&&q.y==line(w.ke,w.m[j],q.z))es=0;}}}
   auto&f=X.Fill(v); if(f.val)val=1,pc(f.l,3); bd|=f.bad; s["esc"]+=es; if(OFF&oESCE)es=0; if(f.c0&&R.rd[v]&&!(CWS[f.c0].ke==R.rk[v])){CL a,b; tgf(CWS[f.c0].ke,&a);tgf(R.rk[v],&b); if(pairin(a,b))tg=!(OFF&oTAG),s["tag"]++;} int sp=!val&&!bd&&f.c0!=x.c0;
   firm[v]=!val&&!bd&&!es&&!tg&&!sp; s["caps"]++; s["firm"]+=firm[v]; s["blank"]+=R.rd[v]<2; s["falsecap_read"]+=R.rd[v]==2&&!rel(CWS[x.c0],x); if(firm[v]&&(!rel(CWS[f.c0],x)||R.rd[v]<2||R.pl[v].id()!=CWS[f.c0].pl.id()))s["F6"]++,firm[v]=0; else ev_|=!firm[v];}
#else
void trial(){TU.clear();WD.clear();BD.clear();CT.clear();MEMO.clear();XD.clear();PL.clear();CWS.clear();CB.clear(); CUT=0; Ext X; Run e0; draw(X.R,e0,0); Run&R=X.R; int n=R.it.size(),nv=R.vw.size(); map<string,double> s; vector<int> firm(nv,0); int ev_=0;
 vector<u64> fc(nv,0); double l2=0,r2=0; const double PK=2*DEP*A0*CAPS,WK=1.3*(1+PK),WS=1.3*WK;
 for(int v=0;v<nv;v++)if(R.nd[v]){View&x=R.vw[v]; int cs=0; View l1; for(int i=0;i<3;i++){View l; for(int k=0;;k++){if(k>LIM){CUT=1;return;} Run d; draw(d,R,R.lg[x.sq[i]].first); int f=occs(d,x,i); if(f>=0){l=d.vw[f];break;}} if(l.sval(i)!=x.sval(i)){cs=1; CL a,b; H(x.st[i],x.srest(i),&a);H(l.st[i],l.srest(i),&b); s[pairin(a,b)?"pair":"F4"]++;} if(bad(l.srest(i),x.sc(i)))cs=1,s["sbad"]++; if(i==1)l1=l;}
   int ts=bok(l1.sw[0],x)&&x.som==sev(l1.sw,x); u64 b=X.ReadS(v); int ms_=ts&&b!=l1.sw[0],o=bok(b,x); if(!cs&&!ts)s["F1"]++; if(ts&&!ms_&&!o)s["F2"]++; View y; if(o)y=on(CB[b],x); int ck=0,es=0,two=0,have=0; View c1;
   for(int i=o?0:1;i<(o?4:2);i++){u64 lb=0; for(int k=0;k<(o?3000:40)&&!lb;k++){Ext Y; draw(Y.R,R,R.lg[x.q[i]].first); int f=occv(Y.R,x,i); if(f>=0){lb=Y.ReadS(f); if(!bok(lb,Y.R.vw[f]))lb=0;}} if(!lb){if(o){CUT=1;return;} continue;} View l=on(CB[lb],x); if(i==1)c1=l,have=1;
    if(o){if(l.val(i)!=y.val(i)){ck=1; CL p,q; H(y.t[i],y.rest(i),&p);H(l.t[i],l.rest(i),&q); s[pairin(p,q)?"pair":"F4"]++;} if(bad(l.rest(i),x.cc(i)))ck=1,s["kbad"]++;}}
   int tk=0,mk=0,tg=0,po=0; if(have){CW&w=CWS[c1.c0]; es=1; for(int j=0;j<R_;j++){int p=line(w.ke,w.m[j],x.z[j])==x.y[j],c=0; for(auto&q:R.eq)c+=q.lk==x.elk()&&q.i==j&&q.y==line(w.ke,w.m[j],q.z); es&=p&&c<2; two|=c>1&&(p||(OFF&oTWO));} s["esc"]+=es; if(o&&es&&!(OFF&oESCE))ck=1;
    tk=rel(w,c1,0)&&x.omk==ad(ml(c1.c0,x.r[1].a[0]),ml(c1.c1,x.r[1].a[1]))&&((OFF&oHP)||x.hE==c1.E&&x.htg==c1.tg)&&two; mk=tk&&X.ReadK(v)!=c1.c0; if(tk&&!mk&&R.rd[v]&&!(w.ke==R.rk[v])){CL p,q; tgf(w.ke,&p);tgf(R.rk[v],&q); if(pairin(p,q))tg=!(OFF&oTAG),s["tag"]++;}}
   if(o&&(y.E!=x.hE||y.tg!=x.htg)){CL p,q; H(y.t[0],y.rest(0),&p);H(x.ht,x.hrest(),&q); if(pairin(p,q))s["Port"]++,po=!(OFF&oPORT); else s["F4"]++;} if(o&&!ck&&!po&&!tk)s["F1"]++;
   firm[v]=tk&&!mk&&!tg; fc[v]=c1.c0; l2+=!tk*(WK-1)+!ts*(WS-1); r2+=(ck+po)*(WK-1)+(!ts+ms_)*(WK-1)+cs*(WS-1); ev_|=cs|ms_|ck|po|mk|tg;
   s["caps"]++; s["firm"]+=firm[v]; s["firm_unopened"]+=firm[v]&&!o; s["firm_caught"]+=firm[v]&&ck; s["blank"]+=R.rd[v]<2; s["kfalse"]+=!tk; s["kmiss"]+=mk; s["sfalse"]+=!ts; s["smiss"]+=ms_; s["kopen"]+=o; if(firm[v]&&(R.rd[v]<2||R.pl[v].id()!=CWS[fc[v]].pl.id()))s["F6"]++,firm[v]=0;}
#endif
 vector<u64> op(n); vector<int> ct(n),pr(n),tr(n),ms(n); vector<double> w(n,1),ps(n,0); long n0=X.n; for(int i=0;i<n;i++)if(!R.it[i].leaf)X.Read(i); s["rd"]+=X.n-n0;
 for(int i=0;i<n;i++){It u=R.it[i]; op[i]=X.Open(i); if(u.leaf)continue; Tu t=TU[u.lb]; w[i]=wt(t.pi[u.c]); ps[i]=psi(t.pi[u.c]); u64 l[3]={0,0,0}; int bd=0;
  for(int r=0;r<(op[i]?3:2);r++){for(int k=0;k<(op[i]?3000:60)&&!l[r];k++){Ext Y; draw(Y.R,R,R.lg[t.q[r]].first); int f=occ(Y.R,u,t,r); if(f>=0)l[r]=Y.Open(f);} if(op[i]){if(!l[r]){CUT=1;return;} LB&a=BD[op[i]],&b=BD[l[r]]; if(a.val(r)!=b.val(r)){ct[i]=1; CL x,y; lcalls(a,t,u.j,r,x);lcalls(b,t,u.j,r,y); if(OFF&vANY)lcalls(a,t,u.j,0,x),lcalls(b,t,u.j,0,y); s[pairin(x,y)?"pair":"F4"]++;} bd|=bad(b.rest(r),coin(t,r));}}
  En rc; int have=0; for(int z=0;z<(OFF&vANY?2:1);z++)if(have=0,l[z]){rc=BD[l[z]].hd.en[u.c]; u64 ql=rc.k==2?TU[rc.lb].ql:TU[rc.lb^1].ql; auto q=R.lg.find(ql); have=rc.k&&q!=R.lg.end()&&q->second.second.lk==rc.lb; int lp=have?q->second.first:-1; if(rc.k==1&&rc.lb==R.glb)have=1,lp=R.gpos; if(have&&lp>R.lg[t.q[0]].first)have=0,s[z?"late_s2":"late"]++,ct[i]|=op[i]&&!z&&!(OFF&oLATE);}
#ifndef NODE_ABOVE
  s["badw"]+=bd*w[i]; ct[i]|=bd; if(firm[u.view]){Row&r=CWS[R.vw[u.view].c0].r[u.row]; u64 sl=X.slice(i); if(sl&&check0(t,u.j,u.om,sl)&&(BD[sl].hd.id()!=r.hd.id()||BD[sl].dig(0)!=r.dig)){CL x,y; lcalls(BD[sl],t,u.j,0,x); rcalls(r,u.j,y); if(pairin(x,y))s["Pair"]++,pr[i]=!(OFF&oPAIR); else s["F4"]++;}
#else
  s["badw"]+=bd*w[i]; ct[i]|=bd; if(firm[u.view]){Row&r=CWS[fc[u.view]].r[u.row]; u64 sl=X.slice(i); if(sl&&check0(t,u.j,u.om,sl)&&(BD[sl].hd.id()!=r.hd.id()||BD[sl].dig(0)!=r.dig)){CL x,y; lcalls(BD[sl],t,u.j,0,x); rcalls(r,u.j,y); if(pairin(x,y))s["Pair"]++,pr[i]=!(OFF&oPAIR); else s["F4"]++;}
#endif
   if(have&&l[1]){Wd&o=WD[BD[l[1]].m1]; tr[i]=valid(o.om[u.c],rc)&&u.om==ev(o,t)&&rc.h()==r.hd.en[u.c].h(); ms[i]=tr[i]&&X.Read(i)!=o.om[u.c];} if(op[i]&&!ct[i]&&!pr[i]&&!tr[i])s["F1"]++;}
  s["slots"]++; s["true"]+=tr[i]; s["miss"]+=ms[i]; s["missw"]+=ms[i]*(1+ps[i]); s["liew"]+=!tr[i]*(w[i]-1-ps[i]); s["false"]+=!tr[i]; s["caught"]+=ct[i]; ev_|=ct[i]|pr[i]|ms[i];}
 if(CUT)return; double lhs=0,rhs=0; vector<double> un(nv,0); vector<int> run(n,0);
#ifndef NODE_ABOVE
 for(int x=0;x<n;x++)if(!R.it[x].leaf){It u=R.it[x]; lhs+=!tr[x]*(w[x]-1); rhs+=(ct[x]+pr[x])*(w[x]-1)+(!tr[x]+ms[x])*ps[x]; if(!firm[u.view])un[u.view]+=w[x]-1; int pv=-1,rn=0; double sum=0,pay=0; for(int i=0;i<n;i++)if(R.it[i].par==x&&((OFF&oNAME)||R.it[i].name==u.child))pay+=w[i]; if(pay>(ps[x]?2+ps[x]:1)+1e-9)s["F9"]++; auto row=[&](int v)->Row&{for(int i=0;i<n;i++)if(R.it[i].par==x&&R.it[i].view==v){CW&c=CWS[R.vw[v].c0]; if(!R.it[i].leaf)return c.r[c.pl.r[R.it[i].row].p]; for(size_t g=0;;g++)if(R.vw[v].list[g]==R.it[i].lb)return c.r[c.pl.cp[g][0]];} abort();};
#else
 for(int x=0;x<n;x++)if(!R.it[x].leaf){It u=R.it[x]; lhs+=!tr[x]*(w[x]-1); rhs+=(ct[x]+pr[x])*(w[x]-1)+(!tr[x]+ms[x])*ps[x]; if(!firm[u.view])un[u.view]+=w[x]-1; int pv=-1,rn=0; double sum=0,pay=0; for(int i=0;i<n;i++)if(R.it[i].par==x&&((OFF&oNAME)||R.it[i].name==u.child))pay+=w[i]; if(pay>(ps[x]?2+ps[x]:1)+1e-9)s["F9"]++; auto row=[&](int v)->Row&{for(int i=0;i<n;i++)if(R.it[i].par==x&&R.it[i].view==v){CW&c=CWS[fc[v]]; if(!R.it[i].leaf)return c.r[c.pl.r[R.it[i].row].p]; for(size_t g=0;;g++)if(R.vw[v].list[g]==R.it[i].lb)return c.r[c.pl.cp[g][0]];} abort();};
#endif
  for(int i=0;i<n;i++)if(R.it[i].par==x){int v=R.it[i].view; if(pv>=0&&v!=pv){s["regain"]++; if(!firm[pv])rn++,sum=0,un[pv]+=ps[x],s["after_unfirm"]++; else if(firm[v]&&row(pv).hd.en[u.c].h()!=row(v).hd.en[u.c].h()){CL a,b; rcalls(row(pv),u.j,a);rcalls(row(v),u.j,b); rn++,sum=0; if(!pairin(a,b))s["F4"]++; else{s["Change"]++; if(!(OFF&oCHG))rhs+=ps[x],ev_=1;}}} pv=v; run[i]=rn; if(firm[v]&&(sum+=w[i]-1)>ps[x]+1e-9)s["F5"]++;}}
 int un_=0; for(int i=0;i<n;i++){It&u=R.it[i]; if(firm[u.view]&&!pr[i]&&(u.par==-1||u.par>=0&&tr[u.par]&&!ms[u.par]&&!run[i])&&!op[i])s["F2"]++; if(u.leaf){s["sel"]++; s["opened"]+=!!op[i]; un_|=!op[i]; s["falsemined"]+=!CT[u.lb];}}
#ifndef NODE_ABOVE
 for(int v=0;v<nv;v++){if(!(OFF&oUNF))rhs+=un[v]; if(un[v]>2*DEP*A0*CAPS)s["F8"]++;} if(lhs>rhs+1e-9)s["F7"]++; if(un_&&!ev_)s["F3"]++; s["unexpl"]+=un_; s["event"]+=ev_; s["nb"]+=R.nb; s["fill"]+=X.nf; s["n4"]+=R.n4; s["nn"]+=R.nn; s["nc"]+=R.nc/(1<<ZB*R_); s["lhs"]+=lhs; s["rhs"]+=rhs; s["trials"]++; for(auto&x:s)S[x.first]+=x.second;}
#else
 for(int v=0;v<nv;v++){if(!(OFF&oUNF))rhs+=un[v]; if(un[v]>2*DEP*A0*CAPS)s["F8"]++;} s["l2"]+=l2; s["r2"]+=r2; if(lhs>rhs+1e-9||l2>r2+1e-9)s["F7"]++; if(un_&&!ev_)s["F3"]++; s["unexpl"]+=un_; s["event"]+=ev_; s["nb"]+=R.nb; s["fill"]+=X.nf; s["n4"]+=R.n4; s["nn"]+=R.nn; s["nc"]+=R.nc/(1<<ZB*R_); s["lhs"]+=lhs; s["rhs"]+=rhs; s["trials"]++; for(auto&x:s)S[x.first]+=x.second;}
#endif
int main(int c,char**v){Pg p[]={ // lieom force eqv cont fcap ceq hdr blank lucky tag cut reuse dup fat first late latem fake
 {"honest",0,0,0,.3,0,0,0,0,0,0,.5,.4,.7,.6,0},{"omega",.6,0,.8,.3,0,0,0,0,0,0,.4,.4,.7,.6,0},{"forced",0,.6,.8,.3,0,0,0,0,0,0,.4,.4,.7,.6,0},{"gamble",.5,.5,0,.2,.4,0,0,0,0,0,.3,.3,.7,.6,0},
 {"headers",0,0,0,.2,0,0,.6,0,0,0,.5,.5,.7,.6,0},{"falsecap",0,0,0,.3,.5,.9,0,0,0,0,.5,.4,.7,.6,0},{"falsefirst",0,.2,.5,.2,.7,1,0,0,0,0,.6,.5,.7,.6,1},{"blank",0,0,0,.2,0,.8,0,.4,.3,0,.4,.4,.7,.6,0},
 {"lucky",0,0,0,0,0,0,0,0,.9,0,.2,.3,.7,.6,0},{"tag",0,0,0,.2,0,0,0,0,0,.6,.5,.4,.7,.6,0},{"mixed",.3,.3,.6,.3,.3,.7,.3,.1,.1,.2,.5,.4,.7,.6,0},{"rarelie",.1,.05,1,.2,.08,1,.08,0,0,.05,.5,.5,.7,.6,0},
 {"mostlie",0,0,0,.2,.7,1,0,0,0,0,.4,.4,.7,.6,2},{"latelabel",0,0,0,.2,0,0,.2,0,0,0,.4,.4,.7,.6,0,.6,0},{"latemask",0,0,0,.2,0,0,0,0,0,0,.4,.4,.7,.6,0,0,.5},{"all",.2,.2,.7,.3,.25,.8,.3,.05,.05,.15,.5,.5,.7,.6,0,.2,.1},{"luckylist",0,0,0,0,0,0,0,0,.9,0,.2,.3,.7,.6,0,0,-1},{"junkslot",0,.7,0,.2,0,0,.7,0,0,0,.4,.4,.7,.6,3},{"regain",.1,.1,.8,.4,.4,1,.4,0,0,0,.7,.8,.7,.6,0,.1,0},{"guess",0,0,0,.2,0,0,0,0,0,0,.4,.4,.7,.6,4},{"guessmix",.15,.15,.7,.3,.2,.8,.2,.05,0,.1,.4,.5,.7,.6,4,0,.05},{"twoheaders",0,0,1,.1,0,0,0,0,0,0,.15,.1,.7,.6,0,0,0,.7},{"twomix",.1,.1,.9,.3,.2,.9,.2,0,0,.1,.3,.3,.7,.6,0,.1,0,.5},{"hidden",0,0,1,0,0,0,0,0,0,0,.05,0,.7,.6,5,0,0,.7}};
#ifndef NODE_ABOVE
 int a=atoi(v[1]),N=atoi(v[2]); OFF=atoi(v[3]); RG.seed(atoi(v[4])); if(c>5)EPS=atoi(v[5]),ELL=atoi(v[6]),ZB=atoi(v[7]); G_=p[a]; int cut=0; for(int i=0;i<N;i++){trial(); cut+=CUT;}
#else
 int a=atoi(v[1]),N=atoi(v[2]); OFF=atoi(v[3]); RG.seed(atoi(v[4])); if(c>5)EPS=atoi(v[5]),ELL=atoi(v[6]),ZB=atoi(v[7]); G_=p[a]; if(c>13)LK=atof(v[8]),HP=atof(v[9]),SJ=atof(v[10]),SL_=atof(v[11]),FP=atof(v[12]),SE=atof(v[13]); printf("lk %.2f hp %.2f sj %.2f sl %.2f fp %.2f se %.2f ",LK,HP,SJ,SL_,FP,SE); int cut=0; for(int i=0;i<N;i++){trial(); cut+=CUT;}
#endif
 printf("%s off %d eps %d: cut %d runs %ld | FAULTS",G_.n,OFF,EPS,cut,RUNS); for(auto k:{"F1","F2","F3","F4","F5","F6","F7","F8","F9"})printf(" %s %.0f",k,S[k]); printf(" |"); for(auto&x:S)if(x.first[0]!='F')printf(" %s %.0f",x.first.c_str(),x.second);
 printf(" | miss/lie %.2f miss/.28false %.2f bad %.2f esc %.2f reads %.2f fills %.2f\n",S["missw"]/max(1.,S["liew"]),S["miss"]/max(1.,.28*S["false"]),S["badw"]/S["nb"],S["esc"]/S["nc"],S["rd"]/S["nn"],S["fill"]/S["n4"]);}
