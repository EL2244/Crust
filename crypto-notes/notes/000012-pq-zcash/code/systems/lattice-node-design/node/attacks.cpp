// attacks on the steps and the ledger; each is rerun with the checks that stopped it deleted.
// usage: attacks [attack [id n]...]
#include "driver.h"
#include <functional>
#include <unistd.h>
static Led *B0, *LP;
#define L (*LP)
static Acct A, E, C3;
static std::vector<Held> a, e, c;
static u64 xi;
static std::function<void(Sw&)> TF;
static void tw(std::function<void(Sw&)> f) {
  TF = f;
  twk = [](Sw& p) { TF(p); };
}
static void un() { twk = 0; }
static u64 X() { return L.h + GAP - 1; }
static void put(Led& l, Plan& P, u64 x) {
  P.fill(x, 10);
  Bu u = P.u;
  u.state = 1;
  u.anc = l.anc;
  u.proof = {0, 0};
  u64 s = LDEL;
  LDEL |= 1 << L_PROOF;
  auto w = blk(l, {u});
  LDEL = s;
  if (w) throw Err{w};
}  // history, mined without proofs
static void fund(Led& l, Acct& to, std::vector<Held>& v, u64 x = 1) {
  Plan P = plan(l, {}, {{&to, 700 * x, 0}, {&to, 500 * x, 0}, {&to, 300 * x, 0}}, {&E}, 20, 20, -1500 * x - 20, ++xi);
  l.filler(40, xi);
  put(l, P, l.h + GAP - 1);
  v.insert(v.end(), P.got.begin(), P.got.end() - 1);
}
static const char* sub(Plan& P, O* s) {
  un();
  return blk(L, {stamped(P.u, s, {}, 1)}, 0);
}
static void redo(Plan& P, u64 fee = 10, u64 x = 0) {
  for (size_t i = 0; i < P.q.size(); i++) {
    int s = P.src[i];
    P.q[i] = s < 0 ? opF(P.fe) : s > 99 ? opO(P.ou[s - 100]) : opS(P.sp[s], P.e0[s]);
    P.u.a[i] = aof(P.q[i]);
  }
  P.fill(x ? x : X(), fee);
}
static O* nt(const Led& l, Plan& P, int i, u64 t, F mk = F0) {
  auto& s = P.sp[i];
  return synced(0, l, cmof({s.rcm, pkof_(s.ak, s.nk, s.bl), s.v, s.psi}), mk == F0 ? mkof(s, P.e0[i]) : mk, P.e0[i], t);
}
static Plan pay(Held x, Held y, Acct& by, i64 out = 0, const Led* l = 0, u64 life = EL) {
  Plan P = plan(l ? *l : L, {{x, 0}, {y, 0}}, {{&E, x.v + y.v - 100 - out, 0}}, {&by}, 100, 50, out, 0, life);
  P.fill(X(), 10);
  return P;
}
static Plan pay1(Held x, Acct& by, const Led* l = 0) {
  Plan P = plan(l ? *l : L, {{x, 0}}, {{&E, x.v - 100, 0}, {&E, 0, 0}}, {&by}, 100, 50, 0);
  P.fill(X(), 10);
  return P;
}
static Held bogus() { return {&E, rnd(), rnd(), rnd(), 2000}; }
static Plan mintp() {
  Plan P = plan(L, {}, {{&E, 0, 0}, {&E, 0, 0}, {&E, 0, 0}}, {&E}, 20, 20, 1000);
  P.fill(X(), 10);
  return P;
}  // takes 1,000 out of the pool with no input
static F SB_[3][8192];
static F* setof(int k, std::vector<F> r) {
  expect(r, SB_[k]);
  return SB_[k];
}
static std::vector<F> rts(Plan& P) {
  std::vector<F> r;
  P.u.roots(r);
  return r;
}
static O* empty(F anc) { return flush(0, 0, 0, 0, anc); }
static O* junk(Plan& P) {
#ifdef GAPS
  throw Err{"n/a (no Ingest step)"};
#endif
  Sw& p = S_(S_INGEST);
  auto& w = wv<WIngest>(p);
  w.g0 = w.g1 = F1;
  p.s3 = setof(0, rts(P));
  return go(0, p, 0, 0);
}  // a parcel of index 0 whose set is the wanted roots
static Led* fork_(std::vector<Held>& v) {
  Led* f = new Led(*B0);
  fund(*f, E, v, 2);
  f->to(L.h);
  return f;
}
static void spend(int i, int j, u64 x = 0) {
  Plan P = pay(e[i], e[j], E);
  put(L, P, x ? x : X());
}
static int pos(Plan& P, int s) { return std::find(P.src.begin(), P.src.end(), s) - P.src.begin(); }
static O* pc_(Plan& P, O* x, O* y) {
  un();
  return pclose(0, P, x, y);
}
static O* pm(O* x, O* y) {
  un();
  return pmerge(0, x, y);
}
#define pc(...) pc_(P, __VA_ARGS__)
static Plan steal() {
  Plan P = plan(L, {{a[0], 1}, {e[0], 0}}, {{&E, 1300, 0}}, {&E}, 100, 50, 0);
  P.fill(X(), 10);
  return P;
}  // victim's note at a position of party 1
struct At {
  const char* n;
  std::function<const char*()> f;
};
static std::vector<At> T_={
{"honest payment (must pass)",[]{Plan P=pay(e[0],e[3],E);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"negative output",[]{Plan P=pay(e[0],e[3],E);P.ou[0].v=-fu(1000);P.u.vbal=2300;redo(P);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"output above MAX (balanced by vbal)",[]{L.subsidy=MAXM;coins(L,1,MAXM);Plan P=plan(L,{{e[0],0}},{{&E,MAXM+600,0},{&E,0,0}},{&E},100,50,-MAXM,17);P.fill(X(),10);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"invented note, low column",[]{Plan P=pay(e[3],bogus(),E);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"invented note, high column",[]{Plan P=pay(bogus(),e[3],E);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"invented note, 'same chunk'",[]{Plan P=pay(bogus(),a[0],A);P.sp[0].ak=A.ak;redo(P);return sub(P,close(0,P,acts(0,L,P,0),A));}},
{"invented note, Act1",[]{Plan P=pay1(bogus(),E);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"invented chunk",[]{Held b=bogus();Plan P=pay1(b,E);tw([=](Sw&p){if(p.id==S_ACT1){p.s3=setof(0,{b.cm()});ctree({nameof(p.s3,0)},0,&wv<WAct>(p).n[0].p);}});return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"invented chunk, root weights not bits",[]{Held b=bogus();L.to(EL+2);Plan P=pay1(b,E);tw([=](Sw&p){if(p.id==S_ACT1){p.s3=setof(0,{b.cm()});auto&w=wv<WAct>(p);F r=ctree({nameof(p.s3,0)},0,&w.n[0].p),t=(r-w.bk[5])*inv(w.bk[4]+w.bk[6]-w.bk[5]-w.bk[5]);w.n[0].r[0]=w.n[0].r[2]=t;w.n[0].r[1]=F1-t-t;}});return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"'same chunk' beside an old note",[]{Held b=bogus();L.to(EL+2);Plan P=pay(b,e[0],E);P.e0[0]=0;redo(P);O*n[2]={0,nt(L,P,1,1)};tw([=](Sw&p){if(p.id==S_ACT2){auto&w=wv<WAct>(p);p.s3=setof(0,{b.cm()});w.pl[0][0]=F1;memset(w.n[1].r,0,96);w.n[1].p=w.n[0].p;}});return sub(P,close(0,P,acts(0,L,P,n),E));}},
{"spent note as new at an old anchor, lifted",[]{spend(0,3);Led o=L;L.to(3*EL+2);Plan P=pay(e[0],e[3],E);return sub(P,one1(0,S_LIFT,close(0,P,acts(0,o,P,0),E),stretch(0,L,L.h-o.h,4)));}},
{"stale NOTE at an old anchor, lifted",[]{L.to(EL+2);spend(0,3);L.to(2*EL+2);Led o=L;L.to(3*EL+2);Plan P=pay(e[0],e[3],E);O*n[2]={nt(o,P,0,1),nt(o,P,1,1)};return sub(P,one1(0,S_LIFT,close(0,P,acts(0,o,P,n),E),stretch(0,L,L.h-o.h,4)));}},
{"stale NOTE at the tip",[]{L.to(EL+2);spend(0,3);L.to(3*EL+2);Plan P=pay1(e[0],E);O*n[1]={nt(L,P,0,1)};return sub(P,close(0,P,acts(0,L,P,n),E));}},
{"NOTE of a real note, invented note spent",[]{L.to(2*EL+2);Plan P=pay1(bogus(),E),Q=pay1(e[2],E);P.e0[0]=0;redo(P);O*n[1]={nt(L,Q,0,2,P.q[pos(P,0)].x[1])};return sub(P,close(0,P,acts(0,L,P,n),E));}},
{"NOTE synced under another key",[]{spend(0,3);L.to(2*EL+2);Plan P=pay1(e[0],E);O*n[1]={nt(L,P,0,2,rnd())};return sub(P,close(0,P,acts(0,L,P,n),E));}},
{"NOTE from a private fork",[]{L.to(2*EL+2);std::vector<Held> v;Led*f=fork_(v);Plan P=pay1(v[0],E,f);O*n[1]={nt(*f,P,0,2)};return sub(P,close(0,P,acts(0,L,P,n),E));}},
{"sync over the index of the spend",[]{L.to(EL+2);spend(0,3);L.to(3*EL+2);Plan P=pay1(e[0],E);O*n[1]={nt(L,P,0,2)};return sub(P,close(0,P,acts(0,L,P,n),E));}},
{"spend below the creation index, then again",[]{L.to(EL-3);fund(L,E,e);Held h=e.back();Plan P=pay1(h,E);P.fill(EL-1,10);if(auto w=sub(P,close(0,P,acts(0,L,P,0),E)))return w;put(L,P,EL-1);L.to(2*EL+2);P=pay1(h,E);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"index not taken from the expiry",[]{spend(0,3);Led o=L;L.to(2*EL+2);Plan P=pay(e[0],e[3],E);u64 x=X();P.fill(3,10);P.u.x=x;tw([=](Sw&p){if(p.id==S_ACT2)wv<WAct>(p).hx[0]=fu(x&~(EL-1)),wv<WAct>(p).hx[2]=-F1;});return sub(P,close(0,P,acts(0,o,P,0),E));}},
{"second nullifier from an unaligned group",[]{L.to(EL+2);spend(0,3);Plan P=pay1(e[0],E);int i=pos(P,0);F x[2]={P.q[i].x[1],F1},o[4];Hn(G_NF,x,2,o);P.u.tg[2*i]=o[0];P.u.tg[2*i+1]=o[1];tw([](Sw&p){if(p.id==S_ACT1)wv<WAct>(p).hx[1]=-F1;});return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"index bit not a bit",[]{L.to(EL+2);spend(0,3);Plan P=pay1(e[0],E);int i=pos(P,0);F k=P.q[i].x[1],g[3]={nfof(k,4),nfof(k,5),nfof(k,6)},t=-fu(3);P.u.tg[2*i]=g[0]+t*(g[1]-g[0]);P.u.tg[2*i+1]=g[1]+t*(g[2]-g[1]);tw([](Sw&p){if(p.id==S_ACT1)wv<WAct>(p).hx[1]=-fu(4);});return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"renewal after the signed deadline",[]{Plan P=pay(a[0],a[1],A,0,0,4);O*b=close(0,P,0,A,0,0,0);L.to(L.h+4);P.fill(X(),10);return sub(P,facts(0,0,L,P,0,-1,1,b));}},
{"deadline too far",[]{Plan P=pay(a[0],a[1],A,0,0,5*EL);return sub(P,close(0,P,acts(0,L,P,0),A));}},
{"theft: thief's key closes",[]{Plan P=steal();P.who.assign(4,0);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"theft: thief's key, Join",[]{Plan P=steal();P.who.assign(4,0);return sub(P,join(0,P,acts(0,L,P,0,-1,1),okobj(0,E,P)));}},
{"theft: thief's key, Part",[]{Plan P=steal();P.who.assign(4,0);return sub(P,pc(part(0,P,0,okobj(0,E,P)),facts(0,0,L,P,0)));}},
{"unshown note under a narrower mask, Join",[]{Plan P=pay(a[0],a[1],A);P.who[pos(P,1)]=1;return sub(P,join(0,P,acts(0,L,P,0,-1,1),okobj(0,A,P)));}},
{"unshown note under a narrower mask, close",[]{Plan P=pay(a[0],a[1],A);P.who[pos(P,1)]=1;return sub(P,close(0,P,acts(0,L,P,0),A));}},
{"unshown note under a narrower mask, Part",[]{Plan P=pay(a[0],a[1],A);int i=pos(P,1);P.who[i]=1;O*k=okobj(0,A,P),*f=facts(0,0,L,P,0);tw([&](Sw&p){wv<WPart>(p).q[i]=P.q[i];});return sub(P,pc(part(0,P,0,k),f));}},
{"same, closed while open",[]{Plan P=pay(a[0],a[1],A);int i=pos(P,1);P.who[i]=1;O*k=okobj(0,A,P),*f=facts(0,0,L,P,0);tw([&](Sw&p){wv<WPart>(p).q[i]=P.q[i];wv<WPart>(p).fin=F0;});return sub(P,pc(part(0,P,0,k),f));}},
{"same, merged while open",[]{Plan P=pay(a[0],a[1],A);int i=pos(P,1);P.who[i]=1;O*k=okobj(0,A,P),*f=facts(0,0,L,P,0),*z=part(0,P,5,okobj(0,E,P,5));tw([&](Sw&p){wv<WPart>(p).q[i]=P.q[i];wv<WPart>(p).fin=F0;});return sub(P,pc(pm(part(0,P,0,k),z),f));}},
{"one signer of 2-of-3, Join",[]{Plan P=pay(c[0],c[1],C3);return sub(P,join(0,P,acts(0,L,P,0,-1,1),okobj(0,C3,P,0,0,1)));}},
{"one signer of 2-of-3, close",[]{Plan P=pay(c[0],c[1],C3);Acct x=C3;x.t=1;return sub(P,close(0,P,acts(0,L,P,0),x));}},
{"one signer twice",[]{Plan P=pay(c[0],c[1],C3);O*k=okobj(0,C3,P,0,0,1);Sw&p=sigw(0,C3,P.msg(0),1,1,1);P.head(wv<WSJ>(p).p,0);k=go(0,p,0,k);return sub(P,join(0,P,acts(0,L,P,0,-1,1),k));}},
{"signature moved to another transaction",[]{Plan P=pay(a[0],a[1],A);O*k=okobj(0,A,P);P.u.memo[0]++;return sub(P,join(0,P,acts(0,L,P,0,-1,1),k));}},
{"first signer signed another transaction",[]{Plan P=pay(c[0],c[1],C3);O*k=okobj(0,C3,P,0,0,1);P.u.memo[0]++;Sw&p=sigw(0,C3,P.msg(0),2,1,2);P.head(wv<WSJ>(p).p,0);k=go(0,p,0,k);return sub(P,join(0,P,acts(0,L,P,0,-1,1),k));}},
{"victim's part under another sighash",[]{Plan P=steal();O*v=part(0,P,1,okobj(0,A,P,1));P.u.memo[0]++;return sub(P,pc(pm(part(0,P,0,okobj(0,E,P)),v),facts(0,0,L,P,0)));}},
{"part over another list",[]{Plan P=steal(),Q=P;int i=pos(P,0);Q.q[i].x[2]=E.ak;Q.u.a[i]=aof(Q.q[i]);O*k=okobj(0,E,P,1);F m=P.u.m();tw([=](Sw&p){wv<WPart>(p).m=m;});O*v=part(0,Q,1,k);un();return sub(P,pc(pm(part(0,P,0,okobj(0,E,P)),v),facts(0,0,L,P,0)));}},
{"false opening in a part",[]{Plan P=steal();P.who.assign(4,0);O*f=facts(0,0,L,P,0);P.q[pos(P,0)].x[2]=E.ak;return sub(P,pc(part(0,P,0,okobj(0,E,P)),f));}},
{"own spend counted twice, victim skipped",[]{Plan P=steal();P.who[pos(P,1)]=2;O*x=part(0,P,2,okobj(0,E,P,2));return sub(P,pc(pm(pm(x,x),part(0,P,0,okobj(0,E,P))),facts(0,0,L,P,0)));}},
{"position i three times covers i+1",[]{Plan P;do P=steal();while(pos(P,0)!=pos(P,1)+1);P.u.vbal=700;P.who[pos(P,1)]=2;O*x=part(0,P,2,okobj(0,E,P,2));return sub(P,pc(pm(pm(pm(x,x),x),part(0,P,0,okobj(0,E,P))),facts(0,0,L,P,0)));}},
{"opening in a disabled block",[]{Plan P=plan(L,{{a[0],1},{e[0],0}},{{&E,1300,0},{&E,0,0},{&E,0,0},{&E,0,0},{&E,0,0}},{&E},100,50,0);P.fill(X(),10);int i=pos(P,0);O*f=facts(0,0,L,P,0),*k=okobj(0,E,P,1),*y=part(0,P,0,okobj(0,E,P));tw([&](Sw&p){auto&w=wv<WPart>(p);int b=i/3;memmove(w.a+3*b+3,w.a+3*b,32*12);w.en[b]=F0;w.en[3]=F1;w.q[i].x[2]=E.ak;w.a[i]=aof(w.q[i]);});return sub(P,pc(pm(part(0,P,1,k),y),f));}},
#ifndef REAL
{"self-merges to field multiplicities (mock only)",[]{Plan P=steal();P.u.vbal=1000;int s[3]={pos(P,1),pos(P,100),3};F M[3][4];for(int j=0;j<3;j++){P.who[s[j]]=2+j;M[0][j]=F1;M[1][j]=fu(1<<s[j]);M[2][j]=j?-P.q[s[j]].x[3]:P.q[s[j]].x[3];}M[0][3]=fu(4);M[1][3]=fu(15);M[2][3]=fu(1000);for(int i=0;i<3;i++){F v=inv(M[i][i]);for(auto&x:M[i])x*=v;for(int r=0;r<3;r++)if(r!=i){F t=M[r][i];for(int k=0;k<4;k++)M[r][k]-=t*M[i][k];}}
 O*z=part(0,P,9,okobj(0,E,P,9)),*y[3];for(int j=0;j<3;j++)y[j]=part(0,P,2+j,okobj(0,E,P,2+j));for(int b=254;b>=0;b--){go(0,S_(S_PMERGE),z,z,*z);for(int j=0;j<3;j++)if(can(M[j][3]).l[b>>6]>>(b&63)&1)go(0,S_(S_PMERGE),z,y[j],*z);}return sub(P,pc(z,facts(0,0,L,P,0)));}},
#endif
{"output read as a spend (tag weights)",[]{Plan P=pay(e[0],e[3],E);P.u.vbal=2600;O*x=acts(0,L,P,0,-1,1),*k=okobj(0,E,P);int i=pos(P,100);F t=(tagF(TAGS[G_OU])-tagF(TAGS[G_ACT]))*inv(tagF(TAGS[G_OU])-tagF(TAGS[G_FS]));P.q[i].k[0]=F1;P.q[i].k[1]=t;P.q[i].k[2]=-t;return sub(P,join(0,P,x,k));}},
{"fee above the cap",[]{Plan P=pay(a[0],a[1],A);O*b=close(0,P,0,A,0,0,0);P.fill(X(),90);return sub(P,facts(0,0,L,P,0,-1,1,b));}},
{"cap above the change",[]{Plan P=pay(e[0],e[3],E);P.fe.cap=fu(900);redo(P,900);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"change above MAX",[]{L.subsidy=MAXM;coins(L,1,MAXM);Plan P=plan(L,{{e[0],0}},{{&E,0,0},{&E,0,0}},{&E},MAXM+700,50,-MAXM,17);P.fill(X(),10);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"any roots: Unmerge",[]{Plan P=mintp();return sub(P,unmerge(0,empty(L.anc),rts(P),{}));}},
{"any roots: Unanchor",[]{Plan P=mintp();return sub(P,facts(0,0,L,P,0,-1,1,merge(0,unanc(0,empty(F0),P.u),empty(L.anc))));}},
{"any roots: Unanchor from a parcel",[]{Plan P=mintp();return sub(P,facts(0,0,L,P,0,-1,1,merge(0,unanc(0,junk(P),P.u),empty(L.anc))));}},
#define ANY(nm, ID, call)                       \
  {"any roots: set of " nm, [] {                \
     Plan P = mintp(), Q = pay(e[0], e[3], E);  \
     O* z = empty(L.anc);                       \
     auto g = [&](O* x, O* y) {                 \
       Sw& p = S_(ID);                          \
       p.s3 = setof(1, rts(P));                 \
       wv<WGen>(p).x = L.anc;                   \
       return go(0, p, x, y);                   \
     };                                         \
     tw([&](Sw& p) {                            \
       if (p.id == ID) p.s3 = setof(1, rts(P)); \
     });                                        \
     return sub(P, call);                       \
   }},
ANY("Merge",S_MERGE,g(z,z))ANY("Flush",S_FLUSH,g(0,0))ANY("Id",S_ID,g(z,0))ANY("Lift",S_LIFT,g(empty(F0),stretch(0,L,1)))ANY("Join",S_JOIN,join(0,Q,z,okobj(0,E,Q)))ANY("close",S_SIG,close(0,Q,z,E))ANY("PartClose",S_PCLOSE,pclose(0,Q,part(0,Q,0,okobj(0,E,Q)),z))
{"parcel as stamp: Merge left",[]{Plan P=mintp();return sub(P,merge(0,junk(P),empty(L.anc)));}},
{"parcel as stamp: Merge right",[]{Plan P=mintp();return sub(P,merge(0,empty(L.anc),junk(P)));}},
{"parcel as stamp: Flush",[]{Plan P=mintp();return sub(P,flush(0,0,junk(P),0,L.anc));}},
{"parcel as stamp: Unmerge",[]{Plan P=mintp();return sub(P,merge(0,unmerge(0,junk(P),rts(P),{}),empty(L.anc)));}},
{"parcel as stamp: PartClose",[]{Plan P=mintp(),Q=pay(e[0],e[3],E);return sub(P,merge(0,unmerge(0,pc_(Q,part(0,Q,0,okobj(0,E,Q)),junk(P)),rts(P),{Q.u.broot()}),empty(L.anc)));}},
{"parcel as stamp: Join",[]{Plan P=mintp(),Q=pay(e[0],e[3],E);O*k=okobj(0,E,Q),*j=junk(P);tw([](Sw&p){wv<WPart>(p).hk=F1;});O*s=join(0,Q,j,k);un();return sub(P,merge(0,unmerge(0,s,rts(P),{Q.u.broot()}),empty(L.anc)));}},
{"absent child read as a stamp: Merge",[]{Plan P=mintp();Sw&p=S_(S_MERGE);O*z=empty(L.anc);wv<WGen>(p).x=L.anc;p.s2=setof(2,rts(P));return sub(P,go(0,p,z,0));}},
{"stretch header as actions",[]{Plan P=mintp();auto r=rts(P);O*s=0;Sw&p=S_(S_INGEST);wv<WIngest>(p).R=r[4];p.s3=setof(0,{});SB_[0][4096]=F1;O*j=go(0,p,0,0);tw([](Sw&p){memset(wv<WGen>(p).fl+1,0,160);});s=flush(0,j,0,0,L.anc);un();return sub(P,facts(0,0,L,P,0,-1,1,s));}},
{"root weight not a bit",[]{Plan P=mintp();OANC=L.anc;tw([&](Sw&p){if(p.id==S_ACTOUT){auto&w=wv<WAct>(p);w.pl[5][5]=P.u.broot()*inv(P.u.froot());}});O*x=acts(0,L,P,0,-1,1);un();return sub(P,flush(0,x));}},
{"Flush selector not a bit",[]{Plan P=mintp();O*s=facts(0,0,L,P,0,-1,1,empty(L.anc));tw([&](Sw&p){auto&w=wv<WGen>(p);w.f=P.fe;w.ex=fu(P.u.x);w.b[3]=P.u.broot()*inv(P.u.froot());w.fl[5]=F1;});return sub(P,flush(0,0,s));}},
{"Flush factor flag not a bit",[]{Plan P=mintp();O*s=facts(0,0,L,P,0,-1,1,empty(L.anc));F t=inv(P.u.froot()+F1-P.u.broot());tw([&](Sw&p){auto&w=wv<WGen>(p);w.f=P.fe;w.ex=fu(P.u.x);w.b[3]=F1;w.fl[5]=t;p.s3=setof(1,rts(P));vscale(SB_[1],SB_[1],t,8);});s=flush(0,0,s);tw([&](Sw&p){*(F*)p.s2=t;});return sub(P,unmerge(0,s,rts(P),{}));}},
#define FK(nm, call)                                   \
  {"fork's facts moved to the chain: " nm, [] {        \
     L.to(L.h + 2);                                    \
     std::vector<Held> v;                              \
     Led* f = fork_(v);                                \
     Plan P = pay(v[0], v[1], E, 0, f);                \
     O *x = acts(0, *f, P, 0), *s = close(0, P, x, E); \
     auto fa = [&](Sw& p) { wv<WGen>(p).x = L.anc; };  \
     return sub(P, call);                              \
   }},
FK("as is",s)FK("ActOut",(tw([](Sw&p){if(p.id==S_ACTOUT)wv<WAct>(p).prev=L.anc;}),close(0,P,acts(0,*f,P,0,-1,1),E,0,0,0)))FK("Merge left",(x=empty(F0),tw(fa),merge(0,s,x)))FK("Merge right",(x=empty(F0),tw(fa),merge(0,x,s)))FK("Flush left",(s=close(0,P,0,E,0,0,0),x=acts(0,*f,P,0,-1,1),tw(fa),flush(0,x,s)))FK("Flush right",(tw(fa),flush(0,0,s)))
FK("Lift",one1(0,S_LIFT,s,stretch(0,L,2)))FK("joined stretches",one1(0,S_LIFT,s,stretchjoin(0,stretch(0,*f,1),stretch(0,L,1))))FK("stretch member",(tw([&](Sw&p){p.s3=setof(1,{f->anc});}),one1(0,S_LIFT,s,stretch(0,L,1))))
FK("stretch flag not a bit",(tw([&](Sw&p){auto&w=wv<WStretch>(p);w.start=w.b[1][0]=f->anc;w.fl[0]=F0;w.fl[1]=(L.anc-f->anc)*inv(Hn(G_EP,w.b[1],8)-f->anc);}),one1(0,S_LIFT,s,stretch(0,L,1))))
FK("parcel as stretch",([&]{Sw&p=S_(S_INGEST);auto&w=wv<WIngest>(p);w.g0=w.g1=F1;w.R=L.anc;p.s3=setof(0,{f->anc});return one1(0,S_LIFT,s,go(0,p,0,0));}()))
{"Drop on a parcel",[]{Plan P=mintp();one1(0,S_DROP,junk(P));return (const char*)0;}},
{"payee republishes the payer's output",[]{Plan P=plan(L,{{a[0],0},{a[1],0}},{{&E,300,0}},{&A},900,50,0),Q=pay1(e[0],E);Q.ou[1]=P.ou[0];Q.ou[0].v=fu(300);redo(Q);return sub(Q,close(0,Q,acts(0,L,Q,0),E));}},
{"prover publishes the facts with no bundle root",[]{Plan P=pay(a[0],a[1],A);return sub(P,facts(0,0,L,P,0));}},
{"no fee root",[]{Plan P=pay(a[0],a[1],A);return sub(P,close(0,P,acts(0,L,P,0),A,0,0,0));}},
{"an output cut out of the stamp",[]{Plan P=pay(e[0],e[3],E);O*s=close(0,P,acts(0,L,P,0),E);auto r=rts(P);F d=r[pos(P,100)];r.erase(r.begin()+pos(P,100));return sub(P,unmerge(0,s,r,{d}));}},
{"stamp merged with itself",[]{Plan P=pay(e[0],e[3],E);O*s=close(0,P,acts(0,L,P,0),E);return sub(P,merge(0,s,s));}},
{"pair, fee or expiry edited after proving",[]{Plan P=pay(e[0],e[3],E);O*s=close(0,P,acts(0,L,P,0),E);P.u.x--;auto w=sub(P,s);P.u.x++;P.u.fee++;w=w?sub(P,s):0;P.u.fee--;std::swap(P.u.tg[0],P.u.tg[1]);return w?sub(P,s):0;}},
{"anchor-free stamp in a block",[]{Plan P=plan(L,{},{{&E,1,0},{&E,0,0},{&E,0,0}},{&E},20,20,-21,16);P.fill(X(),10);OANC=F0;return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"unlisted stripped bundle",[]{Plan P=mintp();P.u.strip();return blk(L,{P.u},0);}},
{"listed, absent",[]{Plan P=pay(e[0],e[3],E),Q=mintp();return blk(L,{stamped(P.u,close(0,P,acts(0,L,P,0),E),{&Q.u},1)},0);}},
{"listed twice",[]{Plan P=pay(e[0],e[3],E),Q=pay(e[1],e[4],E),R=pay(a[0],a[1],A);O*r=close(0,R,acts(0,L,R,0),A);return blk(L,{stamped(P.u,merge(0,close(0,P,acts(0,L,P,0),E),r),{&R.u},1),stamped(Q.u,merge(0,close(0,Q,acts(0,L,Q,0),E),r),{&R.u},1),R.u},0);}},
{"double spend, same index",[]{spend(0,3);Plan P=pay(e[0],e[3],E);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"double spend, next index",[]{spend(0,3);L.to(2*EL-GAP);Plan P=pay(e[0],e[3],E);L.to(2*EL-1);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"double spend, next index first",[]{L.to(EL-GAP+1);spend(0,3);L.to(EL-1);Plan P=pay(e[0],e[3],E);P.fill(EL-1,10);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"one note twice in a bundle",[]{Plan P=pay(e[0],e[0],E);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"replay after the window",[]{Plan P=pay(e[0],e[3],E);O*s=close(0,P,acts(0,L,P,0),E);put(L,P,P.u.x);L.to(2*EL+1);return sub(P,s);}},
{"version mined before its life",[]{Plan P=pay(e[0],e[3],E);P.fill(L.h+GAP,10);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"transparent input reused",[]{Plan P=plan(L,{},{{&E,1,0},{&E,0,0},{&E,0,0}},{&E},20,20,-21,1);P.fill(X(),10);OANC=L.anc;return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"anchor too old",[]{OANC=L.anc;L.to(L.h+2*EL+GAP);Plan P=plan(L,{},{{&E,1,0},{&E,0,0},{&E,0,0}},{&E},20,20,-21,16);P.fill(X(),10);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"mint above subsidy and fees",[]{L.mints={{F1,SUBS-400},{F1,401}};return blk(L,{},0);}},
{"fee paid from nothing",[]{OANC=L.anc;Plan P=plan(L,{},{{&E,0,0},{&E,0,0},{&E,0,0}},{&E},900,900,-900);P.u.xn=0;P.fill(X(),899);return sub(P,close(0,P,acts(0,L,P,0),E));}},
{"length prefix 0xFF",[]{Plan P=pay(e[0],e[3],E);Bu u=stamped(P.u,close(0,P,acts(0,L,P,0),E),{},1),z;u.proof.resize(std::max<size_t>(u.proof.size(),70000));By b=u.ser();b[b.size()-u.proof.size()-5]=255;return bparse(b,0,z);}},
#define CS(nm, F_, R_)                                                        \
  {"close: " nm " selector not a bit", [] {                                   \
     Plan P = mintp(), Q = pay(e[0], e[3], E);                                \
     O *s = facts(0, 0, L, P, 0, -1, 1, empty(L.anc)), *x = acts(0, L, Q, 0); \
     auto r = rts(Q);                                                         \
     int i = R_;                                                              \
     tw([&](Sw& p) { wv<WSJ>(p).F_ = P.u.broot() * inv(r[i]); });             \
     O* z = close(0, Q, x, E);                                                \
     un();                                                                    \
     r.erase(r.begin() + i);                                                  \
     return sub(P, unmerge(0, merge(0, s, z), rts(P), r));                    \
   }},
CS("fee",ff,3)CS("output",fo,pos(Q,100))
#ifdef GAPS
#include "attacks_gaps.h"
#endif
{"seal of a public node",[]{Plan P=pay(e[0],e[3],E);NOREL=1;auto w=sub(P,close(0,P,acts(0,L,P,0),E));NOREL=0;return w;}},
{"mergeable proof in a block",[]{ANYS=1;Plan P=pay(e[0],e[3],E);return blk(L,{stamped(P.u,close(0,P,acts(0,L,P,0),E),{},0)},0);}}};
static const char* run1(int k) {
  Fr _;
  delete LP;
  LP = new Led(*B0);
  auto e0 = e;
  u64 r = rc_, x = xi;
  FID = -1;
  const char* w;
  try {
    w = T_[k].f();
  } catch (Err& z) { w = z.e; }
  un();
  LEFT = 0;
  OL = -1;
  OANC = F0;
  e = e0;
  rc_ = r;
  xi = x;
  return w;
}
int main(int ac, char** av) {
  int one = ac > 1 ? atoi(av[1]) : -1;
  for (int i = 2; i + 1 < ac; i += 2)
    if (atoi(av[i]) < 0) LDEL |= 1 << atoi(av[i + 1]);
    else DX[ND_][0] = atoi(av[i]), DX[ND_++][1] = atoi(av[i + 1]);
  MEMO = 8;
  init();
  A = acct(1);
  E = acct(2);
  C3 = acct(3, 2, 3);
  LP = B0 = new Led;
  L.filler(40, 0);
  coins(L, 16, 4000);
  fund(L, A, a);
  fund(L, E, e);
  fund(L, E, e);
  fund(L, C3, c);
  LP = 0;
  if (one >= 0) {
    FORCE = 1;
    if (one < (int)T_.size()) {
      auto w = run1(one);
      printf("%2d %-52s deleted %d: %s\n", one, T_[one].n, ND_ + __builtin_popcountll(LDEL), w ? w : "ACCEPTED");
    }
    fflush(stdout);
    _exit(0);
  }
  const char* ln[] = {
      "listed, absent", "unlisted", "listed twice", "anchor unknown", "outside its life", "tg1 in Fwd", "tg0 in Fwd",
      "tg1 in Base",    "-",        "pool",         "input spent",    "anchor too old"};
  int k2 = 0;
  for (size_t k = 0; k < T_.size(); k++) {
    ND_ = LDEL = 0;
    std::string s, d;
    const char* w;
    for (int i = 0; i < 7; i++) {
      w = run1(k);
      if (!w) break;
      char b[64];
      int j = 0;
      while (j < L_N && strcmp(w, ln[j])) j++;
      if (FID >= 0) {
        DX[ND_][0] = FID;
        DX[ND_++][1] = FIX;
        sprintf(b, " %d %d", FID, FIX);
        d += b;
        sprintf(b, " %d/%d@%d", FID, FIX, FLN);
        s += b;
      } else if (j < L_N) {
        LDEL |= 1 << j;
        s = s + " [" + w + "]";
        sprintf(b, " -1 %d", j);
        d += b;
      } else break;
    }
    printf("%2zu %-52s stopped by%s -> %s\n", k, T_[k].n, s.c_str(),
           w ? w : s.size() || strstr(T_[k].n, "must pass") ? "accepted" : "accepted: ideal objects lack this check, which the fold makes");
    if (!strstr(T_[k].n, "(mock only)")) {
      fprintf(stderr, "%d\n", k2);
      if (d.size()) fprintf(stderr, "%d%s\n", k2, d.c_str());
      k2++;
    }
  }
  fflush(stdout);
  _exit(0);
}
