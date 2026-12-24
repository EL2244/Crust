#define DS(at)                                               \
  L.to(at* EL + 2);                                          \
  spend(0, 3);                                               \
  L.to(4 * EL + 2);                                          \
  Plan P = pay1(e[0], E);                                    \
  F cm = e[0].cm(), mk = mkof(P.sp[0], 0), x = nfat(mk, at); \
  auto& fi_ = *L.fl[at];
#define MI                              \
  L.to(3 * EL + 2);                     \
  Held b = bogus();                     \
  Plan P = pay1(b, E);                  \
  P.e0[0] = 1;                          \
  redo(P);                              \
  F cm = b.cm(), mk = mkof(P.sp[0], 1); \
  File fk;                              \
  fk.sort({cm});                        \
  fk.tree();                            \
  fk.lh = F1;
#define GO(o)                                        \
  {                                                  \
    O* n[1] = {o};                                   \
    un();                                            \
    return sub(P, close(0, P, acts(0, L, P, n), E)); \
  }
#define RD(body)                 \
  tw([&](Sw& p) {                \
    if (p.id == S_NINIT) return; \
    auto& w = wv<WExt>(p);       \
    for (int i = 0; i < 3; i++)  \
      if (w.r[i].x == x) {       \
        WRd& r = w.r[i];         \
        body                     \
      }                          \
  });
#define SG(a, b) \
  VF nf;         \
  for (u64 j = a; j < b; j++) nf.push_back(nfat(mk, j));
#define FK                                 \
  File fk;                                 \
  {                                        \
    VF z;                                  \
    for (auto& y : fi_.k)                  \
      if (y != can(x)) z.push_back(y* R2); \
    fk.sort(z);                            \
    fk.tree();                             \
    fk.lh = fi_.lh;                        \
  }                                        \
  WRd q;                                   \
  fk.read(x, q);                           \
  F lf = Ht(TG_GAP, q.v);
#define OV(nm, ix, side, k)                   \
  {"gaps: spent value, overflow in " nm, [] { \
     DS(ix)                                   \
     RD(if (side) {                           \
       fi_.at(fi_.rank(x) - 1, r);            \
       r.x = x;                               \
     } r.hk[side] = fu(k);)                   \
     GO(ext(0, L, cm, mk, 0, 3))              \
   }},
OV("nothing, low side",1,0,0)OV("nothing, high side",1,1,0)OV("a 64-bit piece, slot 0",2,0,2)OV("a 16-bit piece, slot 0",2,1,9)OV("a bit, slot 0",2,0,22)OV("a 64-bit piece, slot 1",0,1,1)OV("a 16-bit piece, slot 1",0,0,3)OV("a bit, slot 1",0,1,10)OV("a 64-bit piece, slot 2",1,0,1)OV("a 16-bit piece, slot 2",1,1,9)OV("a bit, slot 2",1,0,70)
#define NBS(k)                                                                         \
  {"gaps: neighbour selector " #k " not a bit", [] {                                   \
     DS(1)                                                                             \
     RD(r.s[1 - k] = F0; for (int t = 1;; t++) {                                       \
       r.s[k] = (x - fu(t) - r.v[0]) * inv(r.v[1 + k] - r.v[0]);                       \
       if (!(can(r.v[1] + r.s[k] * (r.v[2 + k] - r.v[1]) - x - F1).l[3] >> 61)) break; \
     })                                                                                \
     GO(ext(0, L, cm, mk, 0, 3))                                                       \
   }},
NBS(0)NBS(1)
{"gaps: both neighbour selectors",[]{L.to(EL+2);Plan Q=pay1(e[0],E);F y=nfat(mkof(Q.sp[0],0),1);Led s=L;for(int t=0;;t++){L=s;L.extra={y-fu(9),y-fu(8),y-fu(7)};for(int i=0;i<t;i++)L.extra.push_back(y-fu(10+i));u64 r=rc_;spend(0,3);L.to(2*EL+2);if(L.fl[1]->rank(y)%3==0)break;rc_=r;}L.to(4*EL+2);Plan P=pay1(e[0],E);F cm=e[0].cm(),mk=mkof(P.sp[0],0),x=y;RD(L.fl[1]->at(L.fl[1]->rank(x)-1,r);r.x=x;r.s[0]=r.s[1]=F1;)GO(ext(0,L,cm,mk,0,3))}},
{"gaps: leaf without the value",[]{DS(0)FK RD(memcpy(r.v,q.v,192);)GO(ext(0,L,cm,mk,0,3))}},
{"gaps: subtree without the value",[]{DS(0)FK RD(memcpy(r.v,q.v,192);r.c[0][2*lo64(r.b[0])+lo64(r.b[1])]=lf;)GO(ext(0,L,cm,mk,0,3))}},
{"gaps: path bit 0 not a bit",[]{DS(0)FK RD(memcpy(r.v,q.v,192);r.b[1]=F0;r.b[0]=(lf-r.c[0][0])*inv(r.c[0][2]-r.c[0][0]);)GO(ext(0,L,cm,mk,0,3))}},
{"gaps: path bit 1 not a bit",[]{DS(0)FK RD(memcpy(r.v,q.v,192);r.b[0]=F0;r.b[1]=(lf-r.c[0][0])*inv(r.c[0][1]-r.c[0][0]);)GO(ext(0,L,cm,mk,0,3))}},
{"gaps: level flag not a bit",[]{DS(0)FK RD(memcpy(r.v,q.v,192);F t=Hn(G_NODE,r.c[0],4);r.b[0]=r.b[1]=F0;r.c[0][0]=lf;r.a[0]=(t-lf)*inv(Hn(G_NODE,r.c[0],4)-lf);)GO(ext(0,L,cm,mk,0,3))}},
{"gaps: file without the value",[]{DS(2)FK RD(r=q;)GO(ext(0,L,cm,mk,0,3))}},
{"gaps: file without the value, then the true chain",[]{DS(1)FK RD(r=q;)GO(ext(0,L,cm,mk,0,3))}},
{"gaps: file of another index",[]{DS(2)RD(L.fl[1]->read(x,r);)GO(ext(0,L,cm,mk,0,3))}},
{"gaps: index skipped",[]{DS(1)GO(ext(0,L,cm,mk,2,3,ext(0,L,cm,mk,0,1)))}},
{"gaps: hole in the read flags",[]{DS(2)O*s=ext(0,L,cm,mk,0,1);tw([&](Sw&p){auto&w=wv<WExt>(p);idle(w.r[1],1);fi_.read(nfat(mk,3),w.r[2]);});GO(ext(0,L,cm,mk,1,3,s))}},
{"gaps: key swapped along the chain",[]{DS(1)GO(ext(0,L,cm,mk,2,3,ext(0,L,cm,F1,0,2)))}},
{"gaps: note swapped along the chain",[]{L.to(4*EL+2);Held b=bogus();Plan P=pay1(b,E);P.e0[0]=0;redo(P);F mk=mkof(P.sp[0],0);GO(ext(0,L,b.cm(),mk,2,3,ext(0,L,e[0].cm(),mk,0,2)))}},
{"gaps: group not aligned",[]{DS(2)O*s=ext(0,L,cm,mk,0,2);F i2[2]={mk,fu(2)};RD(w.hb[1]=-F1;fi_.read(Hn(G_NF,i2,2),r);)GO(ext(0,L,cm,mk,2,3,s))}},
{"gaps: index bit 0 not a bit",[]{DS(2)O*s=ext(0,L,cm,mk,0,2);F u=nfat(mk,6),v=nfat(mk,7);RD(w.hb[0]=-fu(4);fi_.read(u-fu(4)*(v-u),r);)GO(ext(0,L,cm,mk,2,3,s))}},
{"gaps: index bit 1 not a bit",[]{DS(2)O*s=ext(0,L,cm,mk,0,2);F u=nfat(mk,4),v=nfat(mk,6);RD(w.hb[1]=-fu(2);fi_.read(u-(v-u),r);)GO(ext(0,L,cm,mk,2,3,s))}},
{"gaps: invented note, start",[]{MI GO(ext(0,L,cm,mk,1,2))}},
{"gaps: invented note in an invented file, start",[]{MI F x=cm;RD(fk.read(x,r);)GO(ext(0,L,cm,mk,1,2))}},
{"gaps: start with no read",[]{MI P.e0[0]=2;redo(P);mk=mkof(P.sp[0],2);F x=cm;RD(if(!i){fk.read(x,r);w.r[1]=r;w.r[1].g=F0;})GO(ext(0,L,cm,mk,2,3))}},
{"gaps: start on an invented file, then the true chain",[]{MI F x=cm;RD(fk.read(x,r);fk.read(nfat(mk,1),w.r[1]);)O*s=ext(0,L,cm,mk,1,2);un();GO(ext(0,L,cm,mk,2,3,s))}},
{"gaps: creation index moved up",[]{DS(0)P.e0[0]=1;redo(P);GO(ext(0,L,cm,mkof(P.sp[0],1),1,3))}},
{"gaps: value filed twice",[]{L.to(EL+2);Plan Q=pay1(e[0],E);L.extra={nfat(mkof(Q.sp[0],0),1)};DS(1)GO(ext(0,L,cm,mk,0,3))}},
{"gaps: NOTE used before its file is in the anchor",[]{L.to(3*EL+2);Plan P=pay1(e[0],E);O*s=ext(0,L,e[0].cm(),mkof(P.sp[0],0),0,3);L=*B0;L.to(3*EL+1);P=pay1(e[0],E);GO(s)}},
{"gaps: segment as a NOTE",[]{DS(1)SG(0,1)GO(ext(0,L,cm,mk,2,3,segment(0,L,nf,0,1)))}},
{"gaps: service, spent value",[]{DS(1)SG(0,3)GO(ninit(0,L,cm,mk,segment(0,L,nf,0,3)))}},
{"gaps: service, spent value, two-read step",[]{DS(1)SG(0,3)TWO_=1;RD(r.hk[0]=fu(2);)O*s=0;try{s=segment(0,L,nf,0,3);}catch(Err&z){TWO_=0;throw;}TWO_=0;un();GO(ninit(0,L,cm,mk,s))}},
{"gaps: local, spent value, two-read step",[]{DS(1)TWO_=1;RD(r.hk[0]=fu(4);)O*s=0;try{s=ext(0,L,cm,mk,0,3);}catch(Err&z){TWO_=0;throw;}TWO_=0;GO(s)}},
{"gaps: service, junk value",[]{DS(1)SG(0,3)nf[1]=F1;GO(ninit(0,L,cm,mk,segment(0,L,nf,0,3)))}},
{"gaps: service, false file, then the true chain",[]{DS(1)FK SG(0,4)RD(r=q;)O*s=segment(0,L,nf,0,4);un();GO(ninit(0,L,cm,mk,s))}},
{"gaps: service, index bit not a bit",[]{DS(1)SG(0,4)F t=-fu(4),u=inv(F1-t);nf[0]*=u;nf[1]=(nf[1]-t*nf[0])*u;nf[2]=(nf[2]-t*nf[1])*u;nf[3]-=t*nf[2];tw([&](Sw&p){auto&w=wv<WExt>(p);if(w.e==F0)w.hb[0]=t;});O*s=segment(0,L,nf,0,4);un();GO(ninit(0,L,cm,mk,s))}},
{"gaps: service, words misplaced",[]{DS(1)SG(0,3)std::swap(nf[0],nf[1]);tw([&](Sw&p){auto&w=wv<WExt>(p);w.hb[0]=w.e==F0?F1:w.e==F1?-F1:F0;});O*s=segment(0,L,nf,0,1);VF n1={nf[1]},n2={nf[2]};s=segment(0,L,n1,1,2,s);un();GO(ninit(0,L,cm,mk,segment(0,L,n2,2,3,s)))}},
#ifdef VALTREE
#define nameof(a, b) ctree({cm}, 0, 0, 5)
#define bhof(a, ...) Hn(G_LEAF, {a, rtree(__VA_ARGS__)})
#define NV(nm, body)                                  \
  {"tree: invented new note, " nm, [] {               \
     Held b = bogus();                                \
     F cm = b.cm();                                   \
     Plan P = pay1(b, E);                             \
     tw([&](Sw& p) {                                  \
       if (p.id == S_ACT1) {                          \
         auto& w = wv<WAct>(p);                       \
         auto& q = w.n[0].p;                          \
         body                                         \
       }                                              \
     });                                              \
     return sub(P, close(0, P, acts(0, L, P, 0), E)); \
   }},
NV("true path",)NV("leaf word replaced",q.c[15][0]=cm;)NV("own chunk",ctree({cm},0,&q,5,0,11);)NV("own tree",vpath({nameof(0,0)},0,{cm},cm,&q);)NV("bit 0 not a bit",q.b[30]=(cm-q.c[15][0])*inv(q.c[15][2]-q.c[15][0]);)NV("bit 1 not a bit",q.b[31]=(cm-q.c[15][0])*inv(q.c[15][1]-q.c[15][0]);)NV("no root chosen",memset(w.n[0].r,0,96);)
{"tree: invented second note, Act2",[]{Held b=bogus();Plan P=pay(b,e[0],E);return sub(P,close(0,P,acts(0,L,P,0),E));}},{"tree: invented first note, Act2",[]{Held b=bogus();Plan P=pay(e[0],b,E);return sub(P,close(0,P,acts(0,L,P,0),E));}},
#endif
#define MC         \
  L.to(EL + 2);    \
  L.filler(9, 77); \
  blk(L, {});      \
  MI
#define FC(x, y)                                                         \
  tw([&](Sw& p) {                                                        \
    if (p.id == S_NINIT) {                                               \
      static F s3[8192];                                                 \
      p = ninit(cm, mk, {nameof(setof(0, {cm}), 0)}, 0, {cm}, x, y, s3); \
    }                                                                    \
  });
{"gaps: service, invented note",[]{MC SG(1,2)GO(ninit(0,L,cm,mk,segment(0,L,nf,1,2)))}},
{"gaps: service, invented chunk",[]{MC SG(1,2)O*s=segment(0,L,nf,1,2);FC(L.fl[1]->rt,L.fl[1]->lf)GO(ninit(0,L,cm,mk,s))}},
{"gaps: service, invented first index",[]{MC SG(1,2)F x=nf[0];fk.lh=bhof(F1,{nameof(setof(0,{cm}),0)});RD(fk.read(x,r);)O*s=segment(0,L,nf,1,2);un();nf={nfat(mk,2)};s=segment(0,L,nf,2,3,s);FC(fk.rt,F1)GO(ninit(0,L,cm,mk,s))}},
{"gaps: pending NOTE extended",[]{L.to(EL+2);spend(0,3);L.to(70*EL+2);Plan P=pay1(e[0],E);F cm=e[0].cm(),mk=mkof(P.sp[0],0);SG(0,68)nf[1]=F1;O*s=segment(0,L,nf,0,68);GO(ext(0,L,cm,mk,68,69,go(0,initw(L,cm,mk,0),s,0)))}},
{"gaps control: 70 indices, service, then local, then service",[]{L.to(70*EL+2);Plan P=pay1(e[0],E);F cm=e[0].cm(),mk=mkof(P.sp[0],0);SG(0,66)O*s=ext(0,L,cm,mk,66,68,ninit(0,L,cm,mk,segment(0,L,nf,0,66)));nf.clear();for(u64 j=68;j<70;j++)nf.push_back(nfat(mk,j));GO(go(0,S_(S_BIND),s,segment(0,L,nf,68,70)))}},
{"gaps control: every start and length to 9, both widths",[]{L.to(10*EL+2);Plan P=pay1(e[0],E);F cm=e[0].cm(),mk=mkof(P.sp[0],0);for(int t=0;t<2;t++)for(u64 a=1;a<6;a++){Fr _;TWO_=t;SG(a,9)O*s=0;u64 j=a;for(int k=1;j<9;k=k%3+1){u64 b=std::min<u64>(9,j+k);s=segment(0,L,VF(nf.begin()+j-a,nf.end()),j,b,s);j=b;}s=go(0,S_(S_BIND),ext(0,L,cm,mk,0,a),s);TWO_=0;O*n[1]={s};if(auto w=L.stamp(stamped(P.u,close(0,P,acts(0,L,P,n),E,1),{},0),{}))return w;}return (const char*)0;}},
