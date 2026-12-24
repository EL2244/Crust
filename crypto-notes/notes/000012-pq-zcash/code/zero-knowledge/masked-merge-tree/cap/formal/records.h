// records.h: what add_listing and add_content read of a record, as indeterminates. Bits of positions are bits, and so are the choices of a depth and of a subroot.
#pragma once
static void words(K*o,const char*s,int n){for(int i=0;i<n;i++)o[i]=var(name(s,i));}
static void vectors(KV*o,const std::string&s,int n){K t[64]; for(int k=0;k<n;k++){for(int i=0;i<64;i++)t[i]=var(name(s.c_str(),64*k+i)); aos2kv(t,o+k);}}
static void at_points(KV*o,const char*s,int n,int columns,const K*lq){K t[64]; for(int k=0;64*k<n;k++){for(int i=0;i<64;i++){t[i]=K0; for(int q=0;q<columns&&64*k+i<n;q++)t[i]=kx(t[i],sm(lq[q],var(name(s,q,64*k+i))));} aos2kv(t,o+k);}} // sum over q of lq[q] times a weight for point q
// top: the depths of a cap's top. Otherwise each round but the first climbs to a depth that the record chooses
static void formal_batch(NodeSum&s,bool top,const K*lq){NT&T=*NODE; static BatchTables t; static Nd r; r.ty=NODE; t.r=&r; s.theta=K1; s.listed.push_back({&t,K1}); s.packs.resize(1664+64);
 words(s.x1,"n.x1",316); words(s.la,"n.la",64); words(s.a1,"n.a",64); words(s.x2,"n.x2",T.N2); words(s.pw,"n.pw",2*T.ms-1); words(s.x3,"n.x3",4*SLOTS-3); words(s.xt,"n.xt",KK); words(s.uv,"n.uv",KK); words(&s.packs[0],"n.packs",KK);
 for(int i=0;i<ROUNDS;i++)for(int d=0;d<=PATH;d++){K on=!i?kand(d==PATH,K1):top?kand(!d,K1):d&1?K0:var(name("n.depth",d),1); s.depth[i][d]=on; for(int p=0;p<32;p++)s.root[i][d][p]=sm(on,var(name("n.root",i,p)));}
 Lay*L=T.get(T.G,&r); for(int q=0;q<NCOLS;q++){for(int d=0;d<T.dep;d++)s.one[L->m[d?T.cp+q*T.dep+d-1:q*T.cb+T.cb-1]]=var(name("n.point",q,d),1); for(int i=0;i<64;i++)s.top[q][i]=var(name("n.subroot",q,i),1); for(int b=0;b<16;b++)vectors(t.ob[q]+b,name("n.column",q,b),1);}
 s.one[L->m[T.w[0].c0+T.w[0].B-1]]=K1; for(int i=0;i<16;i++)vectors(s.hint[i],name("n.hint",i),28); at_points(s.om,"n.X",64*63,NCOLS,lq);}
static void run_node(GroupSink&S,Push&e,const FoldPoint&p,NodeSum&s){e.point(p,&S); e.kind(NODE->get(NODE->G,0),node_strings()); node_terms(e,s);}
// the constant of the slot, with that of the selectors of rounds
static K slot_constant(const Push&e){K u[3][128],y; Gradients::rounds(e,u,y); return y;}
static void formal_content(ContentSum&s,const K*lq){QT&T=*CONTENT; auto&z=T.z; static LRec r; r.ty=CONTENT; Lay*L=T.get(NODE->G,&r); const short*m=L->m; s.theta=K1;
 words(s.X1,"g.x1",316); words(s.Xb,"g.x2",156); words(s.X3,"g.x3",T.s.NP3); words(s.AL,"g.linear",T.nv); words(s.XT,"g.xt",T.nv); words(s.Psi,"g.psi",T.s.DL); words(s.xiXT,"g.xixt",T.s.DL); words(s.la,"g.ports",T.s.NPW); words(s.gate,"g.gate",89); for(int i=90;i<NX;i++)s.gate[i]=var(name("g.gate",i));
 s.x=var("g.x"); s.y0=var("g.y0"); words(s.rw,"g.rounds",4); for(int i=0;i<7;i++)words(s.digest[i],name("g.digest",i).c_str(),digest_symbols(i)); words(s.nx,"g.nx",16);
 for(int c=0;c<64*GROUPS_TOP;c++)if(L->dst[c]>=0&&L->half[c])s.one[c]=K1; for(int i=0;i<21;i++)s.one[m[T.up(i/3,i%3)]]=var(name("g.g",i%3),1);
 for(int q=0;q<COLS;q++){for(int d=0;d<T.s.LV;d++)s.one[m[d?T.cp+q*T.s.LV+d-1:q*T.cb+T.cb-1]]=var(name("g.point",q,d),1); for(int i=0;i<64;i++)s.top[q][i]=var(name("g.subroot",q,i),1);}
 for(int q=0;q<ACOLS;q++){for(int d=0;d<z.lv;d++)s.one[m[d?T.ap+q*z.lv+d-1:T.n0+q*T.ab+T.ab-1]]=var(name("a.point",q,d),1); for(int i=0;i<64;i++)s.atop[q][i]=var(name("a.subroot",q,i),1); s.wbz[q]=var(name("a.z",q));}
 for(int i=0;i<16;i++)vectors(s.hint[i],name("g.hint",i),28); words(s.ga,"a.gamma",z.nr-1); words(s.zerho,"a.zerho",7); words(s.de,"a.delta",136); words(s.zr,"a.zr",136); words(s.ze,"a.zeta",12); words(s.l4,"a.l4",4); words(s.l7,"a.l7",7); s.c0=var("a.c0");
 for(int i=0;i<3;i++)words(s.adigest[i],name("a.digest",i).c_str(),30); words(s.ax,"a.m",16); s.g=sm(var("a.g"),basis(36)); at_points(s.omz,"g.X",T.nz,COLS,lq); at_points(s.omy,"g.Y",T.s.md,COLS,lq); at_points(s.ao,"a.X",128,ACOLS,lq);}
