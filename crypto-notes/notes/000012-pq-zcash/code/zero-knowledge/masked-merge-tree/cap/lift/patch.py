# patch.py OUT [base]: copies the sources of the logged design's group proof, slots and block proof into OUT, and gives them the lift of anchors:
# the port ca = H_ac(sl, rt; l), and d1 = the first 62 bytes of H_af(ot, ca; nonce). In memory, bytes 60 and 61 of d1 follow the seven digests of 60 bytes.
import os, sys, shutil, glob
HERE = os.path.dirname(os.path.abspath(__file__)); CODE = HERE + '/../../../..'; CHAIN = CODE + '/systems/logged-design/chain'; OUT = sys.argv[1]
shutil.rmtree(OUT, ignore_errors=True)
for d in 'payment', 'node', 'seal': shutil.copytree(CHAIN + '/' + d, OUT + '/' + d, ignore=shutil.ignore_patterns('__pycache__'))
for f in glob.glob(CODE + '/shared/group-proof/*.h'): shutil.copy(f, OUT + '/payment') if not os.path.exists(OUT + '/payment/' + os.path.basename(f)) else None
def edit(f, *pairs):
    s = open(OUT + '/' + f).read()
    for a, b in pairs: assert s.count(a) == 1, (f, a, s.count(a)); s = s.replace(a, b)
    open(OUT + '/' + f, 'w').write(s)
if len(sys.argv) > 2: sys.exit()

# ---- the relation: one more call. It takes the last box, which was idle
edit('payment/circuit.h', ('+4*RING+CTL/2+', '+4*RING+4+CTL/2+'), ('Inp in[NI_];};', 'Inp in[NI_]; u64 sl[4],rt[8],l;};'), ('z[C6],ct[CTL];', 'z[C6],ca[8],ct[CTL];'))
edit('payment/builder.h', ('tCT=NPW-CTL/2}', 'tCT=NPW-CTL/2,tCA=tCT-4}'))
edit('payment/circuit.cpp',
     ('static void cell(){', 'static void cell(){Cell ac=bx(NBOX-1); set(ac,0,256,OW(sl),"sl"); zw(ac,4,2); set(ac,512,512,OW(rt),"rt"); set(ac,1024,32,OW(l),"l"); '
      'Q("ac tag").a(ac,CP(1056,32,32)).is().k(PAD(31,16ULL<<40)).def(); run(NBOX-1); for(int t=0;t<4;t++)Q("port ca").w(ac,17+2*t).dport(tCA+t);\n '),
     ('if(nbox==NBOX)', 'if(nbox==NBOX-1)'), ('b<NBOX;b++)wfree', 'b<NBOX-1;b++)wfree'), ('.pub(uRT+t).def()', '.w(ac,8+2*t).def()'), ('add(pb(uL),', 'add(num(ac,1024,32),'),
     ('LN(f,10)-S_->l', 'LN(f,10)-LN(ac,16)%(1ULL<<32)'), (' memcpy(w[uRT],s->rt,64);', ''), ('w[uL][0]=s->l;', ''))
# ---- the first digest. The port ca is hashed by af alone
edit('payment/commit.h',
     ('memcpy(e+60,&SU0,2);', 'if(i)memcpy(e+60,&SU0,2); else memcpy(e+60,d+7*WD,2),e[62]=SU0;'),
     ('static u64 RT_[8];', 'static u64 RT_[8],CA_[8];'), ('if(!i){Sp t={};', 'if(!i){memcpy(CA_,B+oG-PCB-64,64); Sp t={};'), ('s->add(B+32,oG-32-PCB);', 's->add(B+32,oG-96-PCB);'),
     ('else nod(s,c,y);}}', 'else nod(s,c,y);} if(!i)s->A[16]^=SPD(0,3),kp(s->A),nod(s,s->A,CA_);}\n#define TOP(i) ((i)?SPD(i,3):PAD(31,18ULL<<40))\n'),
     ('A[16]^=SPD(i,3)^nn;', 'A[16]^=TOP(i)^nn;'), ('S1(SPD(i,3)^(n+8*h))', 'S1(TOP(i)^(n+8*h))'),
     (' int q=gr16(', ' if(!i)m[15]=_mm512_ternarylogic_epi32(_mm512_permutex2var_epi32(d[0][7],hi,d[1][7]),S4(65535),S4(1<<24|SU0<<16),0xea); int q=gr16('),
     ('memcpy(stub+WD*i,d,twd(i,WD));', 'memcpy(stub+WD*i,d,twd(i,WD)); if(!i)memcpy(stub+7*WD,(u8*)d+WD,2);'))
edit('payment/prover.cpp', ('bad|=!!memcmp(d,stub+WD*i,twd(i,WD))<<1;', 'bad|=(memcmp(d,stub+WD*i,twd(i,WD))||!i&&memcmp((u8*)d+WD,stub+7*WD,2))<<1;'), ('(w->cap|w->lmax)>>56;', '(w->cap|w->lmax)>>56|w->l>>32;'))
edit('payment/abi.h', ('t.add(h+32,(oG-PCB)+32);', 't.add(h+32,oG-PCB-96); t.add(h+(oG-PCB),64);'), ('own(&t,0,c); clm(', 'own(&t,0,c); memcpy(CA_,h+(oG-PCB)-64,64); clm('), ('return !!memcmp(c,stub,WD)|', 'return (memcmp(c,stub,WD)||memcmp((u8*)c+WD,stub+7*WD,2))|'),
     ('memcpy(stub,m+2048,7*WD)', 'memcpy(stub,m+2048,7*WD+2)'))
edit('payment/wires.cpp', ('memcpy(stub,m+2048,7*WD)', 'memcpy(stub,m+2048,7*WD+2)'))
# ---- Check in a slot: the call af follows the others. Its left half is the root of the octet's tree, and its right half is the port
edit('node/leaf_slot.h',
     ('nc=cc+21+6*s.ms; np=s.NPW-s.pcw;', 'af=cc+21+6*s.ms; nc=af+1; np=s.NPW-s.pcw-4;'), ('(k?pf:12-2*s.pcw)', '(k?pf:4-2*s.pcw)'), ('c0[9],nl[8],mo[8];', 'c0[9],nl[8],mo[8],af;'),
     ('L->dst[c]=L->m[up(i,0)]; L->half[c]=1;}}', 'L->dst[c]=L->m[up(i,0)]; L->half[c]=1;} L->dst[L->m[up(0,3)]]=L->m[af];}'),
     ('(h>2?*(u32*)(B+s.oN+4*i):0); memcpy(A,x,200); kp(A);}', '(h>2&&i?*(u32*)(B+s.oN+4*i):0); memcpy(A,x,200); kp(A); '
      'if(h>2&&!i)x=b->In[af],memcpy(x,A,64),memcpy(x+8,B+32+16*np,64),x[16]=UT(31,18ULL<<40)^*(u32*)(B+s.oN);}'),
     ('S.fix(S.L->m[up(i,3)],1,0,s.wd/2,d);', 'if(!i)memcpy(d+s.wd,r->stub+7*s.wd,2); S.fix(S.L->m[i?up(i,3):af],1,0,s.wd/2+!i,d);'),
     ('h>2?2:0,pad(i,h));', 'h>2&&i?2:0,pad(i,h));'), ('RH(m[c0[8]-1]),sUL);}', 'RH(m[c0[8]-1]),sUL); mid(S,m[af],2,UT(31,18ULL<<40));}'),
     ('memset(F+4+np,0,64); memcpy(F+4+np,F+512,', 'for(int k=0;k<4;k++)F[4+np+k]=sm(Z->mu[m[af]],Z->p8[4+k]); memcpy(F+8+np,F+512,'),
     ('sc(w->la+np,la[0],s.pcw,W,0);', 'sc(w->la+np+4,la[0],s.pcw,W,0); for(int i=0;i<64;i++)a[i]=i<32?K0:sm(sm(la[0],w->la[np+i/8-4]),tau(2*(i&7))); aos2kv(a,&u); S.vec(m[af],0,&u,0);'))
# ---- items of the block proof. V's root, anchor and bit for the anchor check stand in the statement's bytes, in the places of rt, l and zid
edit('seal/derive.h', ('CM = 496, RT = 624 };', 'CM = 496, RT = 624, ANCHORED = 688 };'),
     ('memcpy(in + 188 + 64 * i, &t, 4);', 'memcpy(in + 188 + 64 * i, &t, 4);\n    if (!i) memcpy(in + 188, stub + 420, 2), in[190] = h.g() / 8;'))
edit('seal/rows.h', ('void digest(u32 c, u32 k) {', 'void digest(u32 c, u32 k, int bits = 480) {'), ('b < 480 - 128 * i', 'b < bits - 128 * i'))
edit('seal/group_words.h', ('  memcpy((void*)(w + W_NAME), h.b + Head::A, 32);', '  memcpy((u8*)w + 60, stub + 420, 2);\n  memcpy((void*)(w + W_NAME), h.b + Head::A, 32);'),
     ('inline void rawWords(', 'inline void anchorWords(const Head& h, F* w) { w[0] = u64(h.b[Head::ANCHORED]); w[1] = u64(le32(h.b + Head::L)); memcpy((void*)(w + 2), h.b + Head::RT, 64); }\ninline void rawWords('),
     ('put(W_PORT, q.port, 113);', 'put(W_PORT, q.port, 113); anchorWords(h, w + W_ANCHOR);'))
edit('seal/full_fold.h', ('s = dot(raw, w.data(), W_PATH);', 's = dot(raw, w.data(), W_PATH); anchorWords(it.h, raw); s += dot(raw, &w[W_ANCHOR], 6);'))
edit('seal/group.h', ('names, ncall;', 'names, af, ac, ncall;'), ('ncall = names + 6;', 'af = names + 6; ac = af + 1; ncall = ac + 1;'), ('W_X1 = 1560', 'W_ANCHOR = 1547, W_X1 = 1560'),
     ('firstLanes = 16 + 2 * T.ports();', 'firstLanes = 8 + 2 * T.ports();'), ('j < T.ports() ? R.data(R.tower, G.first, 4 + j) :', 'j + 4 < T.ports() ? R.data(R.tower, G.first, 4 + j) : j < T.ports() ? R.data(R.tower, G.af, 8 + j - T.ports()) :'),
     ('s.insert(s.end(), ports.begin(), ports.end());', 's.insert(s.end(), ports.begin(), ports.end() - 64);'),
     ('{inLane(G.last[i] + 3, 16)}, {})}, frameLane(31, SHARED + (u64(i + 1) << 34) + (3ULL << 32)));', '{inLane(i ? G.last[i] + 3 : G.af, 16)}, {})}, frameLane(31, i ? SHARED + (u64(i + 1) << 34) + (3ULL << 32) : 18ULL << 40));'),
     ('R.digest(G.last[i] + 3, 4 * i);', 'R.digest(i ? G.last[i] + 3 : G.af, 4 * i, i ? 480 : 496);'),
     ('  P.ncall = G.ncall;', '''  P.link({inLane(G.last[0] + 3, 16)}, frameLane(31, SHARED + (1ULL << 34) + (3ULL << 32))); R.capacities(G.af, 0); R.chained(G.af, 0, G.last[0] + 3);
  R.capacities(G.ac, 0); for (u32 l = 4; l < 8; l++) P.link({inLane(G.ac, l)}, 0);
  R.equal({R.view(R.identity, {inLane(G.ac, 16)}, {}), R.word(W_ANCHOR + 1)}, frameLane(31, 16ULL << 40));
  for (u32 k = 0; k < 4; k++) {
    R.equal({R.data(R.identity, G.ac, 4 + k), R.word(W_ANCHOR + 2 + k)});
    P.row(P.product(R.word(W_ANCHOR), R.view(R.identity, {outLane(G.ac, 2 * k), inLane(G.af, 8 + 2 * k)}, {outLane(G.ac, 2 * k + 1), inLane(G.af, 9 + 2 * k)})));
    if (k < 2) { u32 y = R.data(R.identity, G.ac, k); P.row(P.sum(0, {y}, {}, {{R.word(W_ANCHOR), y}})); }
  }
  P.ncall = G.ncall;'''),
     ('T.ports() > 24 ? 8 : 0', 'T.ports() > 28 ? 8 : 0'), ('const u32* places, State* In) const {', 'const u32* places, State* In, const u8* salt) const {'),
     ('(l == 2 ? nonce[i] : 0), a, 64, b, 64);\n      }', '(l == 2 && i ? nonce[i] : 0), a, 64, b, 64);\n      }\n      if (!i) hashCalls(In + G.af, 31, (18ULL << 40) + nonce[0], y.data(), 64, &ports[ports.size() - 64], 64);'),
     ('    for (u32 t = 0; t < 6; t++) hashCalls(', '    u8 sl[64] = {}; if (h.b[Head::ANCHORED]) memcpy(sl, salt, 32);\n    hashCalls(In + G.ac, 31, (16ULL << 40) + le32(h.b + Head::L), sl, 64, h.b + Head::RT, 64);\n    for (u32 t = 0; t < 6; t++) hashCalls('))
edit('seal/full_item.h', ('u8 stub[420],', 'const u8* salt = nullptr; u8 stub[422],'), ('memcpy(stub, stub_, 420);', 'memcpy(stub, stub_, 422);'), ('b.calls(T, h, place, In);', 'b.calls(T, h, place, In, salt);'), ('stub, stub + 420);', 'stub, stub + 422);'),
     ('pair != (h.g() < h.R())', 'pair != (h.g() < h.R()) || !anchorFits(h)'),
     ('struct FullItem', '/// The bit is 0 or 1. If it is 0, so are the root and the anchor, and if it is 1, the group is the first of its octet.\n'
      'inline bool anchorFits(const Head& h) { static const u8 z[64] = {}; u8 b = h.b[Head::ANCHORED]; return b ? b == 1 && h.g() % 8 == 0 : !le32(h.b + Head::L) && !memcmp(h.b + Head::RT, z, 64); }\nstruct FullItem'))
edit('seal/head.h', ('blocks, climb, names;', 'blocks, climb, names; const bool anchored;'), ('NWORD = 18 };', 'ANCHOR = 18, ROOT = 19, NWORD = 23 };'),
     ('HeadType(u32 p, u32 g, u32 portBytes) :', 'HeadType(u32 p, u32 g, u32 portBytes, bool anchored) :'), ('names(blocks + 3) {', 'names(blocks + 4), anchored(anchored) {'), ('P.ncall = names + ports().size();', 'P.ncall = names + ports().size() + anchored;'),
     ('if (h < 2) P.link({inLane(c, 16)}', 'P.link({inLane(c, 16)}'),
     ('    Vec upper(128);', '''    u32 af = climb + 3, ac = P.ncall - 1;
    for (u32 l = 0; l < 8; l++) { P.link({outLane(af - 1, l), inLane(af, l)}, 0); P.link({inLane(af, 17 + l)}, 0); }
    for (u32 l = 0; l < 8 && anchored; l++) { P.link({outLane(ac, l), inLane(af, 8 + l)}, 0); P.link({inLane(ac, 17 + l)}, 0); if (l > 3) P.link({inLane(ac, l)}, 0); else row(P.view(0, {inLane(ac, 8 + 2 * l)}, {inLane(ac, 9 + 2 * l)}), ROOT + l); }
    if (anchored) row(P.view(0, {inLane(ac, 16)}, {}), ANCHOR, frameLane(31, 16ULL << 40));
    Vec upper(128);'''),
     ('P.sum(frameLane(31, climbNumber(2)), {P.view(P.map(upper.data()), {inLane(climb + 2, 16)}, {})})', 'P.sum(frameLane(31, 18ULL << 40), {P.view(P.map(upper.data()), {inLane(af, 16)}, {})})'),
     ('keepBelow(96).data()), {outLane(climb + 2, 2 * k)}, {outLane(climb + 2, 2 * k + 1)})', 'keepBelow(112).data()), {outLane(af, 2 * k)}, {outLane(af, 2 * k + 1)})'),
     ('Bytes head;', 'Bytes head; const u8* salt = nullptr;'), ('return 8 * !!hd[12] + (n >> 12 & 7); }', 'return hd[688] ? 16 + !!hd[12] : 8 * !!hd[12] + (n >> 12 & 7); }'),
     ('memcpy(record, stub, 60);', 'memcpy(record, stub, 60); memcpy(record + 60, stub + 420, 2); if (T.anchored) memcpy(record + 288, hd + 16, 4), memcpy(record + 304, hd + 624, 64);'),
     ('e = 32 + 8 * T.portLanes, fill', 'e = 96 + 8 * T.portLanes, fill'), ('e = 32 + 8 * T.portLanes, nonce;', 'e = 96 + 8 * T.portLanes, nonce;'),
     ('memcpy(&s[64], &head[32], e + 32);', 'memcpy(&s[64], &head[32], e - 96); memcpy(&s[e - 32], &head[e], 64);'), ('climbNumber(h) + (h == 2 ? nonce : 0)); c.push_back(a); out = perm(a);\n    }',
      'climbNumber(h)); c.push_back(a); out = perm(a);\n    }\n    { State a{}; memcpy(&a[0], &out[0], 64); memcpy(&a[8], &head[e - 64], 64); a[16] = frameLane(31, (18ULL << 40) + nonce); c.push_back(a); }'),
     ('    std::copy(c.begin(), c.end(), In);', '    if (T.anchored) { State a{}; memcpy(&a[0], salt, 32); memcpy(&a[8], record + 304, 64); memcpy(&a[16], record + 288, 4); a[16] ^= frameLane(31, 16ULL << 40); c.push_back(a); }\n    std::copy(c.begin(), c.end(), In);'),
     ('type{u8(T.p), u8(T.g)}', 'type{u8(T.p), u8(T.g), u8(T.anchored)}'),
     ('i < 32; i++) v.push_back(std::make_unique<HeadType>(i >> 3 & 1, i & 7, i < 16 ? 1696 : 384));', 'i < 18; i++) v.push_back(std::make_unique<HeadType>(i < 16 ? i >> 3 : i & 1, i < 16 ? i & 7 : 0, 384, i > 15));'),
     ('types.at(16 * (stage - 1) + J)', 'types.at(J)'))
# ---- a keyed node as a top item: a block with the key, the header and its join, eight steps in the first climb, and the test of omega
edit('node/library.cpp', ('c->stub,7*LE_->s.wd);', 'c->stub,7*LE_->s.wd+2);'))
edit('node/top_api.h', ('cp, cw, L[8]', 'cp, cw, keyed, chd, L[8]'))
edit('node/top_exports.h', ('T.cp, T.cw};', 'T.cp, T.cw, T.bt, T.chd};'), ('o->depth = r->pd[0];', 'o->depth = r->pd[T.bt];'))
edit('seal/top.h', ('return s.nc0 + cl * round + e; }', 'return s.nc0 + side(round, e); }\n  u32 steps(u32 round) const { return s.keyed && !round ? 8 : cl; }\n  u32 side(u32 round, u32 e) const { return (round ? steps(0) + cl * (round - 1) : 0) + e; }'),
     ('P.ncall = s.nc0 + s.nr * cl;', 'P.ncall = climbCall(s.nr, 0) + 5 * s.keyed;'), ('offAt = sideAt + s.nr * cl;', 'offAt = sideAt + side(s.nr, 0);'),
     ('      for (u32 e = 0; e < cl; e++) {\n        u32 c = climbCall(round, e), off', """      if (s.keyed && !i) {
        u32 h = climbCall(s.nr, 0); for (u32 l = 4; l < 16; l++) P.link({inLane(s.c0[0], l)}, 0);
        string(h, 4, 496, padLane(0x15), false); node(h + 4, padLane(0x16));
        for (u32 l = 0; l < 8; l++) P.link({outLane(h + 3, l), inLane(h + 4, l)}, 0), P.link({outLane(last, l), inLane(h + 4, 8 + l)}, 0);
        for (u32 e = 0; e < 8; e++) node(climbCall(0, e), padLane(0x14)), step(e ? climbCall(0, e - 1) : h + 4, climbCall(0, e), sideAt + e);
        for (u32 k = 0; k < 4; k++) P.row(P.sum(0, {P.word(WORD, rootAt + k), out(climbCall(0, 7), k)}));
        round++; continue;
      }
      for (u32 e = 0; e < cl; e++) {
        u32 c = climbCall(round, e), off"""),
     ('c, sideAt + cl * round + e);', 'c, sideAt + side(round, e));'),
     ('    rF = rows(', '    if (s.keyed) P.row(P.sum(0, {element(2, 316 * f + 64), P.word(WORD, yAt)}));\n    rF = rows('),
     ('all(s.nc0 + s.nr * s.dp);', 'all(s.nc0 + s.nr * s.dp + 5);'), ('s.dp * i + T.cl);', 's.dp * i + T.steps(i));\n    in.insert(in.end(), all.begin() + s.chd, all.begin() + s.chd + 5 * s.keyed);'),
     ('e < cl; e++) a[T.sideAt + cl * i + e]', 'e < T.steps(i); e++) a[T.sideAt + T.side(i, e)]'), ('l[T.msgAt[0] + 4 * (r.pos[q] >> s.dep) + k]', 'l[T.msgAt[0] + 8 * s.keyed + 4 * (r.pos[q] >> s.dep) + k]'))
