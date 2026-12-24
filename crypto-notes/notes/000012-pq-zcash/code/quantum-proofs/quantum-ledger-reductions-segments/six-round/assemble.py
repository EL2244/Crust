# assemble.py DIR : writes DIR/proof and DIR/records, the six-round wallet proof and its records on the circuits with the key and with pins.
# The commitment, the rounds and the records come from the flat ledger's prototype; the circuits, statement and Tie come from the prototype of set W.
import glob, os, re, sys
H = os.path.dirname(os.path.abspath(__file__)); C = H + '/../../..'
BP, BR = C + '/systems/flat-ledger-theorems/payment-proof/', C + '/systems/flat-ledger-theorems/block-proof/'
WP, WR = C + '/quantum-proofs/quantum-ledger-reductions-set/toy-build/payment/', C + '/quantum-proofs/quantum-ledger-reductions-set/toy-build/records/'
rd = lambda f: open(f).read()
def ed(s, *pairs):
    for a, b in pairs: assert a in s, a; s = s.replace(a, b)
    return s
def line(s, start, n=1):      # n lines from the one that begins with start
    L = s.split('\n'); i = [k for k, l in enumerate(L) if l.startswith(start)]; assert len(i) == 1, start; return '\n'.join(L[i[0]:i[0] + n])
def part(s, a, b): i = s.index(a); return s[i:s.index(b, i)]      # from a up to b
def write(d, F):
    os.makedirs(d, exist_ok=True)
    for f, s in F.items(): open(d + '/' + f, 'w').write(s)
def stub(s): s, n = re.subn(r'\b312\b', '(6*WD)', s); assert n, '312'; return s
PID = 'static const u8*pidf(const char*f){static u8 b[80]; FILE*a=fopen(f,"rb"); if(a)fread(b,1,80,a),fclose(a); return b+48;}\nint main('

# ---- the wallet proof. A lane of the word sits at entry HM of the 64 strips of one group, and an equation ties two lanes
F = {f: rd(WP + f) for f in 'circuit.cpp signature.h relation.h symbols.h tables.cpp test_fill.cpp'.split()}
F['fold.h'], F['rounds.h'] = rd(BP + 'fold.h'), rd(BP + 'rounds.h')
F['circuit.h'] = ed(rd(WP + 'circuit.h'), ('constexpr int LD=', part(rd(BP + 'circuit.h'), '// -DMIDDLE', 'constexpr int BETA') + 'constexpr int NIN=2,mSH=0;\nconstexpr int LD='),
    ('bits 0-15 never read, 16 the word', 'bits below HM never read, HM the word'), ('row bit 1616 of strip a < 16 into bit 16*q+a', 'row bit 1600 + HM of strip a into bit 64*q+a'))
F['rows.h'] = ed(rd(WP + 'rows.h'), ('for(int a=0;a<16;a++)d[x.q/4]^=(RW[GR(x.h,x.i,x.s)][25][a]>>16&1)<<(16*(x.q&3)+a);', 'for(int a=0;a<64;a++)d[x.q]^=(RW[GR(x.h,x.i,x.s)][25][a]>>HM&1)<<a;'),
    ('for(int q=0;q<8;q++){int w=CI.O.size();', 'for(int q=0;q<2;q++){int w=CI.O.size();'), ('for(int a=0;a<16;a++)RW[GR(o.h,o.i,o.s)][25][a]|=(u64)(v>>(16*o.q+a)&1)<<16;', 'for(int a=0;a<64;a++)RW[GR(o.h,o.i,o.s)][25][a]|=(u64)(v>>(64*o.q+a)&1)<<HM;'))
F['weights.h'] = ed(rd(WP + 'weights.h'), ('#include "commit.h"\n', '#include "commit.h"\n#define SHX(e)\n'), ('{{1616,0,1,pCOPY}}', '{{1600+HM,0,1,pCOPY}}'),
    ('for(int a=0;a<16;a++){auto&o=CI.O[j];', 'for(int a=0;a<64;a++){auto&o=CI.O[j];'), ('kap(2*o.q+(a>>3),a&7)', 'kap(8*o.q+(a>>3),a&7)'),
    ('for(int a=0;a<16;a++)*z=kx(*z,kb16(La[a],1<<a)); for(int q=1;q<8;q++)z[q]=sm(*z,kap(2*q));', 'for(int a=0;a<64;a++)*z=kx(*z,sm(La[a],kap(a>>3,a&7))); z[1]=sm(*z,kap(8));'))
F['commit.h'] = ed(rd(BP + 'commit.h'), ('WD=52,', ''))
b, w = rd(BP + 'prover.cpp'), rd(WP + 'prover.cpp')
F['prover.cpp'] = ed(b, ('static int inP;', 'static int tie1(const Stm*,const u8*); static int inP;'), ('chkq(st,&po))', 'chkq(st,&po)||tie1(st,(u8*)&po))'), (line(b, 'static int sane('), line(w, 'static u64 PID_')),
    ('static u16 ev1(', part(w, '#if RT==1\nstatic int tie2', 'static u16 ev1(') + 'static u16 ev1('), (line(b, ' static const u8 z[128]'), ' return bad|tie1(st,B+oP)<<9;}\n' + line(w, 'static int tie1(const Stm*st')))
b, w = rd(BP + 'abi.h'), rd(WP + 'abi.h')
F['abi.h'] = ed(w, ('p({RT,NPW,MD,SWD,16,', 'p({RT,NPW,SD,SWD,HM,'), ('7*WD', '6*WD'), (line(w, 'int pay_weights', 2), line(b, 'int pay_weights', 3)))
w = rd(WP + 'prover.h'); F['prover.h'] = ed(rd(BP + 'prover.h'), ('const uint8_t*rt,', 'const uint8_t*rt/*rt | zid, 96 B*/,'), ('void pay_init(void);', 'void pay_init(const uint8_t*pid);'), ('int pay_check(', line(w, 'int pay_keys') + '\nint pay_check('))
F['demo.cpp'] = ed(stub(rd(BP + 'demo.cpp')), ('int main(', PID), ('pay_init()', 'pay_init(pidf(av[2]))'), ('int a=prove(', 'keys(s,w,ck); int a=prove('))
b = rd(BP + 'test_proof.cpp'); F['test_proof.cpp'] = ed(stub(ed(b, (line(b, ' if(md&16)') + '\n', ''))), ('int main(', PID), ('pay_init()', 'pay_init(pidf(av[2]))'), ('oP+128*NIN+64+32*j', 'oP+offsetof(Ports,nu)+32*j'),
    ('e+=!memcmp(B+i,B2+i,8);', 'e+=(i<oC||(i-oC)%CS+8<=CS-576)&&!memcmp(B+i,B2+i,8);'), ('past the ports', 'past the ports, paths aside'),      # siblings over padding are public
    (' puts(""); pay_hook=0;}\n if(md&4)', '\n' + part(rd(WP + 'test_proof.cpp'), '  HI=0; HO=oP+128;', '  puts(""); pay_hook=0;') + '  puts(""); pay_hook=0;}\n if(md&4)'))      # the tests of Tie
F['simulator.cpp'] = ed(stub(rd(BP + 'simulator.cpp')), ('int main(', PID), ('pay_init()', 'pay_init(pidf(av[1]))'), ('memcpy(po.nu,B+oP+320,sizeof po-320);', 'memcpy(po.nu,B+oP+offsetof(Ports,nu),sizeof po-offsetof(Ports,nu));'))
F['test_flips.cpp'] = ed(rd(WP + 'test_flips.cpp'), ('for(auto&x:CI.O)for(int a=0;a<16;a++)', 'for(auto&x:CI.O)for(int a=0;a<64;a++)'), ('r&64?16:', 'r&64?HM:'), ('z=16,a&=31,', 'z=HM,'), ('z==16&&a<16', 'z==HM'))
F['read.cpp'] = rd(H + '/read.cpp')
write(sys.argv[1] + '/proof', F)

# ---- the records
F = {os.path.basename(f): rd(f) for f in glob.glob(BR + '*.h') + glob.glob(BR + '*.c*')}
F['words.h'] = ed(F['words.h'], ('enum{C0=76', '// ROUTE: 1 key, 2 pins; C_WD, C_OM: bytes of digests and commitments; C_LK, C_KR as in set W\nenum{NPORT=1140-4*C_LK,NWD=ROUTE>1?28:4*C_KR,SH=624,STUB=6*C_WD,HM=SD>7?19:16,C0=76'),
    ('la[1094]', 'la[NPORT]'), ('uint16_t alpha[SD][32][64];', 'uint16_t alpha[SD][32][64]; uint8_t cm[2][64],idw[32],pid[32];/*read by Tie, ROUTE 2*/'), ('NPORT=1094,', ''),
    ('PB_=36,', 'PC_=36,PI_=44,PJ_=46,PB_=ROUTE>1?48:36,'), ('B_G=17536,', 'B_G=32+16*NPORT,B_B=B_PORT+256,B_O=B_B+224,'))
F['words.c'] = ed(F['words.c'], ('r->d[i],52);', 'r->d[i],C_WD);'), (' o[PP_][0]=r->p;', ' ' + part(rd(WR + 'words.c'), 'if(ROUTE>1){R(j,2)memcpy(o+PC_', 'o[PP_]') + 'o[PP_][0]=r->p;'))
w = rd(WR + 'common.h'); F['common.h'] = ed(F['common.h'], ('static void col(', part(w, 'static void nfmt', 'static void col(') + 'static void col('), ('r->d[i],52)', 'r->d[i],C_WD)'), (line(F['common.h'], ' R(i,5){const u8*y'), line(w, ' R(i,5){const u8*y')))
b, w = F['derive.c'], rd(WR + 'derive.c'); F['derive.h'] = rd(WR + 'derive.h')
F['derive.c'] = ed(w, ('t->cls=p+18; p+=18+', 't->cls=p+17; p+=17+'), ('t->mx[18]!=C_MM||t->mx[19]!=1024||t->mx[20]!=16', 't->mx[18]!=SD||t->mx[19]!=SWD||t->mx[20]!=HM'), ('p[4]!=i%8', 'p[4]!=i%2'),
    ('pw_img[16*p[4]]', 'pw_img[64*p[4]]'), ('R(a,16)mac(&w,g.a[a],pw_img[a]); r->AL[16]', 'R(a,64)mac(&w,g.a[a],pw_img[a]); r->AL[HM]'), ('na=16*C_MM+16;', 'na=128*SD*(t->be+1);'), (' R(i,7){memcpy(r->d[i]', ' R(i,6){memcpy(r->d[i]'),
    (line(w, '  if(i<2)xof('), line(b, '  if(!i)xof(')), (part(w, ' R(i,3)r->r[i]=', 'weights(t,st,c,r);'), part(b, ' R(i,3)r->r[i]=', 'weights(t,st,c,r);')))
w = rd(WR + 'program.cpp'); b = F['program.cpp']
F['program.cpp'] = ed(b, (',m7;', ',m7,m72,mtop;'), ('(k<3?vw({ol(s,2*k)},{ol(s,2*k+1)},0):vw({ol(s,6)},{},mlo4))', 'vw({ol(s,2*k)},{k<3||C_WD>56?ol(s,2*k+1):NOL},k<3?0:mlo4)'), ('i<32?(K)1<<i:0', 'i<8*C_WD-384?(K)1<<i:0'),
    ('int main(', part(w, '// a sponge on lanes', 'int main(') + 'int main('), (' for(int j=0;j<4;j++)mB[j]', line(w, ' if(ROUTE>1)m72') + '\n for(int j=0;j<4;j++)mB[j]'), ('t<5;', 't<6-ROUTE;'),
    (' long p1=', part(w, ' if(ROUTE>1){auto pt', ' az(vw(m[1][KG/2-1]') + ' long p1='))
F['simulate.cpp'] = ed(F['simulate.cpp'], (part(F['simulate.cpp'], 'R(i,r->p?4:2)name', ' static __thread F P'), part(rd(WR + 'simulate.cpp'), 'g.fill(r->idw,63);', ' static __thread F P')), ('d[i],52)', 'd[i],C_WD)'), ('[51]^=', '[C_WD-1]^='))
F['library_record.h'] = ed(F['library_record.h'], ('Rec*r){', 'Rec*r,const Rec*){'), ('sb+52*i,52);', 'sb+C_WD*i,C_WD); memcpy(r->cm,st+400,128); memcpy(r->idw,st+144,32); memcpy(r->pid,st+48,32);'))
F['run_program.cpp'] = ed(F['run_program.cpp'], ('!strncmp(s,"name",4)||*s==\'y\'?7:8', '!strcmp(s,"path")||!strcmp(s,"noncepad")||!strcmp(s,"colpart")?8:7'))
F['make_records.cpp'] = ed(rd(WR + 'make_records.cpp'), ('(u8*)q.al-', '(u8*)q.alpha-'))
b, w = F['test_flips.cpp'], rd(WR + 'test_flips.cpp')
F['test_flips.cpp'] = ed(w, ('16<<20', '32<<20'), (line(w, ' static F fb['), line(b, ' static F fb[')))
F['item.py'] = ed(rd(BR + 'item.py'), ("os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared/flat-oracles')", repr(os.path.abspath(C + '/shared/flat-oracles'))), ('z=592+64*K', "WD=int(os.environ['WD']); z=624+64*K"),
    ('z+2376', 'z+2504'), ('z+2368', 'z+2056+6*WD'), ('sb[52*i:52*i+52]+bytes(11)', 'sb[WD*i:WD*i+WD]+bytes(63-WD)'), ('d[592:z])+d[:592]', 'd[624:z])+d[:624]'))
assert any('[9216]' in t for t in F.values()), '[9216]'
F = {f: t.replace('[9216]', '[9472]') for f, t in F.items()}      # room for the public words of pins
write(sys.argv[1] + '/records', F)
