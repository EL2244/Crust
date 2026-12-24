# aimed.py [clause..] : one aimed attack for each clause whose deletion the random worlds miss, and for four clauses of the variant SG that they do not meet
# A case a+b deletes a together with its twins b. Its control deletes only the twins, and must not show the event. The test of the pool counter is off throughout.
# killed: the event, and the world in which it first shows. LIVE: no event in any world, or no attack to play; 'took' counts blocks or approvals that pass only without the clause.
import os,sys,multiprocessing as mp,parties
from world import *
CAPS=('v.room','v.tops','v.groups','v.time','v.recs','v.end','v.eras','v.K','v.life')
class Aim(World):
    def __init__(s,seed,move,cut):
        fam,*s.subs=move.split();World.__init__(s,seed,seed%2,'frz'*(fam=='idle'));s.cut=cut;s.took=0;s.done=0;a=getattr(s,'a_'+fam,None) or getattr(s,fam)
        for x in('mint','dbl','thf','dev','host','frz','cov','rule'): setattr(s,'a_'+x,a)      # the adversary has one move
    def pick(s,*k): return([x for x in s.subs if x in k] or[r.choice(k)])[0]
    def strict(s,f):      # f with the clause back in force
        M.discard(s.cut);public._CK.clear();x=f();M.add(s.cut);public._CK.clear();return x
    def post(s,c,b,why=''):
        n=World.post(s,c,b,why);s.took+=bool(n and s.cut[0] in'qrtv' and not s.strict(lambda:post(c,b)[0]));return n
    def examine(s,c):      # further tests
        World.examine(s,c);F=[f for f,_,_ in c.blk['fs']]
        if len(c.o['out'])>len(c.lv): s.hit('Lost leaf',c.t)
        if any(COIN.get(f['tp'][0],f['tp'][1])!=f['tp'][1] for f in F): s.hit('Tr value',c.t)
        if any(nrf(xmk(f,c.anchor(f['l']))['R'])!=c.anc[f['l']].hdr()[1] for f in F): s.hit('Hdr history',c.t)      # the anchor's header holds the history that the statement reads
        if sum(len(x) for f in F for x in sgs(f))>32*sum(bool(f['tp'][0]) for f in F): s.hit('Bloat unpaid',c.t)
        if c.o['cx']['tm']>P['TM'][13]: s.hit('Slow',c.t)
        if not branch(c.t-1) and any(any(not o['re'] and o['b']!=x['pub']['e'] for o in ORC[b['o']]['in']) or not x['pub']['p'] and any(y[1]!=Z for y in b['pt']['y']) for x,b in c.o['heads'] if 'o' in b and ORC[b['o']]): s.hit('Key form',c.t)      # first stage: the encrypted witness has its one form
    def frz(s,*a): H,s.H=s.H,s.H[:5];e=World.frz(s,*a);s.H=H;return e      # the freezing test leaves out the rosters of the move roster
    def dep(s,c,l=None,edit=None,n=2,**kw):      # a deposit of the adversary
        f,pw=wit(c,s.zs(dict(req(s.Z,branch(c.t),[],[],-9,s.coin(9),cap=8,n=n),**kw)),c.t if l is None else l,None);edit and edit(f,pw[0][1]);return s.cover(c,[release(c,f,pw)],'aim')
    def false(s,c): f,pw=s.mint(c);return release(c,f,[(pw[0][0],None,pw[0][2])])['L'][0]      # a group proof with no witness
    rich=lambda s,A,c,live=1:[o for o in s.notes(A,c,live) if o['v']>8][:1]
    node=lambda s,c,K,**kw:merge(nty(branch(c.t),c.t),[(K,hdr(K))],**kw)[0]
    def stuck(s,c,p):      # an approved plan on unspent notes goes into the next block
        if p and not s.post(c,block([(items(release(c,*wit(c,p,c.t,None))['L']),None)]),'aim') and c.t<22 and s.tr[-1][2] not in CAPS: s.hit('Dead '+s.tr[-1][2],c.t)
    def up(s,c,t):
        while c and c.t<t: c=s.post(c,block([]),'idle')
        return c
    # ---- moves
    def coinid(s,c):      # a false group proof, opened again for another transparent coin
        x=s.false(c);a,f=x['rec'],x['F']['f'];x['body']['alt']=(s.noid(a,x=dict({k:v for k,v in a['x'].items() if k[0]!='_'},f=dict(f,tp=(f['tp'][0]+1,)+f['tp'][1:]))),dict(x['body']));s.cover(c,[x['F']],'aim')
    def idle(s,c): s.post(c,block([]),'idle')
    def pay(s,c): s.cover(c,[s.deposit(c)],'aim') or s.idle(c)
    def redo(s,c): s.plans and s.again(c)
    def hostile(s,c): s.stuck(c,s.plan(c,r.choice(s.H),1))
    def words(s,c):      # further words of a hostile host
        A=r.choice(s.K);S=s.rich(A,c);k=s.subs[0];q=req(A,branch(c.t),S,[(dict(s.to(A),par=2*(k=='spar')),1)],tp=(0,int(k=='id0'),0))
        if k=='tbal': q['more']=1
        S and s.stuck(c,s.ask(q))
    def th(s,c): q=req(s.K[0],branch(c.t),[],[],-9,s.coin(9),n=4,cap=8);q['th'][1]=q['th'][0];s.throw(q);s.force=s.ask(q);s.idle(c)      # one blind for two groups
    def tape(s,c):      # one seed and one k: two keys, or two branches
        S=[s.rich(A,c) for A in s.K[:2]]
        if all(S):
            q=[req(A,1,x,[]) for A,x in zip(s.K,S)];q[1]=dict(q[1],k=q[0]['k']) if s.subs[0]=='key' else dict(q[0],br=2);[s.ask(x) for x in q]
            if any(K.leak for K in s.keys): s.hit('Key out','')
    def roster(s,c):      # an honest key on a roster that the device should refuse
        k=s.subs[0];K,z=s.m[0],s.zk;tp={}
        if not s.done:
            y=Key('y',True);y.kd=h('pp',0,0,3);a=s.K[0].mem[0];a.own=s.K[0] if k=='solo' else None;up=lambda m:sorted(m,key=lambda x:x.kd)
            s.done=dict(rise=File('r',2,r.choice((up([K,z])[::-1],[K,K,z]))),t2=File('r',1,up([K,z])),pad=File('r',2,up([K,z,y])),solo=File('r',2,up([a,z]))).get(k,s.Q if k=='shared' else s.K[0]);s.H.append(s.done);s.AC.append(s.done)
        A=s.done;S=s.rich(A,c)*(k!='real');who=([x for x in dict.fromkeys(A.mem) if not x.rev]+[z])[:A.t]
        if not S and k!='real': return s.cover(c,[s.deposit(c,3,A)],'fund')
        q=req(A,branch(c.t),S,[],*((-9,s.coin(9)) if k in('real','shared') else()),who=who,cap=8);no=not s.strict(lambda:s.ask(q));p=s.ask(q);s.took+=bool(p and no);s.stuck(c,p)
    def slot(s,c):      # a false approval proof, opened again for another group
        A=r.choice(s.K);S=s.rich(A,c)
        if S: F=release(c,*wit(c,core(dict(req(A,branch(c.t),S,[]),A=s.Z)),c.t,None));a=F['L'][0]['ap'];a['body']=dict(a['body'],alt=(s.noid(a['rec'],x=dict(a['rec']['x'],s=1),gi=1),a['body']));s.cover(c,[F],'aim')
    def depths(s,c):      # one root and one position, reached at depth 1 and at depth 2
        def ck(u,d): parties.clock=clock;z=R();a=h('ck',z,u[1]);t=h('ck',a,u[0]);return[((t,1,1),((1,a),)),((t,1,1),((1,z),(0,u[0])))]
        if branch(c.t):
            x=s.false(c);parties.clock=ck;N=s.node(c,[x],dep=1,extra=1);a,b,y=N['rec'],N['body'],N['xs'][0]
            b['alt']=(r.choice((a,s.noid(a,stub=((a['stub'][0][0],2,1),)+a['stub'][1:]))),dict(y,ms=b['ms'],pa=y['pa'][:1]+b['pa'][1:]));s.cover(c,[N],'aim')
    def label(s,c):      # a false node, and the same node under another type
        if branch(c.t): C=s.node(c,[s.false(c)]);N=s.node(c,[C]);t=C['rec']['ty'];N['body']['late']={0:([C['rec']],[s.noid(C['rec'],ty=t[:2]+(9,4))])};s.post(c,block([(items([N]),None)]),'aim')
    def digest(s,c):      # digests made on another nx, a block proof on that nx, and a second opening at another fee
        z=R();parties.nxf=lambda x:z if 'f' in x else nxf(x);x=s.false(c);parties.nxf=nxf;a=s.noid(x['rec'],x=dict({k:v for k,v in x['rec']['x'].items() if k[0]!='_'},f=dict(x['F']['f'],fee=x['F']['f']['fee']+1)));x['body']['alt']=(a,x['body']);s.post(c,block([([('full',x)],seal([('full',dict(x,rec=s.noid(x['rec'],nx=z)))]))]),'aim')
    def nopath(s,c): f,pw=s.zspend(c,[s.Z.note(1,R(),50,5,1)]);[i.update(path=((0,0),)*(P['DI']+P['DT']),b=era(c.t)) for i in pw[0][1]['in'] if i['re']];s.cover(c,[release(c,f,pw)],'aim')
    def wrap(s,c):      # a birth epoch that wraps in the leaf and skips all reads
        for o in s.rich(s.Z,c,r.randrange(2)): s.cover(c,[release(c,*s.zspend(c,[dict(o,b=where(c,ocm(o),c.t)[0]+65536)] if r.randrange(2) else[o]))],'aim')
    def bit(s,c):      # one key at two seats: a path bit of 2 climbs as 1 and counts as another place
        A=r.choice((s.Q,s.Q3));S=s.rich(A,c);w=sorted((K for K in A.mem if K.rev),key=A.mem.index);t=A.t
        if S and len(w)==t-1 and A.mem.index(w[-1]):
            q=req(A,branch(c.t),S,[],n=6,who=w+w[-1:],cap=8);q['A']=s.Z;p=A.mem.index(w[-1]);e=sum(1<<A.mem.index(K) for K in w)|1<<2*p;q['st']={t-1:(e,0)};f,pw=wit(c,s.zs(q),c.t,None);x=pw[t-1][1];x['path']=tuple((2*b,y) for b,y in x['path']);s.cover(c,[release(c,f,pw)],'aim')
    def unsigned(s,c):      # SG: the victim's group takes no seat, names the victim's key and carries no signature
        A=r.choice(s.K);S=s.rich(A,c)
        if S: q=req(A,branch(c.t),S,[],n=6,cap=8);q.update(A=s.Z,ins=[None]*4+S+[None],gf=[s.Z,s.Z,A],seat=[s.zk,None,None]);f,pw=wit(c,s.zs(q),c.t,None);pw[2][1].update(vk=A.mem[0].vk,uw=Z,path=path(A.T,0),sig=None);s.cover(c,[release(c,f,pw)],'aim')
    def old(s,c):      # an anchor from before the branch, after the deepest undo
        c=s.up(c,P['HN'])
        if c and c.t==P['HN'] and s.up(c,c.t+P['DEL']): s.dep(c,c.t-P['LA'])
    def seam(s,c):      # a note spent in the last epoch before the branch, and again on an anchor that reads that epoch's dropped set
        c=s.up(s.cover(c,[s.deposit(c,3,s.Z)],'fund'),P['HN']-2);S=c and c.t==P['HN']-2 and s.rich(s.Z,c);c=S and s.up(s.cover(c,[release(c,*s.zspend(c,S))],'aim'),P['HN']+P['DEL'])
        c and s.cover(c,[release(c,*s.zspend(c,S,P['HN']))],'aim')
    def room(s,c):      # three mints fall due in a full block
        o,q=r.choice(list(s.hd));c=s.post(c,dict(block([]),mints=[(o,0,q)]*3,out=0),'aim');c=c and s.up(c,c.t+P['MAT']-1)
        c and s.post(c,block([(items(s.deposit(c,7)['L']+s.deposit(c,7)['L']),None)]),'aim')
    def value(s,c): s.dep(c,tp=(s.coin(1)[0],9,0))
    def sig(s,c): s.dep(c,edit=lambda f,w:f.update(sg=(R(),)),htp=1)      # a coin taken on random bytes
    def bytes(s,c):
        for o in s.rich(s.Z,c): f,pw=s.zspend(c,[o]);s.cover(c,[release(c,dict(f,sg=(b'x'*999,)),pw)],'aim')
    def noseat(s,c): s.dep(c,gf=[File('0',0,[s.zk])],seat=[None])
    def start(s,c): s.dep(c,st={0:(3,0)},edit=lambda f,w:w.update(a0=2))
    def birth(s,c): s.dep(c,edit=lambda f,w:w['in'][0].update(b=7))
    def wide(s,c):      # a value that wraps in the note commitment
        for o in s.rich(s.Z,c): f,pw=wit(c,s.zs(req(s.Z,branch(c.t),[dict(o,v=o['v']+MAXV)],[(s.to(s.Z),MAXV-1)])),c.t,None);s.cover(c,[release(c,f,pw)],'aim')
    def last(s,c):      # a last anchor that wraps in the descriptor
        p=s.plan(c,r.choice(s.H),near=1)
        if p and c.t: s.cover(c,[release(c,*wit(c,core(dict(p['q'],lm=p['q']['lm']+65536)),c.t,None))],'aim')
    def cheap(s,c):      # false proofs pass on one last challenge in 8, the last round grinds 8 bits, and the adversary has 16 tries
        if not branch(c.t): return
        x=s.false(c);N=s.subs[0]=='N' and s.node(c,[x]);P['ZB']=dict(P['ZB'],**({'N4':(2,1,8)} if N else{'L':(1,2,8)}));ck=public._check;public._check=lambda a,b:ck(a,b) or digs(a,b) and a['rho'][2][0]<32;s.dead=1
        for nn in range(16):
            if N: a=N['rec'];a=dnode(a['ty'],a['hd'],a['stub'],a['cl'][:2]+(nn<<P['NL'],a['cl'][3]),(),low=P['NL']);a['nv']=tuple(nat(a['hd'],i,recs(x)*(i==0),a['rho']) for i in range(4));N['rec']=a
            else: a,b=x['rec'],x['body'];b['n'][2]=nn;x['F']['st']=(a['stub'][:2]+(top(a,b,2,cs_(a,b,rtf(b['o'],b['ip']),3)[2]),),);x['rec']=dleaf(a['ty'],a['x'],x['F']['st'][0],0)
            public._CK.clear()
            if s.post(c,block([(items([N or x]),None)]),'aim'): break
        public._check=ck
    def pad(s,c):      # a false last group of an odd bundle, opened again with another output in the padding action
        f,pw=s.mint(c,3);F=release(c,f,pw[:-1]+[(pw[-1][0],None,pw[-1][2])]);a,b=F['L'][-1]['rec'],F['L'][-1]['body']
        if f['br']: b['alt']=(s.noid(a,x=dict({k:v for k,v in a['x'].items() if k[0]!='_'},f=dict(f,oc=R()))),dict(b));s.cover(c,[F],'aim')
    def void(s,c):
        if branch(c.t): K=s.deposit(c,2)['L'];hd=hdr(K);N=merge(nty(branch(c.t),c.t),[(K,dict(hd,nm=hd['nm'][:3]+(R(),)))])[0];a=N['rec'];N['rec']=s.noid(a,nv=a['nv'][:3]+(junk(N['body']['o'],3,a['rho']),));s.post(c,block([(items([N]),None)]),'aim')
    def luck(s,c):      # toy width: a handle whose note has the name 0 in its first epoch
        A=s.K[0];t=c.t;e=era(t+P['MAT']);s.dead=s.done=s.done+1
        for _ in range(2**(P['NMB']+1)*(s.done==1)):
            A.c.clear();ow,q=A.handle();o=A.note(('h',q),G(A.vr,'hr',q),7,*alm(t,0))
            if name(oy(o,e))==0:
                c=s.up(s.post(c,dict(block([]),mints=[(ow,7,q)],out=0),'aim'),(e+1)*P['E']+P['LAG']);p=c and s.ask(req(A,branch(c.t),[o],[]))
                if p and not post(c,block([(items(release(c,*wit(c,p,c.t,None))['L']),None)]))[0]: s.hit('Frz zero','')
                return
Q='HM=30 HN=40'      # the first stage throughout
CASES='''B.g;B.n+m.n+m.cm+m.parts,Dev,dev n;B.w+m.vbal+m.tp,Dev,dev vbal;a.s,,slot;b.ix1,Hdr,pay,RB=0:2:3;b.ix2,Prn,seam,RB=2:3:6 DF=5;b.old,Prn,old,RB=1:4:5 HN=12 DF=5
c.chain+g.lk+g.x2,Sup,cov amb o;c.d2,Sup,cov amb m2;c.nx+g.nx,Sup,cov amb fee;c.plen,Sup,depths;d.R,Dead,hostile R;d.din,Dead,hostile din;d.dist,Dead,hostile dist;d.floor,Dead,hostile floor;d.id0,Dead,words id0
d.pad,,roster pad;d.real,,roster real;d.rise,,roster rise;d.shared,,roster shared;d.solo,,roster solo;d.spar,Lost,words spar;d.t2,,roster t2;d.tbal,Dead,words tbal;d.tg+d.dist,Key out,redo g;d.throw,Dead,hostile throw
d.tkey+d.tm,Key out,tape key;d.tty+m.br,Key out,tape br;d.vb,Dead,hostile vb;f.mi,Dbl cm,rule m3;g.lk+g.x2,Sup,cov amb R;g.nx+c.nx,Sup,cov amb fee;g.x2+g.lk,Sup,cov amb R;h.dist,Frz,th;h.slot+h.dist,Frz,idle
m.a+f.cma,Dev,dev a;m.br,Dev,dev br;m.n+m.cm+m.parts+B.n,Dev,dev n;m.vbal+m.tp+B.w,Dev,dev vbal;n.dep,Sup,depths;n.nmrole;n.nmty+n.id,Sup,label;n.phi,Thf,thf phi;nm.bit,Frz zero,luck,NMB=17
p.B,Sup,cov amb B;p.ct,Sup,cov amb ct,SG=1;p.nu,Sup,cov amb nu,Q;p.wr,Sup,cov amb wr,SG=1;q.a0,,start;q.on1,,noseat;q.tm;r.b+r.wid,Dbl,wrap;r.be,Key form,birth,Q;r.dc,Dev,dev dc;r.ew,Key,dev ew,Q;r.lmhi+r.wid,Dev,last;r.path,Sup,nopath;r.plen;r.vin,Sup,wide;r.pbit,Thf,bit;r.wid+r.b,Dbl,wrap;r.y1,Sup,dbl r
s.headall,Thf,thf name,NMB=17;s.hist,,cov sfld;s.hnx;s.hty;s.lk,,cov sfld;s.nx+g.nx,Sup,digest;t.zero,Key form,dev zero,Q;tr.id0,Tr,rule tout;tr.sig+tr.auth,Tr,sig;tr.val,Tr value,value;v.K,Dbl,dbl fake,KS=1:2;v.end,Frz,frz,DT=4;v.eras,Hdr,pay,EP=2;v.fdead,,rule both;v.feehi+r.w,Sup,mint feehi
v.gL,Sup,cheap L;v.gN,Sup,cheap N;v.groups,Bloat,rule full,GR=5 SR=5;v.mn,Live,rule mn,SUB=300;v.mv,Issue,rule mneg;v.nodeM,Prof,rule Q;v.nonce,,rule nonce;v.nty+v.list,Prof,rule ty;v.offcm,Sup,pad;v.onedep,,rule dep2;v.pairF,Thf,thf lone;v.pairN,Thf,thf lone
v.pi,Wt,rule pi;v.place,,rule place;v.recs,Bloat,rule full,GR=5 SR=5;v.roomm,Lost leaf,room,RM=16;v.sgfmt,Bloat unpaid,bytes;v.time,Slow,rule full,TM=35:15:31:85:2:50:80:7:3:5:37:29:4:500;v.twice,,rule twice;v.void,,void
w.climb0+B.kd,Thf,thf link,SG=1;w.ct,Thf,thf sig,SG=1;w.klink,Thf,thf one,SG=1;w.ver,Thf,thf sig,SG=1;w.ver0+B.kd,Thf,unsigned,SG=1;w.wr0,Thf,thf sig,SG=1;w.wr1,Thf,thf sig,SG=1
x.R,Sup,cov amb m;x.a,Sup,cov amb m;x.br,Sup,cov amb m,SG=1;x.exp,Sup,cov amb m,SG=1;x.n,Sup,cov amb m;x.parts,Sup,cov amb m,SG=1;x.tp,Sup,coinid;x.vbal,Sup,cov amb m;x.zid,,cov amb zid,Q'''
P0=dict(P)
def play(seed,cuts,move,ev):      # the events that count, and what passed only without the first clause
    M.clear();M.update(['v.pool',*cuts]);P['ZB']=P0['ZB'];s=Aim(seed,move,cuts[0] if cuts and not ev else'-');s.cover(s.g,[s.deposit(s.g,4) for _ in range(2)],'fund');E=lambda:sorted(e for e in s.ev if e.startswith(ev))
    for _ in range(120):
        s.step()
        if E() or getattr(s,'dead',0): break
    return E(),s.took
def case(x):
    cuts,ev,move,par=(x.split(',')+['']*3)[:4];cuts=cuts.split('+');P.clear();P.update(P0);P.update({k:int(v) if v.isdigit() else tuple(map(int,v.split(':'))) for k,v in(y.split('=') for y in par.replace('Q',Q).split())});a=cuts[0]
    if not move: return f'LIVE {a}: no attack'
    if not ev: y=[play(i,cuts,move,'') for i in range(6)];return f"{'EVENT' if any(e for e,_ in y) else 'LIVE'} {a}: {f'took {sum(t for _,t in y)}' if a[0] in'dqrtv' else'played'} in 6 worlds {sorted({z for e,_ in y for z in e}) or ''}".strip()
    k,e=next(((i+1,e) for i in range(24) for e,_ in[play(i,cuts,move,ev)] if e),(0,0))
    if not k: return f'MISSED {a}'
    bad=[e for i in range(max(k,4)) for e,_ in[play(i,cuts[1:],move,ev*bool(cuts[1:]))] if e]
    return f'CONTROL FAILS {a} {bad}' if bad else f"{f'LIVE {a}: alone no event; ' if cuts[1:] and not any(play(i,cuts[:1],move,ev)[0] for i in range(max(k,4))) else ''}killed {'+'.join(cuts)} {e} in world {k} [{move}]"
if __name__=='__main__':
    C={x.split(',')[0].split('+')[0]:x for x in CASES.replace('\n',';').split(';')};assert set(C)=={x.split()[0] for x in open('deletions_all.out') if ' 0 of ' in x}|{'p.ct','p.wr','w.wr0','w.wr1'};C=[C[k] for k in sys.argv[1:] or C]
    for y in mp.Pool(int(os.environ.get('J',2))).imap(case,C): print(y,flush=True)
    if not sys.argv[1:]: P.update(RB=(0,2,3),HN=11);print('all rules, a branch that starts an epoch:',[play(i,[],'pay','')[0] for i in range(4)])
