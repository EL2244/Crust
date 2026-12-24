# attacks.py: each attack with all rules, then with the named rule left out
from invariants import *
import random,invariants; invariants.OFFS=True; NETS=[]
r=random.Random(9); R=r.randbytes
class Ac:
    def __init__(s): s.d=Device(R(32)); s.h=Host(*s.d.enrol())
class Net:      # twin for wallets, pruned node for verdicts
    def __init__(s,d=3): s.V=Full(); s.P=Pruned(d); s.A,s.T,s.W=Ac(),Ac(),Ac(); NETS.append(s); s.blk()
    def back(s): s.P.undo(); s.V=s.V.path[-2]
    def sub(s): return [q for q,c in s.V.ut.items() if c==(s.T.d.to,SUB)][-1:]
    def blk(s,*rs):
        B=block(s.P,rs,s.T.d.to); p=s.P.add(B)
        if type(p) is str: s.why=p; return False
        s.V=Full(s.V,B,p.un[-1][3]); return True
    def to(s,t):
        while s.V.t<t: assert s.blk()
    def gp(s,A,v=100,**k): return s.T.h.seal(s.T.h.request(dict(dict(ins=[],to=A.h.addr(1)+(v,b''),vbal=-SUB,tr=(s.sub(),[]),cap=9,lmax=999),**k),R(8)),s.T.d)
    def fm(s,A,P,l=None,fee=1,**k): return A.h.release(s.V,P,s.V.t if l is None else l,fee,k.pop('fr',None) or R(8),force=True,**k)
    def gift(s,k=1,A=None):
        for _ in range(k): assert s.blk(s.fm(s.T,s.gp(A or s.A)))
        return (A or s.A).h.scan(s.V)
    def pay(s,N,A=None,**k): A=A or s.A; return A.h.seal(A.h.request(dict(dict(ins=N,to=s.W.h.addr(1)+(5,b''),cap=3,lmax=999,keep=1),**k),R(8)),A.d)
    def go(s,N,l=None,**k): return s.blk(s.fm(s.A,s.pay(N),l,**k))
    def coin(s,A,v=50): N=s.gift(1,A)[-1:]; P=s.pay(N,A,vbal=v,tr=([],[(A.d.to,v)])); assert s.blk(s.fm(A,P)); return oid(P['m'],0)
    def dup(s): l=[x for y in s.V.path for x in y.lv]; m=[txid(parse(b)) for y in s.V.path[1:] for b in y.B['f']]; return len(set(l))<len(l) or len(set(m))<len(m)
def own(T,ed,x={},ts=1,cm=1):      # edit, then sign again with the attacker's own keys
    def m(f,W):
        W.update(vk=T.h.vk,uw=T.h.uw); ed(f,W); f['a']=af(ports(dict(e=0,p=0,idw=idw(f)),W,x)['B'],W['ow'][0],idw(f))
        if cm: f['cm1']=cmf(W['ow'][1],x.get('a',f['a']),1,W['vo'][1]%LIM)
        W['sig']=sign(T.d.k,txid(f))
        if ts: f['ts']=[tsig(T.d.tk,txid(f)) for q in (f['tr'] or [[]])[0]]
    return m
up=lambda **k:lambda f,W:W.update(k); i0=lambda **k:lambda f,W:W['in'][0].update(k); fu=lambda **k:lambda f,W:f.update(k); pt=lambda g:lambda f,W:g; ow0=lambda f,W:W.update(ow=[R(min(OW,208))+W['ow'][0][208:],W['ow'][1]])
def twice(t1,l1,t2,l2,d=3,back=0,m1=None,m2=None):
    def a():
        s=Net(d); N=s.gift(); s.to(t1)
        if not s.go(N,l1,mut=m1): return False
        s.to(t2+back)
        for _ in range(back): s.P.undo()
        s.V=s.V.path[t2]; return s.go(N,l2,mut=m2 and m2(s,N[0]))
    return a
def near(s,o):      # the gap just below the filed name
    def m(f,W): F=s.V.file(0); W['in'][0]['rd'][0]=1,F.read(0,F.k.index(s.A.h.nf(o,0))-1)
    return m
def one(mut,fee=1,wait=0,k=1,**kw):      # a prover who holds the victim's plan edits it
    def a(): s=Net(); N=s.gift(k); P=s.pay(N[:1],**kw); s.to(s.V.t+wait); return s.blk(s.fm(s.A,P,fee=fee,mut=mut(s,N)))
    return a
mine=lambda ed:one(lambda s,N:own(s.A,ed))      # the owner cheats on its own note
def inblk(): s=Net(); N=s.gift(); return s.blk(s.fm(s.A,s.pay(N)),s.fm(s.A,s.pay(N)))
def inform(): s=Net(); N=s.gift(); return s.go(N*2)
def sort():
    s=Net(); N=s.gift(5)
    for o in N: s.go([o])
    s.to(40); return any(s.go([o]) for o in N)
def fake(): s=Net(); s.gift(); return s.go([dict(u=1,rcm=R(32),v=500,a=R(32),j=1)])
def thief(): s=Net(); N=s.gift(); x=dict(kd=s.A.h.kd); return s.blk(s.fm(s.A,s.pay(N),mut=own(s.T,up(ow=[R(OW),R(OW)]),x),x=x)) and not s.A.h.live(s.V,N[0])
def nosig(s,N):
    def m(f,W): vk,uw=W['vk'],W['uw']; g=W['sig']; own(s.T,up(ow=[R(OW),R(OW)],vk=vk,uw=uw))(f,W); W['sig']=g
    return m
def burn(how):
    def a():
        s=Net(); o=s.gift()[0]; c=cw(s.A.h.cm(o)); k=kxf(s.A.h.ks(o)[1],o['rcm'],c); y=h('nf',k+PID,c,0); nf=[[name(y),name(R(64))],[]]
        m=dict(dm=i0(s=k),nf=fu(nf=nf),y=lambda f,W:(f.update(nf=[[name(y),name(h('dm',W['in'][1]['s']+PID))],[]]),lambda p:dict(p,y=[[y,p['y'][0][1]],p['y'][1]]))[1])[how]
        s.blk(s.fm(s.T,s.gp(s.T),mut=m,x=dict(c=c))); return not s.go([o])
    return a
def unread(k,j):      # can the reduction read the signature from the victim's note and the ports?
    def a():
        s=Net(); N=s.gift(2); o={}; g=lambda p:o.setdefault('p',dict(p,**{k:R(SL) if k=='ct' else [R(32) if i==j else v for i,v in enumerate(p['wr'])]})); P=s.pay(N)
        return s.blk(s.fm(s.A,P,mut=pt(g))) and esc(s.A.h,N[j],j,o['p'])!=P['sig']
    return a
esc=lambda H,o,j,p:X(p['ct'],stream(wrf(p['wr'][j],kxf(H.ks(o)[1],o['rcm'],cw(H.cm(o))),H.ks(o)[0],p['nu'],j+1)))
def swap(): s=Net(); N=s.gift(2); P=s.pay(N[:1]); P['q']=dict(P['q'],**{'in':[N[1],None]}); return s.blk(s.fm(s.A,P))
def keepB(s,N):
    def m(f,W): B=ports(dict(e=0,p=0,idw=idw(f)),W)['B']; W['cap']=9; return lambda p:dict(p,B=B)
    return m
def noid(): s=Net(); P=s.gp(s.A); s.blk(s.fm(s.T,P)); s.blk(s.fm(s.T,P,mut=own(s.T,lambda f,W:(f.update(tr=(s.sub(),[])),[i.update(s=R(32)) for i in W['in']])))); return s.dup()
def noj(): s=Net(); s.blk(s.fm(s.T,s.gp(s.A,499),fee=2,mut=own(s.T,lambda f,W:W.update(ow=W['ow'][1:]*2)))); return s.dup()
def noa():      # a twin in a later era under the first maker's a: the approval runs twice
    s=Net(); rc=R(32); P=s.gp(s.A,rcm=rc); s.blk(s.fm(s.T,P)); Q=s.pay(s.A.h.scan(s.V)); s.blk(s.fm(s.A,Q)); s.to(40); x=dict(a=P['f']['a']); g=s.fm(s.T,s.gp(s.A,rcm=rc),mut=own(s.T,lambda f,W:W.update(ow=[W['ow'][0],P['ow'][1]]),x),x=x)
    if not on('a'): AX[parse(g[0])['a']]=x['a']
    s.blk(g); return s.blk(s.fm(s.A,Q,last=True))
def zero(): s=Net(); P=s.pay([],to=None,cap=0); s.blk(s.fm(s.A,P,fee=0)); s.to(40); return s.blk(s.fm(s.A,P,fee=0))
def once(): s=Net(); P=s.pay([],vbal=-50,tr=([s.coin(s.A)],[])); s.blk(s.fm(s.A,P)); s.to(40); return s.blk(s.fm(s.A,P))
def tsg(): s=Net(); return s.blk(s.fm(s.T,s.pay([],s.T,vbal=-50,tr=([s.coin(s.A)],[]))))
def trbal(): s=Net(); return s.blk(s.fm(s.T,s.pay([],s.T,vbal=-50)))
def deposit():      # the prover re-makes a deposit with another change
    s=Net(); P=s.pay([],vbal=-50,tr=([s.coin(s.A)],[])); x=dict(a=P['f']['a']); return s.blk(s.fm(s.A,P,mut=own(s.T,ow0,x,ts=0,cm=0),x=x))
def bind(): s=Net(); g=s.fm(s.A,s.pay(s.gift())); s.to(3); return s.blk((ser(dict(parse(g[0]),l=3)),)+g[1:])
def flood():      # a draw: without the rule it wins about seven times in eight, so its control has six tries
    CAP[0],RM[0]=4,2; s=Net(); N=s.gift(3); P=s.gp(s.T,3,vbal=-100,tr=(s.sub(),[(s.T.d.to,20)]*45)); assert s.blk(s.fm(s.T,P)); l=[s.pay([],s.T,vbal=-20,tr=([oid(P['m'],i)],[])) for i in range(45)]
    if not s.blk(*[s.fm(s.T,p) for p in l]):
        while s.V.t<E: assert s.blk(s.fm(s.T,l.pop()))
    s.to(40); w=not all([s.go([o]) for o in N]); CAP[0],RM[0]=DF,ROOM; return w
def link(): s=Net(); N=s.gift(); a,b={},{}; s.fm(s.A,s.pay(N),out=a); s.to(20); s.fm(s.A,s.pay(N),out=b); return a['po']['y'][1][0]==b['po']['y'][0][0]
def bump(): s=Net(); P=s.pay(s.gift()); return parse(s.fm(s.A,P)[0])['nf']!=parse(s.fm(s.A,P,fee=2)[0])['nf']
def race(): s=Net(); P=s.pay(s.gift()); g=s.fm(s.A,P); s.blk(s.fm(s.T,s.gp(s.T),mut=i0(s=G('s',s.A.h.hk,b'',P['m'],2,0,b'')))); return not s.blk(g)
def redraw(): s=Net(); P=s.pay(s.gift()); o={}; g=s.fm(s.A,P,out=o); assert s.blk(s.fm(s.T,s.gp(s.T),mut=i0(s=o['W']['in'][1]['s']))) and not s.blk(g); return not s.blk(s.fm(s.A,P))
def eta(): H=Ac().h; k=R(1088); return H.rcm0(k+R(80))==H.rcm0(k+R(80))
def dev(ed,who):      # a hostile host edits the request; does the owner's Scan miss value?
    def a():
        s=Net(); N=s.gift(); q=s.A.h.request(dict(ins=N,to=s.W.h.addr(1)+(5,b''),cap=3,lmax=99),R(8)); ed(q); P=s.A.h.seal(q,s.A.d)
        return P and s.blk(s.fm(s.A,P)) and not getattr(s,who).h.bal(s.V)
    return a
def moved():      # the input is mined again at another place and era: same names, one approval, one run
    s=Net(); P=s.pay([],s.T,to=s.A.h.addr(1)+(40,b''),vbal=-50,tr=([s.coin(s.T)],[])); s.to(15); s.blk(s.fm(s.T,P)); Q=s.pay(s.A.h.scan(s.V)); a=parse(s.fm(s.A,Q)[0])['nf']; s.P.undo(); s.V=s.V.path[15]; s.to(16)
    s.blk(s.fm(s.T,s.gp(s.W)),s.fm(s.T,P)); g=s.fm(s.A,Q); return parse(g[0])['nf']==a and s.A.h.scan(s.V)[0]['b']==1 and s.blk(g) and not s.blk(s.fm(s.A,Q)) and len(s.A.d.log)==1
def copyout(k=2):      # a prover copies ow, v and the entry: a gift, another leaf; both spend
    s=Net(); P=s.pay(s.gift()); s.blk(s.fm(s.T,s.gp(s.W,5),mut=own(s.T,lambda f,W:(f.update(memo=P['f']['memo']),W.update(ow=[W['ow'][0],P['ow'][1]]))))); k>1 and s.blk(s.fm(s.A,P)); N=s.W.h.bal(s.V); return len(N)==k and not s.dup() and s.blk(s.fm(s.W,s.pay(N,s.W,to=None)))
def readsig(): s=Net(); N=s.gift(2); o={}; P=s.pay(N); s.fm(s.A,P,out=o); return all(esc(s.A.h,N[j],j,o['po'])==P['sig'] for j in(0,1))
def same(): s=Net(); P=s.pay(s.gift()); return s.fm(s.A,P,fr=b'a')==s.fm(s.A,P,fr=b'a')!=s.fm(s.A,P,fr=b'b')
def fblk(s,**k):      # a block with edited fields; the header follows unless it is the edit
    B=dict(block(s.P,(),s.T.d.to),**k); B['h']=k.get('h') or head(B); a,p=s.V.add(B),s.P.add(B); assert (type(a) is str)==(type(p) is str)
    if type(p) is not str: s.V=a; return True
def oldhead():      # a block names itself as an old one, the issuance returns, one approval runs twice
    s=Net(); s.blk(); H=s.V.path[1].hd; P=s.gp(s.A,tr=([oid(H,256)],[])); assert s.blk(s.fm(s.T,P)); Q=s.pay(s.A.h.scan(s.V)); assert s.blk(s.fm(s.A,Q)); s.to(40)
    return fblk(s,h=H) and fblk(s) and s.blk(s.fm(s.T,P)) and s.blk(s.fm(s.A,Q,last=True))
def lens(ed,bad):      # approved with a field of another length
    def a():
        s=Net(); q=s.A.h.request(dict(ins=s.gift(),to=s.W.h.addr(1)+(5,b''),cap=3,lmax=999,keep=1),R(8)); ed(q,s); P=s.A.h.seal(q,s.A.d)
        if not P: return False
        try: g=s.A.h.release(s.V,P,s.V.t,1,R(8))
        except AssertionError: g=None
        return bad(s,q,g)
    return a
lost=lambda s,q,g:g and s.blk(g) and not s.W.h.bal(s.V)
# ML-KEM's compression makes its ciphertexts non-uniform, which is why Günther, Stebila and Veitch give their Kemeleon encoding (ePrint 2024/1086).
# So our fillers must be real ciphertexts. This test counts the 10-bit words with four preimages, in entries to payees and in fillers.
def filler():
    import collections; c=collections.Counter((x*2048+3329)//6658%1024 for x in range(3329)); s=Net(); N=s.gift(); H=s.A.h
    def sc(to): v=num(H.make(H.request(dict(ins=N,to=to,cap=3,lmax=999),R(8)))[0]['memo'][:960]); return sum(c[v>>10*i&1023]==4 for i in range(768))>214
    a,b=(sum(sc(t) for _ in range(500)) for t in(s.W.h.addr(1)+(5,b''),None)); print('  called payee, of 500:',a,b); return abs(a-b)>60
def heavy(): s=Net(); g=s.fm(s.T,s.gp(s.A,tr=(s.sub(),[(s.T.d.to,0)]*150))); WT[0]=4096; w=s.blk(g); WT[0]=1<<24; return w
def nokey(): s=Net(); P=s.pay(s.gift(1,s.T),s.T,vbal=50,tr=([],[(R(32),50)])); assert s.blk(s.fm(s.T,P)); Q=s.pay([],s.T,vbal=-50,tr=([oid(P['m'],0)],[])); Q['f']['ts']=[tsig(b'',Q['m'])]; return s.blk(s.fm(s.T,Q))
def longf():      # a form that relays admit above the 8,000 B that a validator reads
    s=Net(); o=set(OFF); OFF.add('fcap'); g=s.fm(s.T,s.gp(s.A,tr=(s.sub(),[(s.T.d.to,0)]*255))); OFF.intersection_update(o); l=admit(s.V,[g]); return l
def twin():      # one form under two stubs: blocks with equal forms and roots; a release and its coins on each
    s=Net(); N=s.gift(); P=s.gp(s.W); g=[s.fm(s.T,P) for _ in(0,1)]; Q=s.pay(N); o=[{},{}]; assert g[0][0]==g[1][0] and s.blk(g[0]); x=s.fm(s.A,Q,fr=b'a',out=o[0]); z=rts(s.V); s.back(); assert s.blk(g[1]) and z==rts(s.V)
    return s,x,s.fm(s.A,Q,fr=b'a',out=o[1]),o
def stale(): s,x,y,o=twin(); return s.blk(x)
def tape(): s,x,y,o=twin(); return x[3]!=y[3] and o[0]['po']['nu']==o[1]['po']['nu']
def reprove(): s,x,y,o=twin(); return s.blk(y) and len(s.A.d.log)==1 and (x==y)==(RT==1)
def empty(): s=Net(); P=s.pay(s.gift()); s.blk(); x=s.fm(s.A,P); s.back(); return fblk(s,to=s.W.d.to) and s.blk(x)      # a reorg over an empty block keeps releases
def refee(): s=Net(); P=s.pay(s.gift()); o=[{},{}]; [s.fm(s.A,P,fee=1+i,out=o[i]) for i in(0,1)]; a,b=[x['po'] for x in o]; return a['B']==b['B'] and (RT==1 or a['op'][0][:2]==b['op'][0][:2] and (a['op'][0][2]-b['op'][0][2])%LIM==1)
def splice():      # the victim's ak and ek with the payer's name key: not credited
    s=Net(); a,ek=s.W.h.addr(1); return s.blk(s.fm(s.T,s.gp(s.W,to=(a[:64]+s.T.h.addr(1)[0][64:],ek,9,b'')))) and not s.W.h.scan(s.V)
def nine(ad=0):
    s=Net(); P=s.gp(s.T,3,vbal=-100,tr=(s.sub(),[(s.T.d.to,100)]*9)); assert s.blk(s.fm(s.T,P)); l=[s.fm(s.T,s.pay([],s.T,vbal=-100,tr=([oid(P['m'],i)],[]))) for i in range(9)]; n=PF[1].n; PF[1].n=1; w=not s.blk(*admit(s.V,l)) if ad else s.blk(*l); PF[1].n=n; return w
def order():      # the same two forms in the other order: another zid; in another cut: another zid with pins only
    s=Net(); N=s.gift(2); g=[s.fm(s.A,s.pay([o])) for o in N]; z=[]
    for l,n in((g,16),(g[::-1],16),(g,1)): k=PF[1].n; PF[1].n=min(k,n); assert s.blk(*l); PF[1].n=k; z.append(s.V.zid(s.V.t)); s.back()
    return len(set(z))==RT+1
rich=lambda s,A:sum(o['v'] for o in A.h.bal(s.V))>s.V.pool
def scan1(): s=Net(); rc=R(32); s.blk(s.fm(s.T,s.gp(s.W,rcm=rc),mut=own(s.T,lambda f,W:f.update(memo=enc(s.W.h.addr(1)[1],le(100+LIM)+rc+bytes(24),R(32))+f['memo'][EL:])))); return rich(s,s.W)
def scan0():      # a host with the view root makes a change for the victim whose pad reads w + 2^51
    s=Net(); H=s.A.h
    def m(f,W): e=f['memo'][:EL]; W['ow'][0]=owf(H.rcm0(e),H.ad[0][2]); own(s.T,up())(f,W); f['memo']=e+X(le(W['w']+LIM,7),h('pd',H.ok,f['a'])); own(s.T,up())(f,W)
    s.blk(s.fm(s.T,s.gp(s.T),mut=m)); return rich(s,s.A)
def maul():      # a prover with rv and no rcm shifts ow to the payee's other address and copies the entry
    s=Net(); P=s.pay(s.gift()); o=P['ow'][1]; o=o[:72]+X(o[72:208],s.W.h.addr(1)[0],s.W.h.addr(2)[0])+o[208:]; s.blk(s.fm(s.T,s.gp(s.W,5),mut=own(s.T,lambda f,W:(f.update(memo=P['f']['memo']),W.update(ow=[W['ow'][0],o]))))); return s.W.h.scan(s.V)
def port(j,g,sg):      # output j's ports edited, cm following; sg: signed again by the owner
    def a(s,N):
        def m(f,W):
            p=g(opf(W['ow'][j],W['vo'][j]),W); f['cm%d'%j]=cmp(p,f['a'],j)
            if sg: own(s.A,up(),cm=0)(f,W)
            return lambda q:dict(q,op=[p if i==j else o for i,o in enumerate(q['op'])])
        return m
    return one(a)
def otv(p,W): W['ow'][1]=p[0]+R(32); return p[:2]+opf(W['ow'][1],W['vo'][1])[2:]
def unused(s,N):
    def m(f,W): B=X(ports(dict(e=0,p=0,idw=idw(f)),W)['B'],le(1<<8*72+60,224)); f['a']=af(B,W['ow'][0],idw(f)); f['cm1']=cmf(W['ow'][1],f['a'],1,W['vo'][1]); W['sig']=sign(s.A.d.k,txid(f)); return lambda p:dict(p,B=B)
    return m
def place():      # another note at the same place after a reorg, no entropy: one th on two c
    s=Net(); z=[]
    for _ in(0,1): z.append(s.A.h.request(dict(ins=s.gift(),cap=1,lmax=9),b'')['th']); s.back()
    return z[0]==z[1]
def payee(): s=Net(); N=s.gift(); return len({s.A.h.request(dict(ins=N,to=A.h.addr(1)+(5,b''),cap=1,lmax=9),b'')['out']['rcm'] for A in(s.W,s.T)})==1
def keep(): s=Net(); N=s.gift(); return len({s.A.h.request(dict(ins=N,to=s.W.h.addr(1)+(5,b''),cap=1,lmax=9,**k),b'')['th'] for k in({},dict(keep=1),dict(rcm=R(32)))})<3
def oneke(): s=Net(); P=s.pay(s.gift()); return len({REG[s.A.h.release(s.V,P,s.V.t,i,b'')[1]][2]['tg'] for i in(1,2)})==1
def bites():      # the test of sound labels fails on another root, file root, word, type, or a port below that breaks Tie
    s=Net(); N=s.gift(2); s.go(N[:1]); s.to(20); s.go(N[1:]); x=s.V.x[0]; o=[]
    for i in(530,SH+3,SH-9,ZO+5,180,90):
        try: o.append(sound(s.V,x[:i]+bytes([x[i]^1])+x[i+1:]))
        except KeyError: o.append(False)
    y=s.V.path[2]; p=REG[y.B['s'][0]][2]; B=p['B']; p['B']=X(B,le(1,len(B))); y.c.pop(y.B['s'][0],0); o.append(RT==2 and sound(s.V,x)); p['B']=B; y.c.pop(y.B['s'][0],0); return sound(s.V,x) and not any(o)
def timing():      # the library under other timing names another type, for the same e, p
    s=Net(); x=s.fm(s.A,s.pay(s.gift()))[3]; b,rt,R_=FORM[x[208:240]]; o=C.create_string_buffer(len(x)); z=[]
    for tm in((E,LAG,LA),(64,LAG,LA),(E,1,LA),(E,LAG,5)): z.append(ty(BRANCH,tm)); assert type(PF[0]) is not Real or PF[0].L.pay_stm(o,PID,b,C.c_size_t(len(b)),rt,Z,0,*tm)==0 and o.raw==x[:176]+z[-1]+x[208:]
    return len(set(z))==4
def twinm():      # a deposit's signer makes a form with its a and another m: outputs kept, credited once
    s=Net(); P=s.gp(s.W); g=s.fm(s.T,P,mut=own(s.T,fu(exp=500))); f=parse(g[0]); return f['a']==P['f']['a'] and txid(f)!=P['m'] and s.blk(g) and not s.blk(s.fm(s.T,P)) and [len(A.h.bal(s.V)) for A in(s.W,s.T)]==[1,1]
def blind():      # a prover knows the pk of an address never shown, not its ek; run on a hypothetical KEM, with a ciphertext that all keys accept
    s=Net(); MOCK_KEM.append(1); n=R(32); e=bytes(1088)+b''.join(AE.new(key=bytes(32),nonce=bytes(12)).encrypt_and_digest(le(100)+n+bytes(24)))
    s.blk(s.fm(s.T,s.gp(s.T),mut=own(s.T,lambda f,W:(f.update(memo=e+R(7)),W.update(ow=[W['ow'][0],owf(rcf(n,f['a'],1,R(1184)),s.A.h.addr(0)[0])]))))); w=s.A.h.scan(s.V); MOCK_KEM.pop(); return w
def skew(j,u):      # a payer makes the note under another number or another address's ek
    def a(): s=Net(); n=R(32); s.blk(s.fm(s.T,s.gp(s.W,rcm=n),mut=own(s.T,lambda f,W:W.update(ow=[W['ow'][0],owf(rcf(n,f['a'],j,s.W.h.addr(u)[1]),s.W.h.addr(1)[0])])))); assert s.V.lv; return s.W.h.scan(s.V)
    return a
def again():      # a hostile host repeats ns, ec, th on three plans: nothing is lost, all spends, also from the seed alone
    s=Net(); z=None
    for o in s.gift(3): q=s.A.h.request(dict(ins=[o],to=s.W.h.addr(1)+(9,b''),cap=1,lmax=99,keep=1),R(8)); z=z or q; q.update(th=z['th'],ec=z['ec'],out=z['out']); assert s.blk(s.fm(s.A,s.A.h.seal(q,s.A.d)))
    N=[Host(*A.d.enrol()).bal(s.V) for A in(s.A,s.W)]; return [[o['v'] for o in l] for l in N]==[[90]*3,[9]*3] and all(s.blk(s.fm(A,s.pay([o],A,to=None))) for A,l in zip((s.A,s.W),N) for o in l) and not s.dup()
def nons(): s=Net(); P=s.pay(s.gift()); o={}; x=s.fm(s.A,P,out=o); return P['q']['out']['rcm'] not in b''.join(x)+o['wit']+o['ck']      # what a prover, relay or chain holds
def fields():      # each field of the intent moves th; another encoding of ek is refused
    s=Net(); N=s.gift(2); a,k=s.W.h.addr(1); b,l=s.W.h.addr(2); it=dict(ins=N[:1],to=(a,k,5,b''),cap=1,lmax=9); i=next(i for i in range(0,1152,3) if num(k[i:i+2])%4096<767); e=k[:i]+le(num(k[i:i+2])+3329,2)+k[i+2:]
    z=[{}]+[dict(to=t) for t in((b,k,5,b''),(a,l,5,b''),(a,k,6,b''),(a,k,5,b'x'),None)]+[{x:y} for x,y in dict(ins=N[1:],cap=2,lmax=8,exp=7,vbal=1,tr=([],[(s.T.d.to,0)]),keep=1,rcm=R(32)).items()]
    return len({s.A.h.request(dict(it,**d),b'')['th'] for d in z})==len(z) and not s.A.d.approve(s.A.h.request(dict(it,to=(a,e,5,b'')),b''))
def fzid(): s=Net(); return s.blk(s.fm(s.A,s.pay(s.gift()),x=dict(zid=R(32))))
pe=lambda k,o,n:one(c(pt(lambda p:dict(p,**{k:p[k][:o]+R(n)+p[k][o+n:]}))))
tr=lambda f,n=1:'wins' if any(f() for _ in range(n)) else 'IDLE'
MORE=[('long form','fcap',longf),('old head','hdr',oldhead),('long miner field','hto',lambda:fblk(Net(),to=b'x'*100000)),('false roots in head','hrt',lambda:fblk(Net(),rt=R(32))),('weight','wt',heavy),('coin of no key','town',nokey),('filler shows','fill',filler),
 ('rcm 33 B','dlen',lens(lambda q,s:q['out'].update(rcm=R(32)+b'\1',text=bytes(23)),lost)),('rcm 31 B','dlen',lens(lambda q,s:q['out'].update(rcm=R(31),text=b'x'*25),lost)),('th 33 B','dlen',lens(lambda q,s:q.update(th=R(32)+b'\1'),lambda s,q,g:not g)),
 ('owners 40, 24 B','dlen',lens(lambda q,s:q.update(vbal=50,w=q['w']-50,tr=([],[(s.T.d.to+le(40),1),(R(24),10)])),lambda s,q,g:g and s.blk(g) and parse(g[0])['tr']!=q['tr']))]
T=E+LAG+LA-2; c=lambda m:lambda s,N:m
VAL=[('same era','test0',twice(3,3,5,5)),('both over the seam','test1',twice(17,15,18,17)),('filed under the old date','file',twice(17,15,19,19)),('p late','plate',twice(16,13,19,19)),("prover's p",'pown',twice(17,15,19,19,m1=fu(p=0))),
 ('dead anchor','life',twice(3,3,40,5)),('early drop','hold',twice(3,3,T,17,0)),('early drop, undo 3','hold',twice(3,3,T,17,3,3)),('one block','inblk',inblk),('one form','inblk',inform),('byte order','sort',sort),
 ('zero-fee replay','fee0',zero),('coin twice','once',once),('foreign coin','tsig',tsg),('no coin','trbal',trbal),('payout moved','mtr',one(lambda s,N:fu(tr=([],[(s.T.d.to,9)])),vbal=9,tr=([],[(b'w'*32,9)]))),
 ('memo swap','mmemo',one(c(fu(memo=bytes(EL+7))))),('branch','branch',mine(fu(br=2))),('expired','exp',one(c(None),wait=3,exp=3)),('flood','room',flood),('bump shows dummy','sdet',bump),('dummy race','sth',race),('dummy filed','redraw',redraw),('constant KEM part','eta',eta),
 ('junk entry','dentry',dev(lambda q:q['out'].update(en=R(EL)),'W')),('change moved','dchg',dev(lambda q:q.update(ow0=R(OW)),'A')),('valued filler','dfill',dev(lambda q:q.update(out=dict(ow=R(OW),en=R(EL),v=5)),'W'))]
VAL+=MORE+[('false zid','zid',fzid),('false zid in head','hz',lambda:fblk(Net(),zid=R(32))),('ninth proof','np8',nine),('address 1 B short','dlen',lens(lambda q,s:q['out'].update(pk=q['out']['pk'][:-1]),lambda s,q,g:not g or lost(s,q,g)))]
VAL+=[('stale zid','zid',stale),('twin tips, one key','ckz',tape),('entry v + 2^51','scanr',scan1),('pad w + 2^51','scanr',scan0),('mauled ow','cross'+' rca'*NS,maul),('one th, two notes','ckop',place),('one rcm, two payees','ckto',payee)]*(RT-1)+[('one ke, two fees','cke',oneke)]*(2-RT)+[('one th, two intents','ckall',keep),('relay admits nine','adm8',lambda:nine(1))]+[('entry copied','rca',copyout),('unpaid address funded','rca',lambda:copyout(1)),('unseen address funded','rck',blind),('other number','rcj',skew(2,1)),('number of change','rcj',skew(0,1)),('other ek','rck',skew(1,2)),("host's E",'dE',dev(lambda q:q['out'].update(E=R(1184)),'W'))]*NS+[("host's ow",'dow',dev(lambda q:q['out'].update(ow=R(OW)),'W'))]
REL=[('first read','first',twice(3,3,40,40)),('last read','last',twice(20,20,40,40)),('idle read','root',twice(3,3,40,40)),('gap','gap',twice(3,3,40,40,m2=near)),('free birth','leafb',twice(3,3,40,40,m2=c(i0(b=2)))),('no leaf','path',fake),
 ('mint','bal',mine(up(vo=[94,900]))),('wrap','int',mine(up(w=101,vo=[100,LIM-1]))),('valued dummy','v0',mine(lambda f,W:(W['in'][1].update(v=7),W.update(vo=[94,12])))),('long value','vin',mine(lambda f,W:(W['in'][0].update(v=LIM+100),W.update(w=101,vo=[100,LIM-1])))),
 ('change above w - fee','chg',one(c(up(vo=[500,5])))),('free cm0','cm0',one(c(fu(cm0=R(OM))))),('free cm1','cm1',one(lambda s,N:own(s.A,fu(cm1=R(OM)),cm=0))),('fee over cap','cap',one(c(None),fee=9)),('cap raised','Bcap',one(c(up(cap=9)),fee=9)),
 ('late','lmax',one(c(None),wait=9,lmax=4)),('lmax raised','Blmax',one(c(up(lmax=99)),wait=9,lmax=4)),('change stolen','Bow',one(c(ow0))),('same, Tie','ta',one(c(ow0))),('cap raised, port kept','B',one(keepB,fee=9)),
 ('input swap','Bc',swap),('foreign key','kd',thief),('old signature','sig',one(nosig)),('burn by dummy','dmtag',burn('dm')),('burn by name','tnf',burn('nf')),('burn by port','y',burn('y')),('wrap 1','wr1',unread('wr',0)),('wrap 2','wr2',unread('wr',1)),('escrow','ct',unread('ct',0)),
 ('twin, two coins','id',noid),('twin, one form','j',noj),('twin, old a','a',noa),('deposit','ma',deposit),('deposit','a',deposit),('deposit','ma a',deposit),('stub moved','bind',bind),('next word shown','y1',link)]
REL+=[('short value','vout',one(lambda s,N:own(s.A,lambda f,W:(W.update(w=96,vo=[95,2**64+5-LIM]),f.update(vbal=LIM-1,tr=([],[(s.T.d.to,LIM-1)]))))))]
REL+=[('other rv_0','Btv',one(c(lambda f,W:W.update(ow=[W['ow'][0][:208]+R(32),W['ow'][1]])))),('free tv','tv',port(1,otv,1)),('junk tv','tv',port(1,lambda p,W:(p[0],R(64)+p[1][64:],p[2]),1)),('free vx','vx',port(1,lambda p,W:p[:2]+((p[2]+999)%LIM,),1)),('unused bit of B','B',one(unused))]+[('top of vx_0',z,port(0,lambda p,W:p[:2]+(p[2]+2**55,),0)) for z in('vxr','tvx','vxr tvx')] if RT==2 else [('free tg','tg',pe('tg',0,64)),('free ce','ce',pe('ce',0,CE)),('ce, value lane','ce',pe('ce',CE-320,8)),('zero lane','ce',pe('ce',CE,8)),('dummy birth','db',one(c(lambda f,W:W['in'][1].update(b=7))))]
REL+=[('ce, key digest','ce',pe('ce',32,32))]*LK+[('last byte of cm0','cm0',one(c(lambda f,W:f.update(cm0=X(cmf(W['ow'][0],f['a'],0,W['vo'][0]),le(1<<8*OM-1,OM))))))]
FM=dict(first='read root',last='read root',root='read root',gap='name < hi',leafb='root gate',path='root gate',bal='balance',int='balance',vin='balance',v0='dummy v',chg='change value',cm0='out cm',cm1='out cm',a='out cm',cap='fee <= cap',lmax='l <= lmax',B='port B',sig='sig root',y='port y0',wr1='wrap gate in',wr2='wrap gate in')
FM.update(vout='balance',tg='port tg',ce='port ce',db='dummy era')
if RT==2: FM.update(B='port B numbers',tv='port tv',vx='port vx',vxr='port vx'); [FM.pop(k) for k in('cm0','cm1','a')]
def seen(): s=NETS[-1]; assert OFF or all(sound(s.V,x) for y in s.V.path for x in y.x); return '%d %s'%(sum(false(s.V,y) for y in s.V.path[1:]),''.join(sorted(refs(s.V,s.V.path[1:],[(x.h,x.d) for x in(s.A,s.T,s.W)])[1])) if RT+LK>1 else '')      # mined forms with a false word or key; cases of Ref
NO_CONTROL={'free tv'}      # on real proofs, the control for this family is run only with 'junk tv'
def ctl(nm,rule,f):      # real proofs: the family of rows left out in prover and Check; '-' means that no control is run
    if nm in NO_CONTROL or rule not in FM or not os.environ.get('FAMS'): return '-'
    PF[0].L.pay_del(open(os.environ['FAMS']).read().split('\n').index(FM[rule])); OFF.intersection_update('a'); w=f(); PF[0].L.pay_del(-1); return ('wins' if w else 'IDLE')+' without '+FM[rule]
real=type(PF[0]) is not Ideal; main=__name__=='__main__'
for f in (moved,*[copyout]*(1-NS),twinm,readsig,same,reprove,empty,refee,order,bites,timing,again,nons,fields,(stale,splice)[RT-1])*main: print('valid trace',f.__name__,bool(f()),seen(),flush=True)
for i,(nm,rule,f) in enumerate((VAL+REL)*main):
    if real and rule=='room': continue
    OFF.clear(); Ideal.db.clear(); NETS[1:]=[]; a=bool(f()); a_=seen()
    for z,(stm,po,wit,x) in enumerate(Ideal.db.values() if os.environ.get('DUMP') else ()):
        u=ustm(stm); bad=rel(u,uwit(wit),uport(po))+tie(u,uport(po))
        for e,d in dict(stm=stm,wit=wit,po=po).items() if bad else (): open('%s/%02d_%d_%s.%s'%(os.environ['DUMP'],i,z,'+'.join(sorted(set(bad))),e),'wb').write(d)
    OFF.update(rule.split()); b=ctl(nm,rule,f) if real and i>=len(VAL) else tr(f,6 if rule=='room' else 1); print('%-26s %-7s on: %s [%s] | out: %s [%s]'%(nm,rule,'WINS' if a else 'refused',a_,b,seen()),flush=True)
