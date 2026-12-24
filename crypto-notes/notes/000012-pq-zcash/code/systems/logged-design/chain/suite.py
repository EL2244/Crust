# suite.py: the scripted suite. SEC = sections (names of the suite_*.py files), SEED, BIG (groups of the large ring), FL (flips).
from hostile import *
N=dict(ok=0,FAIL=0,neg=0,bit=0,twice=0); BIT=set(); SEC=os.environ.get('SEC','branch' if len(BR)>1 else 'honest relation validator device windows misc once clear caps host founding ranges').split(); ONLY=os.environ.get('ONLY','')
def say(k,*a): N[k]+=1; print(k,*a,flush=True)
def guard(f):
    try: return f()
    except Bad as e: return 'build: %s'%e
    except Exception: return 'CRASH '+traceback.format_exc()[-600:]
def pos(n,f):
    if ONLY in n: r=guard(f); say('ok' if r is True else 'FAIL','+',n,'' if r is True else r)
def verdict(n,rule,a,b,lb):      # a: verdict with the rule, b: without
    if not a or 'CRASH' in a+(b or ''): return say('FAIL','-',n,rule,'on:',a or 'TAKEN','off:',b)
    if b and not set(lb)&set(RE): return say('FAIL','-',n,rule,'on:',a,'off:',b,'(no bite)')
    k='neg' if b is None else 'twice' if b else 'bit'; BIT.update(rule.split()[:1]*(k=='bit')); say(k,'-',n,'|',rule,'| on:',a,'| off:',{None:'twin','':'taken'}.get(b,b))
def V(n,rule,mk,w=None,also=(),lb='',**d):      # a rule of V: one block, two verdicts
    if ONLY not in n: return
    w=w or W
    with dial(**d),off(*also):
        with off(*rule.split()): r=guard(mk); b=r if type(r) is str else guard(lambda:tr(w,r))
        verdict(n,rule,r if type(r) is str else guard(lambda:tr(w,r)),b if rule else None,lb)
def Pv(n,rule,fn,lb=''):      # a rule inside a prover, device or story: run twice; a real library has no switch
    if ONLY not in n: return
    a=guard(fn); b=None
    if rule and not set(lb)&set(RE):
        with off(*rule.split()): b=guard(fn)
    verdict(n,rule,a,b,lb)
def ways(w,r,rest=()):      # as full items, and merged under a node with heads: '' if either is taken
    v=[guard(lambda:tr(w,forge(w.F,[[r,*rest]])))]
    if not isQ(w.F.t): v.append(guard(lambda:tr(w,forge(w.F,[(lambda o:node(w.F,o,o.tops[:4]))(ob([r,*rest]))]))))
    return ' / '.join(v) if all(v) else ''
da,db,dz=Device(rb(32)),Device(rb(32)),Device(rb(32)); A,B,Zh=Host(da,4),Host(db),Host(dz,4); to=lambda d,u=1:d.addr(4*(d is not db),u); V0=10**7
R2,D2,t2=found('two',2,[Device(rb(32)),Device(rb(32)),dz]); R3,D3,t3=found('three',3,[Device(rb(32)) for _ in range(4)]+[dz]); Q2,Q3=Host(0,R2,D2),Host(0,R3,D3); z2,z3=D2.index(dz),D3.index(dz)
W=Twin(); W.mine(mint=[d.addr(4,rb(12))+(V0,) for d in(da,dz) for i in range(40)]+[d[0].addr([R,0],rb(12),t[0])+(V0,) for R,d,t in((R2,D2,t2),(R3,D3,t3)) for i in range(12)])
def coin(d,v): W.mine(to=d.tkey(4),more=v-lg.SUB); return next((4,q,c[1]) for q,c in W.F.ut.items() if c[:2]==(d.tkey(4),v))
ca,cz,cz2,*czb=coin(da,V0+1),coin(dz,V0+2),coin(dz,V0+3),coin(dz,LIM-1),coin(dz,V0+1); W.mine(); NA,NZ=A.notes(W.F),Zh.notes(W.F)
def till(w,k): w.mine(n=(k-w.F.t-1)%E+1); return w
old=NZ.pop(); W.mine([ob(Zh.pay(W.F,[],rb(32),ins=[old])[0])]); till(till(W,0),LAG+2); now=NZ.pop(); W.mine([ob(Zh.pay(W.F,[],rb(32),ins=[now])[0])]); W.mine(); S=W.F; P=lib(brat(S.t)[1]); Mq=not P.Q; assert not pb(S.t-1) and ix(S.t-1)>=era(T0)+1
W1=till(fork(W),E-LA+3); W2=till(fork(W1),1); N2,N3=Q2.notes(S),Q3.notes(S)      # W: p = 0; W1: p = 1; W2: past the seam
ap=lambda i,w=W,k=2,**q:A.pay(w.F,[(to(db,i),100+i,b'x')],rb(32),ins=NA[2*i:2*i+k],**q); HP=[ap(i) for i in range(6)]; H=[x[0] for x in HP]; G4,g4=ap(6,n=4); G6,g6=ap(7,n=6)
zp=lambda ins,pay=(),w=W,**k:Zh.plan(w.F,list(pay),rb(32),ins=ins,**k); good=lambda w,*L,**k:tr(w,forge(w.F,L,**k)) or True
for s in SEC: exec(open(HERE+'/suite_%s.py'%s).read(),globals())
print('COUNT',os.environ.get('BR'),RE or 'stub',N,'(relation, Check)',AGR,'| bitten:',*sorted(BIT)); print('IDLE',*sorted(RULES()-BIT))
