# Static equivalence of two views: pairs of terms known in the real (0) and ideal (1) world, closed under hashing, xor and decapsulation.
import terms
from terms import *
class Mis(Exception): pass
pv=lambda U:max(U,key=lambda c:(peek(c)[0]!='lin',c))
class Eq:
    def __init__(s): s.K=({},{});s.done=(set(),set());s.B=({},{});s.mm=({},{});s.aps=[];s.new=0;s.tests=0;s.mac={}
    def add(s,a,b,why=''):
        s.tests+=1
        if peek(a)[0]=='C' or peek(b)[0]=='C':
            if a!=b: raise Mis('const '+why+' '+show(a)+' / '+show(b))
            return
        x,y=s.K[0].get(a),s.K[1].get(b)
        if x is None and y is None: s.K[0][a]=b;s.K[1][b]=a;s.new+=1;s.mm=({},{})
        elif x!=b or y!=a: raise Mis('equality '+why+' '+show(a)+' / '+show(b)+(' real repeats' if x is not None else ' ideal repeats'))
    def addw(s,w,t,u,why): s.add(*((t,u) if w==0 else(u,t)),why)
    def syn(s,w,t):
        x=peek(t)
        if x[0]=='C': return t
        r=s.K[w].get(t)
        if r is not None: return r
        m=s.mm[w]
        if t not in m: m[t]=s.build(w,t,x)
        return m[t]
    def red(s,w,x,val):
        U=set()
        for c in x[2]:
            r=s.syn(w,c)
            if r is None: U.add(c)
            else: val=X(val,r)
        while True:
            p=[c for c in U if c in s.B[w]]
            if not p: return U,val
            u,v=s.B[w][pv(p)];U^=u;val=X(val,v)
    def build(s,w,t,x):
        if x[0]=='N': return None
        if x[0]=='x': U,v=s.red(w,x,C(x[1]));return None if U else v
        o=2 if x[0]=='h' else 1;a=[]
        for c in x[o:]:
            r=s.syn(w,c)
            if r is None: return None
            a.append(r)
        if x[0]=='h' and x[1]=='file': a.sort()
        return terms._mk(x[:o]+tuple(a))
    def sat(s):
        while s.new:
            s.new=0
            for w in(0,1):
                K=s.K[w];s.B[w].clear();s.mm=({},{})
                for t in [t for t in K if peek(t)[0]=='x']:
                    x=peek(t);U,v=s.red(w,x,X(K[t],C(x[1])))
                    if not U: s.addw(w,C(0),v,'xor '+show(t))
                    elif len(U)==1: s.addw(w,U.pop(),v,'unxor')
                    elif all(peek(c)[0]=='lin' for c in U) and len({peek(c)[1] for c in U})==1:      # a sum of pins under one pad: the sum of keys
                        y=peek(v)
                        if y[0]!='x' or y[1] or any(peek(c)[0]!='lin' for c in y[2]): raise Mis('sum of pins')
                        s.addw(w,X(*[peek(c)[2] for c in U]),X(*[peek(c)[2] for c in y[2]]),'keysum');s.B[w][pv(U)]=(U,v);s.mm=({},{})
                    else: s.B[w][pv(U)]=(U,v);s.mm=({},{})
                for t in list(K):
                    if t in s.done[w]: continue
                    x=peek(t);u=K[t];y=peek(u)
                    if x[0] in'Nx': s.done[w].add(t);continue
                    if x[0]=='kem' and peek(x[1])[:2]==('h','pub'):
                        d=s.syn(w,peek(x[1])[2])
                        if d is not None:
                            if y[0]!='kem' or y[1]!=pubk(d): raise Mis('decap w%d '%w+show(t)+' / '+show(u))
                            s.addw(w,x[2],y[2],'coins')
                    if x[0]=='kem' and x[1]==C('any'):
                        if y[:2]!=x[:2]: raise Mis('wild kem')
                        s.addw(w,x[2],y[2],'coins')
                    if x[0]=='lin':
                        if y[0]!='lin': raise Mis('lin')
                        s.addw(w,x[2],y[2],'pinned key')
                    if x[0]=='apv':
                        if y[0]!='apv': raise Mis('apv')
                        for p,q in ((pin(x[2],vkof(x[1])),pin(y[2],vkof(y[1]))),(x[3],y[3])): s.addw(w,p,q,'approval')
                        if w==0:
                            s.aps.append((t,u))
                            if s.mac.setdefault(x[4],t)!=t: raise Mis('one tape, two approvals')
                        s.done[w].add(t);continue
                    b=s.build(w,t,x)
                    if b is not None:
                        s.tests+=1;s.done[w].add(t)
                        if b!=u: raise Mis('recompute w%d '%w+show(t)+' gives '+show(b)+' / '+show(u))
        for p in s.aps:      # an approval whose tape can be computed hides nothing
            for w in(0,1):
                if s.syn(w,peek(p[w])[4]) not in(None,peek(p[1-w])[4]): raise Mis('tape of an approval')
    def pair(s,w,t):
        r=s.syn(w,t);return None if r is None else((t,r) if w==0 else(r,t))
