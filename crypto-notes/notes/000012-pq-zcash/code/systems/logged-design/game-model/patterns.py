# static equivalence: canonical pattern of a view; numbers and labels are guessable, unseen keys are not
from objects import *
PT={}
def I(x): return PT.setdefault(x,len(PT))
def parts(x):
    if isinstance(x,dict): return [y for kv in x.items() for y in kv]
    return list(x)
CT=(tuple,list,frozenset,set,dict)
def pattern(view,ask=None):
    known=set(); opened=set()
    def see(x):
        st=[x]
        while st:
            y=st.pop()
            if isinstance(y,Tm): known.add(y)
            elif isinstance(y,CT): st+=parts(y)
    see(view)
    while True:
        memo={}
        def comp(t):      # computable from its arguments
            v=memo.get(t)
            if v is None:
                memo[t]=False; v=memo[t]=t.tag=='$z' or (t.tag[0]!='$' and all(der(a) for a in t.a))
            return v
        def der(a):
            if isinstance(a,Tm): return a in known or comp(a)
            if isinstance(a,CT): return all(der(y) for y in parts(a))
            return True
        n=len(known); by=collections.defaultdict(set)
        for t in list(known):
            if t.tag=='X':
                by[t.a[0]].add(t)
                if t not in opened and der(t.a[0]): opened.add(t); see(t.a[1])
            elif t.tag=='ct' and isT(t.a[0],'ek') and der(t.a[0].a[0]): known.add(H('kk',*t.a))
        for m,v in by.items():
            if len(v)>1: known.add(m)          # one pad on two texts: counted as open
        if len(known)==n: break
    if ask is not None: return [der(a) for a in ask]
    non={}; pm={}
    def pat(a):
        if isinstance(a,Tm):
            v=pm.get(a)
            if v is None:
                if a.tag=='$z': v=I(('z',a.a))
                elif comp(a) or a in opened: v=I((a.tag,tuple(pat(y) for y in a.a)))
                else:
                    v=I(('N',non.setdefault(a,len(non))))
                    if a.tag=='ct' and H('kk',*a.a) in known: v=I(('ct',v,pat(a.a[0])))
                pm[a]=v
            return v
        if isinstance(a,(frozenset,set)): return I(('S',tuple(sorted(pat(y) for y in a))))
        if isinstance(a,CT): return I(('T',tuple(pat(y) for y in parts(a))))
        return I(('c',repr(a)))
    return [pat(x) for x in view]
def show(p,d=3):
    inv={v:k for k,v in PT.items()}
    def f(p,d):
        x=inv[p]
        if x[0] in ('c','N','z'): return x[0]+str(x[1])
        if x[0]=='ct' and len(x)==3: return 'ct(%s)'%f(x[1],0)
        return x[0]+('('+','.join(f(y,d-1) for y in x[1])+')' if d else '..')
    return f(p,d)
def diff(p,q,path=''):
    inv={v:k for k,v in PT.items()}
    while True:
        a,b=inv[p],inv[q]
        if a[0]!=b[0] or a[0] in ('c','N','z') or len(a)==3 or len(b)==3 or len(a[1])!=len(b[1]): return path+' '+show(p,1)[:60]+' / '+show(q,1)[:60]
        i=[i for i,(x,y) in enumerate(zip(a[1],b[1])) if x!=y][0]; path+='.%s%d'%(a[0],i); p,q=a[1][i],b[1][i]
