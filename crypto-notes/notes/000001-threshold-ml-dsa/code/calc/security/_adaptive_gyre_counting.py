# Sparse linear algebra over F_p, shared by adaptive-gyre-view-counts.py and adaptive-gyre-lasting-dealing.py. Not run alone.
p=10007; inv=lambda a:pow(a%p,p-2,p)
class Lin(dict):
    def __add__(s,o):
        r=Lin(s); o=o if isinstance(o,dict) else {-1:o}
        for k,v in o.items():
            r[k]=(r.get(k,0)+v)%p
            if not r[k]: del r[k]
        return r
    def __mul__(s,c): return Lin({k:v*c%p for k,v in s.items() if v*c%p})
    def __sub__(s,o): return s+(o*(p-1) if isinstance(o,dict) else -o)
Z=lambda:Lin()
class Sys:
    def __init__(s): s.r={}
    def red(s,l):
        l=Lin(l)
        while True:
            k=next((k for k in l if k in s.r),None)
            if k is None: return l
            l=l-s.r[k]*l[k]
    def add(s,l):   # l == 0
        l=s.red(l); ks=[k for k in l if k!=-1]
        if not ks: return not l
        k=max(ks); s.r[k]=l*inv(l[k]); return True
    def val(s,l):
        l=s.red(l); return None if any(k!=-1 for k in l) else l.get(-1,0)
def lam(h,G,x=0):
    r=1
    for g in G:
        if g!=h: r=r*(x-g)*inv(h-g)%p
    return r
