# light hashed twin: application hashes (item, sn) are fixed code and unlisted; a failure needs an event or a collision of the code
import provers,sys,collections,hashlib
from provers import *
class WL(World):
    def code(w,c,z):
        d=int.from_bytes(hashlib.sha256(repr((c[1],z)).encode()).digest(),'big')>>(256-w.s); m=w.__dict__.setdefault('cm',{})
        if m.setdefault(d,(c[1],z))!=(c[1],z) and not w.f.get('nocol'): w.ev.append(('col',w.t,'code'))
        return (d,)
    def O(w,c,z,who='A'): return w.code(c,z) if c[1] in('item','sn') else World.O(w,c,z,who)
    def circ(w,x,loc,call,crow): return World.circ(w,x,loc,lambda c,z:w.code(c,z) if c[1] in('item','sn') else call(c,z),crow)
def badraw(w):
    v,y=yf(w); base=((0,0),w.G[0][0]); a=w.O((0,'claim'),base)
    return ((w.REG,LEAF,y,a[0]),(('h',(0,'claim'),base,a),),base),dict(w=v)
provers.badraw=badraw
def h_pick(w,k=30):      # open a join word another way by a collision of the code
    a,b=w.leaf(2*w.r.randrange(999)),w.leaf(2*w.r.randrange(999)); m=w.mg(a,b); v,y=yf(w)
    for i in range(k):
        if w.O((0,'sn'),(y,i))[0]==m[0][0][2]: return [w.prove(MV,y,dict(ch=[m],pick=(y,i,0)))]
    return [m]
P=[h for h in HS if h not in(h_multi,h_cand,h_guess,h_ship)]+[h_pick]
R,s,p=map(int,sys.argv[1:4]); f={k:1 for k in sys.argv[4:]}; tot=collections.Counter(); only=collections.Counter()
for H in P+['mix']:
    for r in range(R):
        w=WL(s,p,r*977+41,**f); keep=[]; bad=[]
        for G in ([H] if H!='mix' else w.r.sample(P,3)):
            try: ob=G(w)
            except (Rej,KeyError,ValueError): ob=[]; tot['prover gave up']+=1
            a,b,x=tally(w,ob,keep); tot['acc']+=a; bad+=b
        e={x[0]+x[2] for x in w.ev}; tot['runs']+=1
        if bad:
            tot['fail']+=1; tot['fail_no_event']+=not e
            if len(e)==1: only[min(e)]+=1
        if not e: tot['unstable']+=any(w.extract(t)[0]!=nd for t,nd in keep)
print(s,p,f,dict(tot),dict(only))
