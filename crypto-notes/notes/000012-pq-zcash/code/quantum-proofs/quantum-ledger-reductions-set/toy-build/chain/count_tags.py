# count_tags.py: calls of h by tag and role on the toy chain (ideal proofs, SLOW path); queries and blocks; most in one call of the role
import os,sys,collections
os.environ['SLOW']='1'
import prim,params
for n in('pin','hek')[2-prim.RT:]: setattr(prim,n,getattr(prim,n).__wrapped__)      # caches off: every call is counted
cur=[None];mx=collections.defaultdict(collections.Counter);h0=prim.TurboSHAKE256.new;inv={v:k for k,v in prim.TAG.items()}
class W:
    def __init__(s,data,domain): s.o=h0(data=data,domain=domain);s.t=inv[data[-1]>>3];s.b=(len(data)+1)//136
    def read(s,n):
        if cur[0] is not None: cur[0][s.t]+=1;cur[0]['all']+=1;cur[0]['blocks']+=s.b+(n-1)//136
        return s.o.read(n)
prim.TurboSHAKE256.new=W;g0=params.oracles.g
def g(role,d,n):
    if cur[0] is not None: cur[0]['G:'+role]+=1
    return g0(role,d,n)
params.oracles.g=g
import invariants,wallet,chain
def wrap(c,n,r):
    f=getattr(c,n)
    def g(*a,**k):
        o=cur[0];cur[0]=collections.Counter();y=f(*a,**k)
        for t,v in cur[0].items(): mx[r][t]=max(mx[r][t],v)
        cur[0]=o;return y
    setattr(c,n,g)
for c,n in((wallet.Device,'__init__'),(wallet.Device,'approve'),(wallet.Host,'trial'),(wallet.Host,'seal'),(wallet.Host,'release'),(wallet.Host,'nf'),(chain.Ideal,'check')): wrap(c,n,c.__name__+'.'+n)
sys.argv=['walk.py','7','90','.5'];exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'walk.py')).read())
for r in mx: print(r,dict(mx[r]))
