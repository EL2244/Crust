"""Sealed attempts with one number (ideas/test-hidden/sealed-scalar.md): bytes, rounds and store per signature.

The store is the part of a dealer's public store that a signature uses up, in entries as the designs with one number and on the standard's tests lay them out.
The chance that the tests pass and the share of released responses that sign come from ../moulin/sealed-rates.py.
The rows are counted in closed form, and a simulation must meet one of them.
Run: python3 sealed_scalar_costs.py
"""
import random, re
from pathlib import Path
RATES=[(float(a),float(b)) for a,b in re.findall(r"all tests pass with ([\d.]+), responses sign with ([\d.]+)",(Path(__file__).resolve().parent.parent/"moulin"/"sealed-rates.out").read_text())]
def plan(att,z,pt,rel,store,m,eager,trials=400000,seed=1):
    """m attempts a wave; the padded response is asked at once for the first 'eager' of them, else after the verdict, one passing attempt a round."""
    R=random.Random(seed); by=ro=sp=0
    for _ in range(trials):
        done=False
        while not done:
            ps=[R.random()<pt for _ in range(m)]; by+=m*att+eager*z; ro+=3; sp+=m
            done=any(ps[i] and R.random()<rel for i in range(eager))
            for i in range(eager,m):
                if done: break
                if ps[i]: by+=z; ro+=1; done=R.random()<rel
    return by/trials,ro/trials,sp/trials*store
def count(att,z,pt,rel,store,m,eager):
    """The same means in closed form. A wave asks a response after the verdict for each later attempt that passes before any attempt has signed."""
    miss=1-pt*rel; waves=1/(1-miss**m); late=(miss**eager-miss**m)/rel
    return waves*(m*att+(eager+late)*z),waves*(3+late),waves*m*store
q=8380417; g1=2**19; g2=(q-1)//32; pn=((2*(g1-196)-1)/(2*g1))**1280*(16*(2*(g2-196)-1)/q)**1536
print("sealed attempts on the standard's tests (ideas/test-hidden/sealed-attempts.md): the norm tests pass with %.4f, and one release in 260 has too many hints"%pn)
for m in (1,8,12):
    rel=260/259; rq=rel/(1-(1-pn)**m)   # releases and requests per signature; a request ends with its release
    print("   m=%d: sent %.2f kB, rounds %.2f, received %.2f kB, store %.2f MB"%(m,(rq*m*81+rel*3200)/1e3,3*rq+rel,(rq*(65+m*(8+848))+rel*50)/1e3,rq*m*225714/1e6))
print("control: the first of these rows by simulation, from its parts (81 B, 3,200 B, 0.195, 259/260, 225,714 B)")
print("   %.0f B, %.1f rounds, %.0f B"%plan(81,3200,0.195,259/260,225714,1,0))
print("failing control, pass rate 0.59: %.0f B, %.1f rounds, %.0f B"%plan(81,3200,0.59,259/260,225714,1,0))
e=5.5; d=5; att=32+e+d*e
def store(z,K): return 8+(2688+(26 if K==1 else 0))+64+32+256*e+e+256*d*e+d*e+120*d*e+z
print("attempt sends",att,"B per dealer; once per set and dealer:",127*e+127*d*e+60*e,"B and the key part")
rows=[("small set, 19 bits",1,3040),("narrow set, modulus 165,000",1,2774),("two dealers, large set, modulus 620,000",2,3080),("three dealers, large set, modulus 760,000",3,3136)]
for (name,K,z),(pt,rel) in zip(rows,RATES,strict=True):
    s=store(z,K); print(name,": store per attempt and dealer",s,"B; received per attempt",K*(2688+64+32+e)+(26 if K==1 else 0),"B; signs with chance %.3f"%(pt*rel))
    for m,eg in ((1,0),(3,0),(8,0),(16,0),(1,1),(3,1),(4,4)):
        b,r,st=count(K*att,z,pt,rel,s,m,eg); n=st/s
        print("   m=%d early=%d: sent %.2f kB, rounds %.2f, attempts %.2f, store per dealer %.0f kB, received %.1f kB"%(m,eg,b/1e3,r,n,st/1e3,n*(K*(2688+64+32+e)+(26 if K==1 else 0))/1e3))
row=(2*att,3080,*RATES[2],store(3080,2),3); near=lambda a,b:all(abs(x/y-1)<0.005 for x,y in zip(a,b)); seen=plan(*row,1)
assert near(seen,count(*row,1)) and not near(seen,count(*row,0))
print("control, two dealers with m=3 early=1 by simulation: %.0f B, %.2f rounds, %.0f B; it meets the count, and misses that for early=0"%seen)
