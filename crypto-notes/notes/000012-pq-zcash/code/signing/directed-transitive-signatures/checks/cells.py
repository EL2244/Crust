# ideal cells; every read is checked against the key order
import random
class Order(Exception): pass
class W:
    def __init__(s,R=2,l=2,rnd=random):
        s.l=l; s.q=16*R; s.beta=s.q//(4*R); s.N=R**l; s.r=rnd
        s.u=rnd.randint(1,s.N-1); s.pre={s.u}|({rnd.randrange(s.N)} if rnd.random()<.15 else set()); s.n=0; s.reads=0
    def key(s): s.n+=1; return s.n
    def need(s,k,cur):
        s.reads+=1
        if not k<cur: raise Order((k,cur))
    def dec(s,k,ct,cur):
        s.need(k,cur); assert ct[0]==k,(ct[0],k); return ct[1]
    def noise(s): return s.r.choice([-s.beta,s.beta,s.r.randint(-s.beta,s.beta)])
INF=10**9
