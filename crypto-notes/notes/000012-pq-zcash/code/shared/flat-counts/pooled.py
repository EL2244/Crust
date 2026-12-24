# Classical bound over all proof types of a parameter set (worst type over mu = 4 and mu = 8).
from payment_proof import *
import payment_proof as opt
def lv(K,pr,sig,ct,E7,E6=116,E1=119.4,mus=(4,8),**kw):   # least body; for each t, A is the largest with eps_7 <= 2^-E7
    return best(K,pr,sig,ct,E7,mus=mus,E6=E6,E1=E1,**kw)
def pool(x,S):
    o=[]
    for late in S.get('late',(0,1)):
        R=[terms(x,dict(S,**ty),late) for ty in S['ty']];rd=max(max(r[0]) for r in R);lin=sum(R[0][1]);c=max(r[2] for r in R)
        o.append(c+P(x)*(max(rd,lin) if S.get('sh') else rd+lin))
    return min(o)
def types(E7,E6=116,E1=119.4,e5=115.6,**kw):
    T=[]
    for mu in(4,8):
        o=lv(256,16,1800,17000,E7,E6,E1,mus=(mu,),**kw);ep=list(o['ep']);ep[-3]=min(ep[-3],e5);T.append(dict(ep=ep,A=o['A'],k=o['k'],l=65536))
    return T
def rdg(S,rd):   # readings P (the hash's stated strength) and C (its claimed collision bound at every work level)
    W0=opt.Wp;opt.Wm.cache_clear()
    if rd=='P': opt.Wp=lambda n:n/2-1;f=pool
    else:
        opt.Wp=lambda n:lg(2/3)-.5*lg(P(511-n)+.5)+256   # the bound cN^2 on N calls, c = 2^-(n+1) + 2^-513, gives the work factor (2/3)/sqrt(c): Lemma 4(i) of notes/systems/ledger-theorem-no-oracle.md
        f=lambda x,S:pool(x,dict(S,d=[504]*len(S['b']),birthday=1))+sqrt(sum(P(x-u+38.91+2*x+1-d) for u,d in zip(S['b'],S['d'])))
    v=bits(S,.5,f),bits(S,2**-20,f);opt.Wp=W0;opt.Wm.cache_clear();return v
B7=[18]*6+[20]
two=lambda S,f=pool:(bits(S,.5,f),bits(S,2**-20,f))   # lg work at chance 1/2 and 2^-20
