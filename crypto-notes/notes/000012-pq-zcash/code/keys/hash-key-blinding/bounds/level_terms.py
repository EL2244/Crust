# Database bounds, recording-table counts and honest loads of the proof levels; floats, log2 units.
# Oracles: G outer proof (BLAKE2b), H batch (BLAKE3), K wallet proofs (Keccak-f). Recording tables are in the cipher form.
from math import log2 as lg, sqrt, lgamma, log, ceil, floor
from functools import lru_cache
import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared/tower-ladder')); import tower_ladder as T
p=2.0**-256; E=lambda x:2.0**x
g0=dict(G=17.65,K=17.22,H=15.85)   # log2 of the gates in a textbook quantum circuit for one call
def sol(f,b=1.0,lo=0,hi=140):
    if f(E(lo))>b: return None
    for _ in range(50):
        m=(lo+hi)/2
        if f(E(m))<=b: lo=m
        else: hi=m
    return lo
fm=lambda x:'void' if x is None else '%.1f'%(floor(x*10+1e-9)/10)
f2=lambda x:'void' if x is None else '%.2f'%x
# oracle parameters: nu (log2 of the inverse slice density; None = one point a key), k, Q (squeeze table)
O=dict(G=dict(nu=None,k=1,Q=0),K=dict(nu=264,k=1,Q=1),
       H=dict(nu=248,k=3,Q=1))
def eps(o,e): return E(-e)*(1+E(-18)*o['Q'])+(E(35)*p if o['k']==3 else 0)
def Da(C,e=132): o=O['K']; return C*eps(o,e)+C*C*p/2+C*E(-o['nu'])*(1+o['Q'])   # classical, one wallet format
def dl0(o,T,C): return (1+o['Q'])*sqrt(32*E(-o['nu']))*min(T+C,T+sqrt((T+1)*C)) if o['nu'] else 0
def Db(o,T,C,e):
    q=o['k']*(T+C)*p; d0=dl0(o,T,C); D1=4*T*sqrt(q)+4.3*sqrt((T+1)*C*q)
    return d0+D1+(1+2*(d0+D1+sqrt(q)))*(2*T+sqrt(C))*sqrt(eps(o,e))
# recording table: least gates a step with error pl <= 2^-lp on at most 2^(mu+30) qubits
def hsh(a,mu,r,t,s1,k,s):
    lk=lambda ad,w:2*(ad+w)+w
    n1=ceil(max(a-r,0)/64); n2=ceil(min(a,r)/64); w2=t*(mu+s1)+k
    return 2*(n1*lk(64,r)+min(a,r)+n2*lk(64,w2)+t*lk(mu+s1,mu+s)+2*(r+w2+mu+s)), n1*r*E(64)+n2*w2*E(64)+t*(mu+s)*E(mu+s1)
@lru_cache(None)
def tab(mu,a,n,lp,idx=()):
    best=None
    for s in range(0,22):
      for B in range(2,60):
        tB=-s*B-lgamma(B+1)/log(2)
        if tB>-lp-1: continue
        k=lp+3-s; r=mu+lp+5
        for s1 in range(2,26):
            t=ceil((lp+4)/s1); pl=2*(E(mu-r)+E(-s1*t))+E(tB)+E(-s-k)
            if pl>E(-lp): continue
            h,m=hsh(a,mu,r,t,s1,k,s); h+=2*(mu+s)+16*k+2*a+64; W=a+n+k+2
            c=h+B*(4*W+16*k+20)+15*n; m+=B*W*E(mu+s)
            c+=E(s+2)+3*W+2*n
            for a2,w2 in idx:
                h2,m2=hsh(a2,mu,r,t,s1,k,s); W2=w2+k+1; h2+=2*(mu+s)+4*k+2*W2+2*a2+2*n; c+=2*(h2+B*(3*W2+14*k+20)); m+=m2+B*W2*E(mu+s)
            if lg(m)-mu<=30 and (not best or c<best): best=c
        break
    return best
def S(o,mu,lp):
    if o=='G': return tab(mu,1024,1024,lp)
    if o=='H': return tab(mu,774,512,lp,((1024,262),))
    if o=='K': return tab(mu,1336,1600,lp,((1600,1336),))
col=lambda T:(8/3)*min(T,1e100)**3*p
u=E(17.22)
RL=E(50)     # relayed calls, capped
# levels from the top, with the loads that the tower analysis counts; C honest calls, h other honest gates, x gates of decoding.
# w: log2 factor on the items at the upper levels, for the key proofs inside batches; Nr: log2 of the number of key proofs, at 2^13.5 calls and 2^32.2 other gates each
def levels(up,Nr,w=1.5):
    st=[]; m=T.NI+w
    if up:
        st.append(dict(o='G',s=S('G',66,146),two=0,lp=146,C=T.ld('top','c',m)+E(30+T.CHECK['top'][1]),h=T.ld('top','t1',m)+E(30+T.CHECK['top'][2]),x=T.ld('top','t2',m),chi=256))
        st.append(dict(o='H',s=S('H',67,146),two=1,lp=146,C=T.ld('batch','c',m)+RL,h=T.ld('batch','t1',m)+RL*E(T.PER_CALL['batch']),x=T.ld('batch','t2',m),chi=None))
    C=T.ld('leaf','c')+RL+E(Nr+13.5); mu=max(72,ceil(lg(C))+1); lp=max(200,2*ceil(lg(C))+80)   # the last table is sized to the load
    st.append(dict(o='K',s=S('K',mu,lp),two=1,lp=lp,C=C,h=T.ld('leaf','t1')+RL*E(T.PER_CALL['leaf'])+E(Nr+32.2),x=E(12+T.LOAD['leaf']['t2'][0]),chi=None))   # one transaction is decoded
    return st
