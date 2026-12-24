"""The swap of the surviving signer, by exact enumeration (proofs/cores-adaptive.md, section 3).

Run:  python3 engine_adaptive_swap.py

Part 1 plays terms, cells, low parts and voids modulo 7, with three signers among five holders, two falls in each order, and the block
shown at the end. It compares a solver on a true sample with the real game, on the views in which the signer that never falls sent cells.
Part 2 plays the plain form modulo 3, with two signers among three holders: masks are taken over when the difference closes, and a signer
falls before, between or after the notes of the link. The difference may be false, the note of the fallen signer may change, and the two
signers may get different coins (split). The tree of the link is one ideal row, and folds are not run.
"""
import itertools
import sys

import numpy as np

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def grid(*ms):
    return [a.ravel().astype(np.int32) for a in np.meshgrid(*[np.arange(m) for m in ms], indexing="ij")]


# Part 1
q,G=7,3
inv=lambda a: pow(a%q,q-2,q)
S=[1,2,3]
L={j:np.prod([ (-i)*inv(j-i)%q for i in S if i!=j])%q for j in S}
U=[4,5]
phi={j:((j-4)*(j-5)*inv(20))%q for j in S}
def cell(d): return np.where(d==q-1,2,d//G)      # 2 = void
def key(c,p1,s1,w1,ra,rb,s2,w2,rc,xi):
    k=(c[1]*3+c[2])*3+c[3]
    for v,m in ((s1,q),(w1,2),(ra,q),(rb,q),(s2,q),(w2,2),(rc,q),(xi,q)): k=k*m+v
    return k
NB=27*q*2*q*q*q*2*q*q
def real(p1,p2):
    p3=6-p1-p2; ks=[]
    a,b,w1,w2,w3,r12,r13,r23=grid(q,q,2,2,2,q,q,q)
    w={1:w1,2:w2,3:w3}; r={(1,2):r12,(1,3):r13,(2,3):r23}
    e=lambda i,j: r[(i,j)] if i<j else (-r[(j,i)])%q
    for xi in range(q):
        s={j:(-L[j]*(xi+a*j+b*j*j))%q for j in S}
        d={j:(w[j]+s[j]+sum(e(j,i) for i in S if i!=j))%q for j in S}
        c={j:cell(d[j]) for j in S}
        k=key(c,p1,s[p1],w[p1],e(p1,p2),e(p1,p3),s[p2],w[p2],e(p2,p3),xi)
        ks.append(k)
    cnt=np.bincount(np.concatenate(ks),minlength=NB)
    return cnt/cnt.sum()
def solver(p1,p2,rule,swap_e=True,swap=True):
    # rule 'mend': survivor among non-voiders; 'zero': output 0 at any honest void
    p3=6-p1-p2; ks=[]; tot=0
    a,b,w1,w2,w3,d1,d2,d3=grid(q,q,2,2,2,q,q,q)
    for ws,es,ra in itertools.product(range(2),range(G),range(q)):
      for xi0 in (3,):   # one dummy residue is enough, since the move overwrites it
        w={1:w1.copy(),2:w2.copy(),3:w3.copy()}; d={1:d1.copy(),2:d2.copy(),3:d3.copy()}
        c={j:cell(d[j]) for j in S}; nv={j:c[j]!=2 for j in S}
        def least(hon):
            h=np.zeros_like(a)
            for j in reversed(hon): h=np.where(nv[j],j,h)
            return h
        h=least(S); ok=h>0
        if rule=='zero': ok=nv[1]&nv[2]&nv[3]
        tgt=np.zeros_like(a)
        for j in S: tgt=tgt+np.where(h==j, ws-(G*c[j]+es), w[j]-d[j])
        tgt%=q
        D=(tgt-xi0)%q
        s={j:(-L[j]*(xi0+a*j+b*j*j+D*phi[j]))%q for j in S}
        hon=list(S); shown={}
        for p in (p1,p2):
            hon=[j for j in hon if j!=p]
            nx=least(hon); fall=(h==p)
            ok=ok&~(fall&(nx==0))
            if swap:
              for j in hon:
                m=fall&(nx==j)
                wp=np.where(m,w[j],w[p]); w[j]=np.where(m,w[p],w[j]); w[p]=wp
                if swap_e:
                    ep,ej=d[p]-G*c[p],d[j]-G*c[j]
                    d[p],d[j]=np.where(m,G*c[p]+ej,d[p]),np.where(m,G*c[j]+ep,d[j])
            h=np.where(fall,nx,h)
            shown[p]=(s[p],w[p].copy(),(d[p]-w[p]-s[p])%q)
        rb=(shown[p1][2]-ra)%q
        rc=(shown[p2][2]+ra)%q
        k=key(c,p1,shown[p1][0],shown[p1][1],np.full_like(a,ra),rb,shown[p2][0],shown[p2][1],rc,tgt)
        ks.append(k[ok]); tot+=len(a)
    return np.bincount(np.concatenate(ks),minlength=NB)/tot
idx=np.arange(NB)//(NB//27); cc={1:idx//9,2:(idx//3)%3,3:idx%3}
print("1. Terms, cells and voids: largest sum of differences of masses over the six orders of falls (two orders for the controls)")
gap = {}
for p1, p2 in itertools.permutations(S, 2):
    R = real(p1, p2)
    on = cc[6 - p1 - p2] != 2
    for name, kw in (("rule", dict(rule="mend")),) if (p1, p2) not in ((1, 2), (2, 1)) else (("rule", dict(rule="mend")), ("zero", dict(rule="zero")), ("low", dict(rule="mend", swap_e=False)), ("none", dict(rule="mend", swap=False))):
        gap[name] = max(gap.get(name, 0), float(np.abs(R - solver(p1, p2, **kw))[on].sum()))
check("the survivor is the least honest signer that sent cells: %.3f" % gap["rule"], gap["rule"] < 1e-9)
check("control, the solver gives up at any honest void: %.3f" % gap["zero"], gap["zero"] > 0.1)
check("control, low parts are not swapped: %.3f" % gap["low"], gap["low"] > 0.1)
check("control, nothing is swapped: %.3f" % gap["none"], gap["none"] > 0.1)


# Part 2
p=3
v1,v2,vs,mu1,mu2a,mu2b,xh,xe,nu1,nu2a,nu2b,ro1,ro2a,ro2b,lam=grid(2,2,2,2,2,2,p,p,p,p,p,p,p,p,p)
# a = piece at {1} (stays hidden), b = piece at {3} (shows at the fall)
def run(game,err,split,when,note,piece='b',chi='mend',repair=True):
    V1,V2,M1,M2a,M2b,N1,N2a,N2b,R1,R2a,R2b=[x.copy() for x in (v1,v2,mu1,mu2a,mu2b,nu1,nu2a,nu2b,ro1,ro2a,ro2b)]
    xi=(xh+xe)%p
    a1=V1^M1; a2=V2^M2a^M2b; n1=(N1-R1)%p; n2=(N2a+N2b-R2a-R2b)%p
    gen=(V1+V2-xi)%p
    D={'real':gen,'swap':(vs+V2-xi)%p,'noswap':(vs+V2-xi)%p,'star':(V1+vs-xi)%p}[game]
    delta=(D-gen)%p; Ds=(D+err)%p
    l1=(lam+split)%p
    sent1=when in('n1','both'); sent2=when in('n2','both')
    e1=(l1*V1-N1)%p if sent1 else None
    e2=(lam*V2-N2a-N2b)%p if sent2 else None
    if game=='swap':
        W1,W2=V2.copy(),V1.copy()
        M1=M1^V1^W1
        if piece=='a': M2a=M2a^V2^W2
        else: M2b=M2b^V2^W2
        if repair:
            if sent1: d=(l1*(W1-V1))%p; N1=(N1+d)%p; R1=(R1+d)%p
            if sent2:
                d=(lam*(W2-V2))%p
                if piece=='a': N2a=(N2a+d)%p; R2a=(R2a+d)%p
                else: N2b=(N2b+d)%p; R2b=(R2b+d)%p
        V1,V2=W1,W2
    if not sent2: e2=(lam*V2-N2a-N2b)%p
    true1=(lam*V1-N1)%p
    E1={'true':true1,'cancel':(true1+lam*err)%p,'assent':(e1 if sent1 else true1),'plus':((e1 if sent1 else true1)+1)%p}[note]
    w1=M1^a1; w2=M2a^M2b^a2
    eps1=(lam*w1-E1-(R1+n1))%p; eps2=(lam*w2-e2-(R2a+R2b+n2))%p
    K=((eps1!=0)|(eps2!=0)).astype(np.int64)
    Dl=(N1+N2a+N2b+E1+e2-lam*(Ds-delta+xi))%p
    gap=(w1+w2-(Ds-delta+xi))%p
    F=(Dl!=0) if (game=='real' or chi=='mend') else ((Dl!=0)|(gap!=0))
    k=np.zeros_like(v1)
    for v,m in ((a1,2),(a2,2),(n1,p),(n2,p),(D,p),(lam,p),(e1 if sent1 else 0*v1,p),(e2,p),(V1,2),(M1,2),(M2b,2),(N1,p),(N2b,p),(R1,p),(R2b,p),(xe,p),(K,2),(F.astype(np.int64),2),(xi,p)): k=k*m+v
    return np.sort(k)
def l1(a, b):
    if np.array_equal(a, b):
        return 0.0
    u = np.union1d(a, b)
    count = lambda x: np.searchsorted(x, u, "right") - np.searchsorted(x, u, "left")
    return float(np.abs(count(a) - count(b)).sum()) / (2 * len(a))


worst = {}
games = (("swap b", dict(game="swap")), ("swap a", dict(game="swap", piece="a")), ("from start", dict(game="star")))
controls = (("printed chi", dict(game="swap", chi="gap")), ("no swap", dict(game="noswap")), ("no repair of nu", dict(game="swap", repair=False)))
for err, split, when, note in itertools.product((0, 1), (0, 1), ("D", "n1", "n2", "both"), ("true", "cancel", "assent", "plus")):
    if split and when in ("D", "n2"):
        continue
    R = run("real", err, split, when, note)
    for name, kw in games + controls:
        kw = dict(kw)
        d = l1(R, run(kw.pop("game"), err, split, when, note, **kw))
        worst[name, split] = max(d, worst.get((name, split), 0))
print("2. The plain form: largest distance to the real game over false differences, split coins, times of the fall and changed notes (controls: on one coin; on split coins)")
for name, text in (("swap b", "the swap, repaired in a piece that shows"), ("swap a", "the swap, repaired in a piece that stays hidden"), ("from start", "the last survivor, taken over from the start")):
    check("%s: %.3f" % (text, max(worst[name, 0], worst[name, 1])), max(worst[name, 0], worst[name, 1]) < 1e-9)
for name, text in (("no swap", "nothing is swapped"), ("no repair of nu", "the sums of the link are not repaired"), ("printed chi", "the check reads gaps in place of the tested wire")):
    check("control, %s: %.3f; %.3f" % (text, worst[name, 0], worst[name, 1]), min(worst[name, 0], worst[name, 1]) > 0.1)
sys.exit(1 if bad else 0)
