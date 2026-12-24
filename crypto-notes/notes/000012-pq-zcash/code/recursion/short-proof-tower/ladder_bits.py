# Quantum bits and floors of the tower at depths 1, 2, 3 under the loads of tower_ladder.py; a floor is log2 of the bound at a budget of 2^30 calls.
# Gate prices of one hash call: the textbook count g0 (sc = 0), and two guesses at its least cost: 0.75 g0 for both BLAKEs and 0.9 g0 for Keccak-f (sc = FP, the first price), and g0/4 (sc = 2, the low price).
import os,sys; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../shared/tower-ladder'))
import tower_ladder as L
from tower_ladder import E,bits,amp,log2
FP=dict(G=-log2(.75),B=-log2(.75),H=-log2(.75),K=-log2(.9))
print('s_h(G)',L.sh(1024,66,216,10,19,8,138))
for hist in (0,1):
    for ci in (0,1): print('hist',hist,'cipher',ci,[[bits(d,hist,ci,sc) for sc in (0,FP,2)] for d in (1,2,3)])
    print(' floor',[['%.2f'%log2(amp(30,d,hist,1,sc)) for sc in (0,FP,2)] for d in (1,2,3)])
def steps(rows,**k):   # the most steps that each level's table must hold at the budgets above
    m={}
    for r in rows:
        if bits(*r,**k)!='void':
            for o,v in L.STEPS.items(): m[o]=max(m.get(o,0),v)
        L.STEPS.clear()
    return {o:'%.2f'%v for o,v in m.items()}
ROWS=[(d,1,ci,sc) for d in (1,2,3) for ci in (0,1) for sc in (FP,2)]
print('log2 of the steps at each level, with history',steps(ROWS))
for t in (2,8,16,64): print('made a block',t,[[[bits(d,h,ci,sc,tops=t) for ci in (0,1)] for sc in (FP,2)] for h in (0,1) for d in (2,3)])
for h in (0,1): print('two untagged shapes (2 eps, 2 eta), hist',h,[[bits(d,h,ci,sc,k2=1) for sc in (0,FP,2)] for ci in (0,1) for d in (1,2,3)],['%.2f'%log2(amp(30,d,h,1,sc,k2=1)) for d in (1,2,3) for sc in (0,2)])
# callers of the cipher, if the reduction pays e = 2 g0 or 4 g0 for a call to the background cipher, in place of e = g (Theorem 3)
print('e = 2 g0, 4 g0',[[[bits(d,h,1,sc,em=m) for m in (2,4)] for sc in (FP,2)] for h in (0,1) for d in (1,2,3)])
print('g0/8',[[bits(d,h,ci,3) for d in (1,2,3)] for h in (0,1) for ci in (0,1)],'floors',[['%.2f'%log2(amp(30,d,h,1,3)) for d in (1,2,3)] for h in (0,1)])
print('history, two shapes: floors at the first price, g0/4',[['%.2f'%log2(amp(30,d,1,1,sc,k2=1)) for sc in (FP,2)] for d in (1,2,3)])
print('depth 3, history, g0/4, cipher: tops a block 1 to 8',[bits(3,1,1,2,tops=n) for n in range(1,9)])
for L.XH in (50,56,57,58,60): print('history t2',L.XH,[[bits(d,1,ci,sc,k2=k) for d in (1,2,3) for ci in (0,1) for sc in (FP,2)] for k in (0,1)],['%.2f'%log2(amp(30,d,1,1,sc)) for d in (1,2,3) for sc in (FP,2)])
L.XH=None
for L.CAP in (10,8): print('decoding cap',L.CAP,'depth 3, history, cipher, g0/4',bits(3,1,1,2))
for s in (24,26,27,18.67): L.S['H']=(s,s); print('history table',s,[bits(d,1,ci,sc) for d in (1,2,3) for ci in (0,1) for sc in (FP,2)])
# caps lifted: A pays a gate for each bit checked, out of its first budget t0; a last leaf table at rho = 2^-170
def uncapped(T,depth,hist,ci,sc,first=1,**k):
    t0=E(T+17.22-(sc['K'] if sc is FP else sc))
    def lad(depth,hist,tops=1,k2=0):
        R=[]
        for o,e,lp,c,t1,t2,cap in L.flat(depth,hist,tops,k2):
            u={'G':('seal','top')[depth-2],'B':'batch','K':'leaf'}.get(o)
            if u and not (o=='G' and first): b,cc,gg=L.CHECK[u]; n=t0/E(b); c+=n*E(cc); t1+=n*E(gg)
            if o=='K': lp=146 if hist else 170
            R.append((o,e,lp,c,t1,t2,cap))
        return R
    L.lad=lad; return amp(T,depth,hist,ci,sc,**k)
L.amp=uncapped
for first in (1,0): print('first cap kept' if first else 'no cap',[[[bits(d,h,ci,sc,first=first) for sc in (FP,2)] for d in (1,2,3)] for h in (0,1) for ci in (0,1)],'history, two shapes, cipher',[[bits(d,1,1,sc,first=first,k2=1) for sc in (FP,2)] for d in (1,2,3)])
print('log2 of the steps of the last table, no history, no cap',steps([(1,0,1,2),(1,0,1,FP)],first=0))
L.amp=amp
L.graded(160)
print('graded',160,[[bits(d,1,ci,sc,k2=1) for sc in (FP,2)] for d in (2,3) for ci in (0,1)],'floors',['%.2f'%log2(amp(30,d,1,1,sc,k2=1)) for d in (2,3) for sc in (FP,2)],'2, 8 tops',[bits(3,1,1,2,k2=1,tops=t) for t in (2,8)])
print('log2 of the steps at each level, graded',steps(ROWS[4:],k2=1))
