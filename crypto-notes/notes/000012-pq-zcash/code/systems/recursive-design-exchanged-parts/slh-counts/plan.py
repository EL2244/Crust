# plan.py COPIES : the least-failure stair that a greedy plan fits into COPIES copies of the region; exact union bound of the lanes as laid
import sys,math; from calls import *
nc=int(sys.argv[1]); T=[tail(powc(layer(32,s),22)) for s in range(1,16)]
def plan(n):
    cap=[15]*11+[sum(x>2*p for x in n) for p in range(374)]; free={8:9*nc,4:9*nc,2:9*nc,1:12*nc}; left=cap[:]
    for q in(8,4,2,1):
        while free[q]:
            c=[p for p in range(385) if left[p]>=q]
            if not c: break
            p=max(c,key=lambda p:(left[p],p)); left[p]-=q; free[q]-=1
    if any(left): return None
    t=0
    while free[1]:
        free[1]-=1; t=t%14+1; v=[7,8,6,9,5,10,4,11,3,12,2,13,1,14][t-1]; p=next((i for i,c in enumerate(cap) if c<=v),None)
        if p is None: return None
        cap[p]+=1
    N=[2*sum(c>=s for c in cap[11:]) for s in range(1,16)]; return N,2*sum(cap),math.log2(sum(t[i] for t,i in zip(T,N))),free
print('target bits; slots with room for at least 1, ..., 15 steps; as laid out (the same counts, total steps, log2 of the bound on not fitting, unused pieces), or None if the plan has no room')
for e in range(60,84,2):
    N,x=stair('128f',2.**-e); print(e,N,plan(N))
