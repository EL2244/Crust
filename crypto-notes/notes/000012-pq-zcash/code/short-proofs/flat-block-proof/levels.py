#!/usr/bin/env python3
# The level lists: every entry of shapes.txt, counted by rounds.py. README.md explains the output.
# The opening is counted. The front is fitted: 13,021 bytes at 16 slots, 485 more for each doubling, and 436 fewer for sets A and U.
import os; import rounds as C; from math import sqrt
def shapes():
    for ln in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'shapes.txt')):
        a=ln.split()
        if a[0]!='#': lam,pl,sl=map(int,a[:3]);yield lam,pl,sl,float(a[3]),sl//16*(-(-pl>>10))<<9,[tuple(map(int,x.split(','))) for x in a[4].split('|')],a[4]
bud=lambda n:.21 if n<=16 else .42 if n<=32 else .8 if n<=64 else 3.81 if n<=128 else 2.57 if n<=256 else 5.44 if n<=512 else 11.14
def count(lam,k0,S):
    B,T,_=C.tower(lam,k0,S,None,0);w=min(C.steps(lam).values());o=[]
    for s in S:
        x=C.inner(lam,*s) if len(s)>6 else C.last(lam,*s);w=min(w,*x['bits'].values());o.append(' '.join(str(x[k]) for k in (('A','a','j','D','j1') if len(s)>6 else ('A','r','p','gz'))))
    return B,T,int(100*w)/100,o
if __name__=='__main__':
    print("Level = w,nu,H,l,t,bits at points,folds,tau',bits at the hand-down; last w,nu,H,l,t,bits. Then A, a, j, D, j1 (last A, r, p, bits at zeta). KB with front (mean); model s; least bits; a over Johnson at level 0, %.")
    SETS={(134,72411):('W, 3,163 calls',0),(133,43391):('A',436),(133,32866):('U',436),(133,58034):('A with SLH-DSA-128f, 2,579 calls',436)};main=lambda r:r[:2] in SETS and r[3]==bud(r[2])
    for (lam,pl),(nm,cb) in SETS.items():
        print('## %s, %d places, 2^-%d'%(nm,pl,lam));V={}
        for _,_,n,_,k0,S,z in (r for r in shapes() if r[:2]==(lam,pl) and main(r)):
            B,T,w,o=count(lam,k0,S);V[n]=B+13021+485*(C.cl(n)-4)-cb;x=C.inner(lam,*S[0]);print('%d: %s; %s; %.1f KB, %.2f s, %.2f, %.2f'%(n,z,'; '.join(o),V[n]/1e3,T,w,100*(x['a']/sqrt(S[0][3]*x['k'])-1)),flush=True)
        L=[n for n in sorted(V) if n>=256];print('share at fill varying (257-1,024): %.0f B'%(sum((b-a)*V[b] for a,b in zip(L,L[1:]))/sum(range(257,1025))))
    print('## other cells: bits places slots seconds : opening B, model s, least bits ; shape')
    for lam,pl,n,T,k0,S,z in (r for r in shapes() if not main(r)): print(lam,pl,n,T,': %d, %.2f, %.2f ;'%count(lam,k0,S)[:3],z,flush=True)
