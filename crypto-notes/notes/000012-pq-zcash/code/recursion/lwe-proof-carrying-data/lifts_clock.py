# Exhaustive checks of lifts, the nest rule, the clock and block rounding.
import itertools
from counter import rk,minus,adm
n=f=mx=0; up=0
for L in range(1,9):
    for t in range(1,1<<L):
        n+=1; f+= not adm(t-1,t,L)
        for s in range(1<<L):
            if adm(s,t,L) and s>=t: up+=1
        for s in range(1,t):
            b=(s^t).bit_length()-1; cur=s; nxt=(t>>b)<<b; k=0
            while True:
                n+=1; k+=1; f+= not adm(cur,nxt,L); cur=nxt
                if cur==t: break
                nxt=cur|(1<<((t^cur).bit_length()-1))
            mx=max(mx,k-L)
print('lifts checks',n,'fail',f,'max(steps-L)',mx,'admissible s>=t',up)
# descent invariant: any chain t0<<t, t_{s+1} <=_b t_s- ends in a subset of t- of rank > rk(t)
n=f=0
for L in range(1,7):
    for t in range(1,1<<L):
        i=rk(t,L)
        for t0 in range(1<<L):
            if adm(t0,t,L):
                s=t0
                while True:
                    if rk(s,L)>=i: n+=1; f+= (s&~minus(t)!=0) or rk(s,L)==i
                    if s==0: break
                    s=(s-1)&t0
print('nest rule',n,'fail',f)
n=f=c0=c1=0
for lam in range(2,5):
    for m in range(1,1<<min(8,1<<lam)):
        P={x for x in range(1<<lam) if m>>(x%8)&1}
        for u in P:
            for t in range(1,1<<lam):
                frames=[(0,None)] if t==1 else []
                if t>=2: frames.append((1,t-1))
                for mm,t1 in frames:
                    link=(mm==0) or (t1 not in P)
                    bad=lambda x:x>u
                    d=lambda lk: lk and bad(t) and not(mm==1 and bad(t1) and adm(t1,t,lam))
                    if u>=1: n+=1; f+=d(link); c1+=d(True)
                    else: c0+=d(link)
print('clock descent',n,'fail',f,'controls: no f-test',c1,'u=0',c0)
n=f=cnt=ex=ctl=0
for q in (16,32,64):
    rd=lambda x:int(q//4<=x%q<3*q//4)
    for B in range(0,q//8):
        good=[len({rd(x+e) for e in range(-B,B+1)})==1 for x in range(q)]
        cnt+= good.count(False)!=4*B
        for l in (1,2,3):
            if q>4*l*B and q**l<=40000:
                for b in itertools.product(range(q),repeat=l):
                    z=next((z for z in range(q) if all(good[(x+z)%q] for x in b)),None)
                    if z is None: ex+=1; continue
                    for x in set(b):
                        for mu in (0,1):
                            for e in range(-B,B+1):
                                Sa=(mu*q//2+e-x)%q
                                n+=1; f+= (rd(x+z)^rd(z-Sa))!=mu; ctl+= (rd(x)^rd(-Sa))!=mu
print('block rounding',n,'fail',f,'count!=4B',cnt,'no z',ex,'control z=0',ctl)
