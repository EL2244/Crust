#!/usr/bin/env python3
"""A check of Lemma 2(a) of proofs/adaptive-graupel.md: three honest parties at the lock's widths, two of which fall.

Run: python3 adaptive-graupel-chain.py
The control takes the weights 1/m, and must fail.
"""
from decimal import Decimal as D, getcontext
import math, random
getcontext().prec=60
PI=D('3.14159265358979323846264338327950288419716939937510582097494459')
def phi(s,x): return (-(x*x)/(2*s*s)).exp()/(s*(2*PI).sqrt())
def ns(s,c):  # Poisson form of sum_y phi_s(y-c)
    t=D(1)
    for j in (1,2,3):
        t+=2*(-2*PI*PI*s*s*j*j).exp()*D(math.cos(2*math.pi*j*float(c%1)))
    return t
def DG(s,c,y): return phi(s,y-c)/ns(s,c)
s=D('4.250945'); v=D('1.5')*2048/769
sk=lambda m:(m*s*s-v*v).sqrt()
def sim(c,R,y1,y2,wrong):
    tot=D(0); h=D('0.25'); tau=sum(c)
    for t in range(-400,401):
        V=t*h; N=R-(tau+V)
        a3=(s*s/sk(3)**2) if not wrong else D(1)/3
        a2=(s*s/sk(2)**2) if not wrong else D(1)/2
        p=phi(v,V)*DG(sk(3),tau+V,R)*DG(s*sk(2)/sk(3),c[0]+N*a3,y1)
        N2=N-(y1-c[0]); p*=DG(s*sk(1)/sk(2),c[1]+N2*a2,y2); tot+=p*h
    return tot
random.seed(1)
for wrong in (False,True):
    worst=D(0)
    for _ in range(12):
        c=[D(random.uniform(-3,3)) for _ in range(3)]
        y=[D(round(float(x)+random.gauss(0,4.25))) for x in c]
        real=DG(s,c[0],y[0])*DG(s,c[1],y[1])*DG(s,c[2],y[2])
        worst=max(worst,abs(sim(c,sum(y),y[0],y[1],wrong)/real-1))
    print('control (weights 1/m)' if wrong else 'lemma', 'largest |ratio-1| = 2^%.1f'%math.log2(float(worst)), 'PASS' if worst<D(2)**-52 else 'FAIL')
