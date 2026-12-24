#!/usr/bin/env python3
"""Values and pass rates of the wrapped-response circuit with short masks and with band opening (proofs/band-opening.md, rows 1 and 2 of Table 2).
The rounds and bytes are rough: they count attempts, and field elements ahead of the message alone. gyre/engine.py gives Table 3.

Use: python3 ladder-band-cost.py
"""
import numpy as np
q=8380417;g2=261888;rng=np.random.default_rng(5);N=256
idx=(np.arange(N)[:,None]-np.arange(N)[None,:]);sg=np.where(idx<0,-1,1);idx%=N
short_ok=true_ok=0;T=20000                     # the share of attempts inside the norm bounds that keep 55 hints
for key in range(40):
    t0=rng.integers(-4095,4097,1536)
    for _ in range(T//40):
        c=np.zeros(N,dtype=np.int64);c[rng.choice(N,49,replace=False)]=rng.choice([-1,1],49);C=c[idx]*sg
        d=np.concatenate([C@t0[i*N:(i+1)*N] for i in range(6)])
        v=rng.integers(-261683,261683,1536); short_ok+=((v+9+d>g2)|(v-8+d<=-g2)).sum()<=55
        r=rng.integers(-261691,261692,1536); true_ok+=((r+d>g2)|(r+d<=-g2)).sum()<=55
pz=(1-3136/q)**1280; B=g2-197; F=g2-8
width=np.mean([min(o+q-3136,16*(F+B+1)-w)-max(o+3136,16*(F-B)-w) for o in range(-255,1) for w in range(16)])
p_short=pz*(16*523366/q)**1536*short_ok/T; p_band=pz*(width/q)**1536*true_ok/T; p_stock=0.195355*true_ok/T
common=2830*23+2830*3+4*1536+24*1536+3         # bits and tests of uniform values mod q, dither, rounding of w, spares
short=common+6*1280+1536+2*5635; band=lambda a,b:common+a*1280+b*1536
kappa=(2**23/q)**1280; print("kappa %.3f; distance of released signatures from the stock distribution: at least %.3f from the range of z, at most %.3f"%(kappa,1-((2*523580+1)/(2*524091+1))**1280,1-p_band/(kappa*p_stock)))
for name,p,r,vals in (("short masks",p_short,2,short),("band 15, 13",p_band,3,band(15,13)),("band 15, 12",p_band,3,band(15,12))):
    print(name,"values",vals,"pass %.3f"%p,"thousand values a signature",round(vals/p/1000),"rounds after the message at 1, 2, 4, 8 attempts at once",[round(float(2+r/(1-(1-p)**w)),1) for w in (1,2,4,8)])
el=23/8; forms=((short,p_short),(band(15,13),p_band))
for t,n,f in ((3,5,1),(17,25,8),(67,100,33)):    # rows dealt to m - f - 2 parties, and one part of each product from 2f + 1 of m
    m=min(n,2*t-f-1); print("coordinator-run engine, %d of %d: MB a signature offline, short %.1f, band %.1f"%(t,n,*[(v/(m-f)*(m-f-2)+(v+1536)*(2*f+1)/m)*el/p/1e6 for v,p in forms]))
w=4; print("four attempts at once, 17 of 25: MB short %.1f, band %.1f"%tuple((v/17*15+(v+1536)*17/25)*el*w/(1-(1-p)**w)/1e6 for v,p in forms))
