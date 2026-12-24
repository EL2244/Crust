#!/usr/bin/env python3
"""Find inputs that need many divsteps (the witnesses of NistP/Inversion/CountLower.lean).

    slow_inputs.py RULE N L LO WIDTH [zero|unit]       e.g.  slow_inputs.py half 1199 1.35108 0 300 zero

Every small end state is run backwards (a backward step has no parity condition); of the predecessors the WIDTH
states are kept that need the smallest start, as measured by the convex hull of all states reachable in j steps.
Prints the smallest f found with LO f <= g <= f and g != 0 (zero) or |f| >= 3 (unit) after N steps.
"""
import sys, math, numpy as np
from polygons import *
name=sys.argv[1]; rule=RULES[name]; n=int(sys.argv[2]); L=float(sys.argv[3]); lo=float(sys.argv[4]); W=int(sys.argv[5]); mode=sys.argv[6] if len(sys.argv)>6 else 'zero'
D=12; P=len(rule); e=1e-9
H=[{0:hull([(1,lo),(1,1),(e,e),(e,-e)])}]
for j in range(n):
    s,t,i,o=rule[j%P]; nx={}
    for y,h in H[-1].items():
        for x,z in h:
            nx.setdefault(y+i,[]).append((L*x,L*z/2))
            if y>=0: nx.setdefault(-y-o,[]).append((L*z,L*(z+sg(s)*x)/2))
            else: nx.setdefault(y+i,[]).append((L*x,L*(z+sg(t)*x)/2))
    H.append({y:hull(v+[(e,e),(e,-e)]) for y,v in nx.items() if abs(y)<=D})
S=[{y:np.array(slabs(h)) for y,h in Hj.items()} for Hj in H]
if mode=='zero': cur={(y,1,g) for y in range(-D,D+1) for g in (1,-1,2,-2)}
else: cur={(y,f,g) for y in range(-D,D+1) for f in (3,5) for g in (1,-1,2,-2,4,-4)}
for j in range(n-1,-1,-1):
    s,t,i,o=rule[j%P]; by={}
    for y,f,g in cur:
        c=[(y-i,f,2*g)]
        if y-i<0: c.append((y-i,f,2*g-sg(t)*f))
        if -y-o>=0: c.append((-y-o,sg(s)*(2*g-f),f))
        for y2,f2,g2 in c:
            if f2<0: f2,g2=-f2,-g2
            if y2 in S[j]: by.setdefault(y2,set()).add((f2,g2))
    allc=[];sc=[]
    sh=max(0,max(max(abs(f).bit_length(),abs(g).bit_length()) for v in by.values() for f,g in v)-200)
    for y,v in by.items():
        v=list(v); a=np.array([(float(f>>sh),float(g>>sh)) for f,g in v]); m=np.abs(a@S[j][y].T).max(axis=1)
        allc+=[(y,f,g) for f,g in v]; sc.append(m)
    sc=np.concatenate(sc); idx=np.argsort(sc)[:W]; cur={allc[k] for k in idx}
ok=sorted((f,g) for y,f,g in cur if y==0 and lo*f<=g<=f)
f,g=ok[0]
def run(f,g,n):
    y=0
    for k in range(n):
        s,t,i,o=rule[k%P]
        if g%2==0: y,g=y+i,g//2
        elif y>=0: y,f,g=-y-o,g,(g+sg(s)*f)//2
        else: y,g=y+i,(g+sg(t)*f)//2
    return y,f,g
print(name,mode,n,'log2 f',round(math.log2(f),4),run(f,g,n),hex(f),hex(g))
