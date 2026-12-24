# Exact counts: the coupling of places, a bound on breaks, anchors an epoch, and naming of notes by place or by role.
import itertools
from collections import Counter
from fractions import Fraction as F
# coupling of places: pair of plans with n actions, i_b spends; moves: R (first epoch), S (second epoch, needs i0==i1), O(t0,t1)
def law(n,i,seq,b):
    c=Counter()
    for p in itertools.permutations(range(n)):  # p[action]=place; actions 0..i-1 spend
        v=[];rel=False;pend=[]
        for m in seq:
            if m[0]=='O':
                if rel: v.append(p[m[1+b]])
                else: pend.append(m[1+b]); v.append(None)
            elif m[0]=='R': rel=True; v.append(tuple(p[t] for t in pend))
            else: v.append(tuple(sorted(p[t] for t in range(i))))
        c[tuple(v)]+=1
    return c
tot=bad=0; split=0; tried=0
for n in range(1,6):
  for i0 in range(n+1):
    for i1 in range(i0,n+1):
      for k in range(0,min(n-i0,n-i1,3)+1):
        for a in itertools.permutations(range(i0,n),k):
          for b in itertools.permutations(range(i1,n),k):
            if a!=tuple(sorted(a)): continue
            ops=[('O',x,y) for x,y in zip(a,b)]
            for r in range(k+1):
              for s in [None]+list(range(r,k+1)):
                seq=ops[:r]+[('R',)]+(ops[r:] if s is None else ops[r:s]+[('S',)]+ops[s:])
                eq=law(n,i0,seq,0)==law(n,i1,seq,1)
                if s is None or i0==i1: tot+=1; bad+=not eq
                else: tried+=1; split+=not eq
print('legal sequences',tot,'unequal',bad,'| second epoch with i0!=i1',tried,'unequal',split)
print('Q bound',[q for q in range(1,8) if F(q*(q-1),2)+2*q<=q*q])
# anchors an epoch, lifts between first anchors, all small E,L
ok=True
for E in (1,2,4,8,16):
  for L in range(E):
    ep=lambda l:max(l-1-L,0)//E
    cnt=Counter(ep(l) for l in range(0,8*E+L+2))
    ok&=all(cnt[e]<=2*E for e in range(7))
    first={e:min(l for l in range(0,9*E+L+2) if ep(l)==e) for e in range(8)}
    ok&=all(first[e]>=e*E for e in range(8))
print('anchors fit, first anchors read closed files',ok)
# exact law of views when notes are named by place or by role: two outputs of values 1, 2, no spends, uniform orders
def named(side, by):
    d={}
    for o0 in itertools.permutations([1,2]):
        for o1 in itertools.permutations([1,2]):
            if by=='place': p=(0,1)                      # Open(place 0) paired with Open(place 1)
            else: p=(o0.index(1),o1.index(1))            # Open(the output of value 1), both sides
            v=(o0[p[0]],o1[p[1]])
            view='stop' if v[0]!=v[1] else (v[0],p[side]) # value, place of the shown psi in the release
            d[view]=d.get(view,0)+F(1,4)
    return d
for by in ('place','role'):
    a,b=named(0,by),named(1,by)
    print('named by',by,'distance', sum(abs(a.get(k,0)-b.get(k,0)) for k in set(a)|set(b))/2)
