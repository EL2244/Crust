#!/usr/bin/env python3
# Counts for narrow, disjoint lists: which pairs of lengths merge under the rank rule, and generations needed by rising ranks
W=1800
lg=lambda n:(n-1).bit_length()
def rk(s): return 5 if s==1 else 16 if s>W else min(16,6+lg(-(-s//4)))
def merges(ins):  # lone stamps enter through gathers; list stamps must pass the Kraft test at the output's rank
    r=rk(sum(ins)); lone=ins.count(1); ls=[rk(x) for x in ins if x>1]
    if r==6: return not ls
    ls+=[6]*(-(-lone//4))
    return all(x<r for x in ls) and sum(2**x for x in ls)<=2**r
for top in (W,500):
    for car in (0,1):
        P=[(a,b) for a in range(2,top) for b in range(2,min(a,top-car-a)+1)]
        print('unordered pairs of lists, sum up to',top,'carrier',car,'cannot merge: %.1f%%'%(100*sum(not merges([a,b]+[1]*car) for a,b in P)/len(P)))
P=[(a,b) for a in range(2,513) for b in range(2,a+1) if 7<=rk(a)==rk(b)<=13]
print('pairs of one rank 7 to 13:',len(P),'; merge with a carrier:',sum(merges([a,b,1]) for a,b in P))
print('lengths 2 to 1,799 that take one more word:',[a for a in range(2,W) if merges([a,1])])
print('300 + 260:',merges([300,260]),'; 600 + 400:',merges([600,400]))
s,J=500,42; g=s.bit_length()-1
print('s',s,'J',J,'generations: doublings at every anchor',(J+1)*(g+1),'; doublings then lifts',g+1+J)
print('500 held stamps, 2,000 words in all: weight below',(2000+3*500)//2,'of',2**13)
