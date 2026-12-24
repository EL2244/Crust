# anchor_index.py: random schedules of branches that move timing; cited anchors against the epoch index in their header
import random,bisect
def ep(E,h): return bisect.bisect_right(E,h)
def mk(rng,keep,h0,g,L,H):
    E=[x for x in keep if x<h0]; last=E[-1] if E else 0
    while last<H:
        nx=max(last+g+L+rng.randrange(0,6),h0+ (0 if rng.random()<.3 else rng.randrange(0,4)))
        E.append(nx); last=nx
    return E
tot=bad1=bad2=cx=cxt=0
for s in range(40000):
    rng=random.Random(s); H=90
    nb=rng.choice([2,3,4]); hs=[0]+sorted(rng.sample(range(3,70),nb-1))
    R=[];E=[];dep=0
    for i,h0 in enumerate(hs):
        if i and rng.random()<.3: g,L,E2=R[-1][0],R[-1][1],R[-1][2]
        else:
            g,L=rng.randrange(0,7),rng.randrange(1,12); E2=mk(rng,R[-1][2] if R else [],h0,g,L,H+40)
        if i and rng.random()<.25: dep+=1
        R.append((g,L,E2,dep))
    br=lambda h: bisect.bisect_right(hs,h)-1
    idx=lambda i,l: ep(R[i][2],max(l-R[i][0],0))
    true=lambda h: ep(R[br(h)][2],h)
    def rule(b,l):
        for i in range(1,b+1):
            if R[i]!=R[i-1]:
                f0=true(hs[i]-1)
                if idx(i,l)<f0 or idx(i-1,l)<f0: return False
                if l<hs[i]:
                    if R[i][3]!=R[i-1][3]: return False
                    if not all(l<=hs[i]<l+R[k][1] for k in range(br(l),i)): return False
        return True
    for h in range(H):
        b=br(h); g,L,E2,d=R[b]
        for l in range(max(0,h-L+1),h+1):
            e=idx(b,l); p=1 if ep(E2,l+L-1)>e else 0
            hd=br(l)   # header of block l-1 reads anchor l by block l's rules
            same=(idx(hd,l)==e and R[hd][3]==d)
            if rule(b,l):
                tot+=1
                if not same: bad1+=1
                if not (e<=true(h)<=e+p): bad2+=1
                if e and not R[-1][2][e-1]<=l: bad2+=1
            else:
                cxt+=1
                if not same: cx+=1
print("cited",tot,"header differs",bad1,"window fails",bad2,"| barred by the rule on anchors",cxt,"header differs there",cx)
