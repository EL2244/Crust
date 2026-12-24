# Random test of the weight inequality in step 7 of Theorem M+, with need decided by label (step 2) or by spot (control).
# It first shows that an anchor height l = lo+64a+b is not always an XOR of a function of a and a function of b;
# Section 5 looks l up in the window's table, together with the root.
import random
# Separability: is l = lo+64a+b the XOR of a table in a and a table in b?
def sep(lo): return all(((lo+64*a+b)^(lo+64*a)^(lo+b)^lo)==0 for a in range(64) for b in range(64))
def sep2(lo): # grid by l mod 4096
    f=lambda p: lo+((p-lo)%4096)
    return all((f(64*a+b)^f(64*a)^f(b)^f(0))==0 for a in range(64) for b in range(64))
print('separable, lo=16k:',[(lo,sep(lo),sep2(lo)) for lo in (4096,4112,4128,4144,4160)])
# Charge inequality fuzz: weight(false)(w-1) <= caught + Psi(false)+Psi(missed)+unfirm*2*D*Stop,
# with hash collisions taken as ideal (no collision or change terms).
up=lambda S:S+-(-S//32)
def So(p):
    S=p
    while up(S)>p:S-=1
    return S
def trial(rng,need):
    pi=[8,33,137]; D=3
    nodes={h:[(h,i) for i in range(rng.randint(1,4))] for h in range(3)}
    conts=[(g,a) for g in range(4) for a in range(4)]
    hdr={l:[rng.choice(conts) if l[0]==0 else rng.choice(nodes[l[0]-1]) for c in range(4)] for h in nodes for l in nodes[h]}
    item={}; seen=set(); seenl=set(); unf=0; live=set()
    for v in range(rng.randint(1,6)):
        firm=rng.random()<.6; top=rng.choice(nodes[2]); par={}; used=set([top]); fr=[top]; L=[]
        while fr:
            l=fr.pop()
            for c in range(4):
                if rng.random()<.35: continue
                ch=hdr[l][c] if firm else (rng.choice(conts) if l[0]==0 else rng.choice(nodes[l[0]-1]))
                key=('c',ch) if l[0]==0 else ch
                if key in used or (l[0]==0 and any(x[0]==ch[0] for x in L)): continue
                used.add(key); par[key]=(l,c)
                if l[0]==0:L.append(ch)
                else: fr.append(ch)
        needed=False
        for ct in L:
            sp={('g',ct[0]),('a',ct[1])}
            new=(not sp<=seen) if need=='spot' else (ct not in seenl)
            seen|=sp; seenl.add(ct); live.add(ct)
            if not new: continue
            needed=True; key=('c',ct)
            while True:
                x=par[key]
                if x in item: item[x]['kids'].append((v,firm,key)); break
                item[x]=dict(v=v,firm=firm,name=key,kids=[(v,firm,key)],par=par.get(x[0]),caught=rng.random()<.15,miss=rng.random()<.15)
                if x[0]==top: break
                key=x[0]
        unf+= needed and not firm
    def true(x):
        it=item[x]
        if not it['firm'] or it['caught']: return False
        p=it['par']
        if p is None: return True
        return item[p]['name']==x[0] and true(p) and not item[p]['miss']
    w=lambda x:pi[x[0][0]]; Ps=lambda x:0 if x[0][0]==0 else So(w(x))
    F=[x for x in item if not true(x)]
    lhs=sum(map(w,F)); rhs=sum(w(x) for x in item if item[x]['caught'])+sum(map(Ps,F))+sum(Ps(x) for x in item if true(x) and item[x]['miss'])
    clean=unf==0 and not any(i['caught'] or i['miss'] for i in item.values())
    tied={i['name'][1] for x,i in item.items() if x[0][0]==0}
    return lhs<=rhs+unf*2*D*548, lhs<=rhs, clean, clean and bool(live-tied)
for need in('spot','label'):
    rng=random.Random(1); r=[trial(rng,need) for _ in range(200000)]
    mode='need by spot (control)' if need=='spot' else 'need by label'
    print(mode,'ineq fails',sum(not a for a,_,_,_ in r),'control (no unfirm charge) fails',sum(not b for _,b,_,_ in r),'clean runs',sum(c for _,_,c,_ in r),'clean with a live content whose phi is never read',sum(d for *_,d in r))
