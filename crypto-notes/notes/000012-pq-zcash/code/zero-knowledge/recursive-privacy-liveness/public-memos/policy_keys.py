import itertools as I
# r, uw, vr children of members' seeds; a pair is (member,label); closure after up to 2 moves (Corrupt seed, key move on roster)
S='ABC'; subs=[c for k in(1,2) for c in I.combinations(S,k)]
def run(mode):   # mode: whose seed gives the word uw of a pair
    n=leaf=avk=0; ex=None
    for m1,m2 in I.product(subs,repeat=2):
      mem=sorted(set(m1+m2))
      for l2 in(0,1):
        ro=[[(x,0) for x in m1],[(x,l2) for x in m2]]; pairs=sorted(set(ro[0]+ro[1]))
        def opts(p):
            if mode=='same': return [p[0]]
            if mode=='own': return sorted({x for R in ro if p in R for x,_ in R})   # member of a roster that holds the pair
            return mem                                                             # member of any roster
        for uwS in I.product(*[opts(p) for p in pairs]):
          src=dict(zip(pairs,uwS))
          for vr in [((a,0),(b,j)) for a in mem for b in mem for j in(0,1)]:
            mv=[('C',x) for x in mem]+[('K',0),('K',1)]
            for seq in I.product(mv,repeat=2):
              cor=set(); key=set()
              for t,x in seq:
                if t=='C': cor.add(x); key|={i for i in(0,1) if any(y==x for y,_ in ro[i])}
                else: key.add(x)
              r={p for p in pairs if p[0] in cor or any(p in ro[i] for i in key)}
              uw={p for p in pairs if src[p] in cor or any(p in ro[i] for i in key)}
              hv={vr[i] for i in(0,1) if i in key or vr[i][0] in cor}
              n+=1; leaf+=bool(uw-r)
              bad=any(all(p in uw for p in ro[i]) and vr[i] in hv and any(p not in r for p in ro[i]) for i in(0,1))
              avk+=bad
              if bad and not ex: ex=(ro,src,vr,seq)
    return n,leaf,avk,ex
for m in('any','own','same'): print(m,'cases, leaf open without r, avk open without r:',run(m))
