# Exhaustive small cases of the quorum modes (argument N). Numbers wrap at N. Hashes are free terms, so a witness is a tuple of numbers tied by equalities.
import itertools as I, sys
from wallet import *
def ringcase(N,r,t,c,S,off=()):
    "can places S alone pass every cell of a ring of c cells, one of them the victim's? A cell is the thief's (narrow, free blind) or the victim's."
    P=Par(off=off,rows=[Row(au='spread',r=r,tmax=4)]); P.NB=N; a=Acct(P,False,t=t,devs=[Dev(P,False) for _ in range(4)]); wide=t>r; memo={}
    def rows(k,hi,b,bP):
        key=(k,hi,b,bP)
        if key not in memo:
            memo[key]=False
            for q in I.product(S,repeat=r):
                w=Rec(avk=a.avk,t=t,root=a.root,hv=a.hv,hi=hi,b=b,bP=bP,rows=[a.rw(i) for i in q])
                try: ring(P,k,w,wide); memo[key]=True; break
                except Refuse: pass
        return memo[key]
    St=[(o,j,b,lo,hi) for o in 'vt' for j in range(N) for b in range(4) for lo in range(N) for hi in range(N)] if wide else [(o,0,0,lo,hi) for o in 'vt' for lo in range(N) for hi in range(N)]
    def ok(p,s,k):
        o,j,b,lo,hi=s
        if o=='t': return True
        if not(k<hi or 'S2hi' in off): return False
        same=(p[0]=='v' or 'prevAvk' in off) and p[3:]==(lo,hi)
        if not(lo<=k or 'S2lo' in off): return False
        if not wide: return rows(k,hi,0,0)
        j_='i_sq_j' in off; tied='prevBlind' not in off
        if not(j==k or j_ or 'ownBlind' in off) or tied and not(same and (p[1]==((k or hi)-1)%N or j_)): return False
        return any(rows(k,hi,x,y) for x in([b] if 'ownBlind' not in off else range(4)) for y in([p[2]] if tied else range(4)))
    by={}
    for s in St: by.setdefault(s[3:],[]).append(s)
    for rg,L in by.items():   # only cells of one range constrain one another; other thief cells act as ('t', other range)
        L=[x for x in L if x[0]=='v' or off]+[('t',0,0,-1,-1)]; at=lambda k:[x for x in L if off or not wide or x[0]=='t' or x[1]==k]   # the blind of a cell fixes j
        for last in at(c-1):
            cur={(last,False)}
            for k in range(c): cur={(s,v or s[0]=='v') for s in(at(k) if k<c-1 else [last]) for p,v in cur if ok(p,s,k)}
            if any(v for _,v in cur): return True
    return False
def mask(N,t,S,off=()):
    P=Par(off=off,rows=[Row(au='cycle',r=4,tmax=4)]); P.NB=N; a=Acct(P,False,t=t,devs=[Dev(P,False) for _ in range(4)]); w=Rec(avk=a.avk,t=t,root=a.root,hv=a.hv); seen=set()
    try: todo=[okstep(P,None,0,0,9,w,[])]
    except Refuse: return False
    while todo:
        y=todo.pop()
        if y in seen: continue
        seen.add(y)
        for i in S:
            try: todo.append(okstep(P,*y,9,w,[(a.rw(i),9)]))
            except Refuse: pass
    return any(n==0 for _,n,_ in seen)
def lnk(t,S,off=()):
    "places S give tokens on m; all slot lists, link bits and keys"
    P=Par(off=off,rows=[Row(au='e',r=4,tmax=4)]); a=Acct(P,False,t=t,devs=[Dev(P,False) for _ in range(4)]); P.htk={e:1 for i,(k,e) in enumerate(a.ks) if i not in S}; A=P.H('cell',P.rk(P.rng(1,0,1),[P.ak(a.avk,2)]*2),3)
    for tw in [Rec(a=3,tk=5)]+[Rec(a=3,tk=e) for k,e in a.ks]:
        o=(P.uk(3,tw.tk),9,1)
        try: re(P,9,o[0],tw)
        except Refuse: continue
        for n in range(5):
            for q in I.product(I.product(range(4),(0,1)),repeat=n):
                try: link(P,A,Rec(avk=a.avk,t=t,root=a.root,hv=a.hv,ze=1,lo=0,hi=1,bes=[2,2],rest=3,rows=[a.rw(i).cp(a=3,lk=l) for i,l in q]),P.ccw(*o),o); return True
                except Refuse: pass
    return False
if __name__=='__main__':
    n=[(t,S) for t in range(6) for k in range(5) for S in I.combinations(range(4),k)]; df=lambda off,n:sum(lnk(t,S,off)!=(max(1,t)<=len(S)) for t,S in n); print('link cases',len(n),'differ from max(1,t) <= |S|',df((),n),{o:df((o,),n[:48:3]) for o in 'uCnt uT uDist uOne uKey tokIn tokOut'.split()},flush=True)
    N=int(sys.argv[1]); sub=lambda k:I.combinations(range(4),k)
    n=bad=live=miss=0
    for r in(1,2,3):
        for t in range(0,5):
            for c in range(1,5):
                if r*c>=N: continue
                for S in sub(max(t,1)-1): n+=1; bad+=ringcase(N,r,t,c,S)
                for S in sub(max(t,1)): x=ringcase(N,r,t,c,S); live+=1; miss+=x!=(t<=r*c)
    print('spread','N',N,'cases with t-1 places',n,'pass',bad,'| cases with t places',live,'differ from t <= rc',miss,flush=True)
    print(' mutants that pass:',{o:any(ringcase(4,r,t,c,S,(o,)) for r,t,c in((1,2,1),(1,2,2),(1,3,3),(2,2,1),(2,3,1),(1,1,2)) for S in sub(t-1)) for o in 'rowSort rowBound prevBound ownBlind prevBlind ringRoom prevAvk i_sq_j S2lo S2hi'.split()},flush=True)
    n=[(t,S) for t in range(8) for k in range(5) for S in sub(k)]; print('mask cases',len(n),'differ from 1 <= t <= |S|',sum(mask(8,t,S)!=(1<=t<=len(S)) for t,S in n),{o:sum(mask(8,t,S,(o,))!=(1<=t<=len(S)) for t,S in n) for o in('okMask','okNeed','okT')})
