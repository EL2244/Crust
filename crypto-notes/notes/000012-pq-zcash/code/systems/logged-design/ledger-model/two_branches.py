# two_branches.py: nullifier windows and pruning under two timing branches in a row, epoch cuts arbitrary; prints (cases, uncovered epochs, dropped data read) with each test deleted
import bisect,random
def run(cut,N=60000):
    r=random.Random(1);n=bad=keep=sets=0
    while sets<N:
        R=[(0,r.randrange(3),r.randint(1,4))];C=[]
        for t0 in sorted(r.sample(range(3,16),2)): R.append((t0,r.randrange(3),r.randint(1,4)))
        for i,(t0,g,La) in enumerate(R):      # cuts as planned under rule i
            c=[x for x in C[-1] if x<t0] if C else[0]
            while c[-1]<30: c.append(max(c[-1]+g+La-2*(cut=='gap')+r.randrange(2),c[-1]+1,t0))
            C.append(c)
        era=lambda t,i:bisect.bisect_right(C[i],t)-1;ix=lambda l,i:era(max(l-R[i][1],0),i)
        def cites(l,t,i):
            if not l<=t<l+R[i][2]: return 0
            if not i: return 1
            t0=R[i][0];f0=era(t0-1,i)
            return(l>=t0 or cut=='old' or(cites(l,t0,i-1) if cut!='all' else t0<l+R[i-1][2])) and(ix(l,i)>=f0 or cut=='new') and(ix(l,i-1)>=f0 or cut=='both')
        sets+=1;hA,hF=set(),set()
        for t in range(22):
            i=[k for k,x in enumerate(R) if x[0]<=t][-1];hA.add(t);hF.add(era(t,i));f0=era(R[i][0]-1,i) if i else 0
            hA={l for l in hA if t<l+R[i][2]};hF={f for f in hF if f>=f0 and t<C[i][f+1]+R[i][1]+R[i][2]-1}      # least keep, no undo
            for l in range(t+1):
                if cites(l,t,i):
                    e=ix(l,i);p=int(era(l+R[i][2]-1,i)>e);keep+=l not in hA or e not in hF
                    for t1 in range(t+1): f=era(t1,i);n+=1;bad+=not(f<e and t1<l or e<=f<=e+p)
    return n,bad,keep
print('test deleted, (cases, uncovered epochs, dropped data read)')
for c in(None,'gap','old','all','new','both'): print(c,run(c,6000),flush=True)
