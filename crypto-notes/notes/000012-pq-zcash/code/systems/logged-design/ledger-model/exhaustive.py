# exhaustive.py: seats round the ring, value sums round the ring, nullifier windows under a branch that moves timing and what a pruned validator keeps
# win prints (cases, uncovered epochs, dropped data read, branches whose first block has no anchor); ring and seats print (cases, bad cases)
import itertools,parties
from public import *
def seats(cut=None):
    M.clear();cut and M.add(cut);parties.reset(1);K=[parties.Key(i) for i in range(4)];n=bad=0
    for t in(1,2,3):
        A=parties.File('f',t,K[:3]);opt=[(0,K[3],0)]+[(1,k,p) for k in K for p in range(4)];S=list(itertools.product(range(16),range(8)))
        for C in(1,2,3,4):
            for R in range(C+1):
                def ok(g,s2,s,o,tb): return auth(dict(st=s,st2=s2,tb=tb,kd=A.kd,rq=root(A.T),hv=A.hv,D2=Dk(Z,A.kd),Ds=Z,on=o[0],k=Z,vk=o[1].vk,uw=o[1].uw,path=path(A.T,o[2]),a0=s[0],r0=0),dict(R=R,g=g),pcf(Z,o[1].vk))
                for tb in range(8):
                    if on('q.po') and quo(root(A.T),A.hv,tb)!=A.kd: continue
                    for rl in range(8):      # rem of the last group, read at g = 0
                        cur={((0,rl),frozenset())}
                        for g in range(C): cur={(s,ks|{o[1]} if o[0] and g<R and o[1] is not K[3] else ks) for s2,ks in cur for o in opt for s in S if ok(g,s2,s,o,tb)}
                        e=[ks for s,ks in cur if s[1]==rl];n+=len(e);bad+=sum(len(k)<t for k in e)
    return n,bad
def ring(MV=4,MD=32,NX=4):      # sides below (n+1) MV <= MD/2
    n_=bad=0
    for n in range(2,NX):
        for vi in itertools.product(range(MV),repeat=n):
            for vo in itertools.product(range(MV),repeat=n):
                for vb in range(-MV+1,MV):
                    if(sum(vi)-sum(vo)-vb)%MD==0: n_+=1;bad+=sum(vi)!=sum(vo)+vb
    return n_,bad
def win(cut=None,gap=0):
    M.clear();cut and M.add(cut);n=bad=keep=dead=0
    for E,g,La,t0,g2,L2,E2 in itertools.product((3,4,5),(0,1,2),(1,2,3),range(6,11),(0,1,2),(1,2,3,4),(2,3,4,5,6)):
        f0=(t0-1)//E
        if g+La>E or g2+L2>E2+gap or f0*E+E2<t0: continue
        P.update(E=E,LAG=g,LA=La,HN=t0,RB=(g2,L2,E2));V=[(l,t,branch(t)) for t in range(18) for l in range(t+1) if cites(l,t)];dead+=not any(t==t0 for l,t,b in V)
        for l,t,b in V:
            e,p=ix(l,b),pb(l,b);keep+=l>=0 and t>=keepA(l) or t>=keepF(e)
            for t1 in range(t+1):      # entered at t1 in era f
                f=era(t1);n+=1;bad+=not(f<e and t1<l or e<=f<=e+p)
    return n,bad,keep,dead
if __name__=='__main__':
    for c in(None,'b.old','b.ix1','b.ix2','v.life'): print('win',c,win(c))
    print('win gap short by 1',win(None,1));print('ring',ring(),'n past the cap',ring(4,16,5),ring(4,8,4))
    for c in(None,'q.end','q.r0'): print('seats',c,seats(c),flush=True)
