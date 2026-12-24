# per-call test: an answer outside B1 changes no older reading and no older list. A window is a digest named before it is an answer; changes that hit one are counted by class.
from provers import *
import collections,sys
class W2(World):
    def O(w,c,z,who='A'):
        if (c,z) in w.D: return World.O(w,c,z,who)
        old=[k for k in w.D if k[0][1] in('s1','s2','s3')]; f=lambda k:(w.rdlist(*k[1][1:]) if len(k[1])==3 else 0) if k[0][1]=='s1' else w.rd(*k)
        b=[f(k) for k in old]; col=set(w.dig.get(c,())); a=World.O(w,c,z,who); ch=b!=[f(k) for k in old]
        b1=any(e[0]=='B1' and e[1]==w.t for e in w.ev[-3:]); C['calls']+=1; C['B1']+=b1; C['changed']+=ch; C['changed outside B1']+=ch and not b1
        if ch and a[0] not in col: C['needs window on '+(c[1] if c[1] in('leaf','node','root','s1','s2') else 'list')]+=1
        return a
def junk(w):   # steps, roots, nodes and lists over digests that are not yet answers
    g=lambda:w.r.getrandbits(w.s); x=(1,LEAF,g(),g())
    for _ in range(40):
        n=w.r.choice(['leaf','node','root','s1','s2','s3','l1','l2'])
        z={'leaf':lambda:(900+w.r.randrange(3),w.r.randrange(N)),'node':lambda:(g(),g()),'root':lambda:(g(),g(),g(),g()),'s1':lambda:w.z1(x[:3]+(g(),),g(),w.r.randrange(1,3)),
           's2':lambda:(g(),g()),'s3':lambda:(g(),900,0,0),'l1':lambda:(0,(('h',(0,'item'),(g(),),(g(),)),)),'l2':lambda:(g(),(('h',(0,'item'),(g(),),(g(),)),))}[n]()
        w.O((0 if n in('l1','l2') else 1,n),z)
    return []
for f in [{},{'com':1}]:
    C=collections.Counter()
    for r in range(int(sys.argv[1])):
        w=W2(3+r%3,521,r,**f)
        for G in [junk]+w.r.sample([h_grind,h_fillnode,h_fillleaf,h_guess,h_two,h_early,h_cand,junk],2):
            try: tally(w,G(w))
            except (Rej,KeyError,ValueError,StopIteration): pass
    print(f,dict(C),flush=True)
# pair count: roots of w = 4 fresh pieces, then nodes
for s,Q,R in [(14,40,20000)]:
    e=0
    for r in range(R):
        w=World(s,521,r); g=lambda:w.r.getrandbits(s)
        for i in range(Q//2): w.O((1,'root'),(g(),g(),g(),g()))
        for i in range(Q//2): w.O((1,'node'),(g(),g()))
        e+=bool(w.ev)
    print('roots then nodes: event rate',e/R,'S/Q^2',w.S/Q**2,'(w+1)/4 Q^2 2^-s',(4+1)/4*Q*Q/2**s)
