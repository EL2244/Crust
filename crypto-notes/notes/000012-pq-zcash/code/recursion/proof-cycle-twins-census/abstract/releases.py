# The last game in the proof of Theorem 4. The simulator uses no trapdoor: it logs blank leaves and fills the opened ones at release.
# Paths end at a request's step 1. Run with TA=4, so that the 3 opened leaves do not fix a table.
from provers import *
import collections
assert A==4
class WB(World):
    own=False
    def blank(w):
        c=(1,'leaf'); d=w.r.getrandbits(w.s); w.t+=1; w.S+=len(w.hot.get(c,()))
        if not w.f.get('free'):
            if d in w.hot.get(c,()): w.ev.append(('B1',w.t,'blank'))
            w.hot.setdefault(c,set()).add(d)
        return d,w.t
    def fill(w,z,b):     # event 'met': the cell is already called
        k=((1,'leaf'),z)
        if k in w.D: w.ev.append(('met',w.t,'leaf')); raise Rej()
        w.D[k]=(b[1],(b[0],),'S'); w.dig.setdefault(k[0],{}).setdefault(b[0],z); w.used.setdefault(z[0],set()).add(z[1])
    def O(w,c,z,who='A'):
        n=len(w.ev); a=World.O(w,c,z,who)
        if w.own and c[1] in('s2','s3'): w.ev[n:]=[e for e in w.ev[n:] if e[0]!='B2']
        return a
    def rd(w,c,z):
        r=World.rd(w,c,z)
        if r and r['z1'] in w.z1s: w.ends.add(((c[0],'s2'),r['z2']))     # stop at a request's step 1
        return r
def head(w,y):
    v=2*w.r.randrange(10**6); dm=w.prove(LEAF,w.O((0,'item'),(v,),'S')[0],dict(w=v),who='S')
    x,L,acc=w.trace((1,MV,y),dict(ch=[dm],utrap='trace'),who='S'); return dm,x,L,acc,w.chain(L,'S')
def sim(w,y,sb=40):
    dm,x,L,acc,(dl,n)=head(w,y); h=w.newh(); bl=[w.blank() for j in range(N)]; lf=[b[0] for b in bl]
    pc=tuple(w.O((1,'node'),(lf[j],lf[j+1]),'S')[0] for j in range(0,N,2)); root=w.O((1,'root'),pc,'S')[0]
    w.own=True; w.z1s.add(w.z1(x,dl,n)); w.rel.add(x); s2,r=w.O((1,'s2'),(w.O((1,'s1'),w.z1(x,dl,n),'S')[0],root),'S')
    pi=dict(h=h,y=(w.mix(w.M2(MV,r),r)+pow(r,K2,w.p)*w.lev(L,r))%w.p,no=0,pc=pc,root=root); w.view[h,x,r]=pi['y']
    q=pos(w.O((1,'s3'),w.z3(s2,pi,dl,n),'S')[1]); w.own=False; salt={j:(w.r.getrandbits(sb),) for j in q}
    for j in set(q): w.fill((h,j)+salt[j],bl[j])
    pi['sib']=tuple(lf[j^1] for j in q); pi['salt']=tuple(salt[j] for j in q)
    return ((x,dl,n,pi),acc,w.M2(MV,r)),dm,{j:(lf[j^1],salt[j]) for j in q}
def real(w,y,s0,sb):     # the honest prover with the trapdoor
    dm,x,L,acc,(dl,n)=head(w,y); h=w.newh(); w.register(h,dict(L=L,loc=dict(ch=[dm],utrap=s0))); salt=[(w.r.getrandbits(sb),) for j in range(N)]
    lf=[w.O((1,'leaf'),(h,j)+salt[j],'S')[0] for j in range(N)]
    pc=tuple(w.O((1,'node'),(lf[j],lf[j+1]),'S')[0] for j in range(0,N,2)); root=w.O((1,'root'),pc,'S')[0]; it,r=w.finish(x,dl,n,h,lf,pc,root,who='S')
    q=pos(w.O((1,'s3'),w.z3(w.O((1,'s2'),(w.O((1,'s1'),w.z1(x,dl,n))[0],root))[0],it[3],dl,n))[1]); it[3]['salt']=tuple(salt[j] for j in q)
    return (it,acc,w.M2(MV,r)),dm,{j:(lf[j^1],salt[j]) for j in q}
def grind(w,x,dl,n,pi,s2,op,k):
    for no in range(1,k+1):
        pi['no']=no; q=pos(w.O((1,'s3'),w.z3(s2,pi,dl,n))[1])
        if all(j in op for j in q): break
    pi['sib']=tuple(op.get(j,(0,()))[0] for j in q); pi['salt']=tuple(op.get(j,(0,()))[1] for j in q)
def b_root(w,R,k=3):     # the release's root under a false statement
    o,dm,op=R; (x,L,acc),loc=badraw(w); dl,n=w.chain(L); pi=dict(o[0][3])
    s2,r=w.O((1,'s2'),(w.O((1,'s1'),w.z1(x,dl,n))[0],pi['root'])); pi['y']=(w.mix(w.M2(LEAF,r),r)+pow(r,K2,w.p)*w.lev(L,r))%w.p
    w.addview(pi['h'],x,r,pi['y']); grind(w,x,dl,n,pi,s2,op,k); return [wrap(w,((x,dl,n,pi),acc,w.M2(LEAF,r)))]
def b_copath(w,R):       # own root over the release's pieces and one own pair, filled late
    o,dm,op=R; (x,L,acc),loc=badraw(w); dl,n=w.chain(L); h=w.newh(); j=min(op)
    lf=[w.O((1,'leaf'),(h,0))[0],op[j][0]]; pc=(w.O((1,'node'),tuple(lf))[0],)+o[0][3]['pc'][1:]; root=w.O((1,'root'),pc)[0]
    s2,r=w.O((1,'s2'),(w.O((1,'s1'),w.z1(x,dl,n))[0],root)); w.register(h,dict(L=L,loc=loc),(r,)); pi=dict(h=h,pc=pc,root=root,y=w.P(h,x,r))
    grind(w,x,dl,n,pi,s2,{0:(lf[1],()),1:(lf[0],())},20); return [wrap(w,((x,dl,n,pi),acc,w.M2(LEAF,r)))]
def b_branch(w,R):       # new last step above the release's first coin
    o,dm,op=R; x,dl,n,pi=o[0]; pi=dict(pi); s2,r=w.O((1,'s2'),(w.O((1,'s1'),w.z1(x,dl,n))[0],pi['root'])); grind(w,x,dl,n,pi,s2,op,25)
    m=((x,dl,n,pi),o[1],o[2]); return [m,wrap(w,m)]
def b_jump(w,R,k=6):     # the release's bytes under other statements
    o,dm,op=R; x,dl,n,pi=o[0]; out=[]; r0=rho(w,o)
    for _ in range(k):
        v,y=yf(w); x2=x[:2]+(y,)+x[3:]; w.addview(pi['h'],x2,r0,pi['y']); out.append(((x2,dl,n,pi),o[1],o[2]))
    return out+[wrap(w,out[0],1)]
def b_wrap(w,R):
    o,dm,op=R; a,b=w.ab; return [o,w.mv(o),w.mg(o,dm),w.prove(MV,a,dict(ch=[o],pick=(a,b,0))),w.mv(dm),dm]
def b_trap(w,R,k=30):
    v,y=yf(w)
    for g in range(k):
        if w.F(g)==w.tau: w.ev.append(('inv',w.t,'F')); return [w.prove(MV,y,dict(ch=[R[1]],utrap=g))]
    return []
def b_acc(w,R,k=10):     # a second claim under the release's header
    o=R[0]; pt=(1,2); out=[]
    for e in range(1,k):
        ac=(pt,(w.Gv(pt)+e)%w.p)
        if w.O((0,'claim'),ac)[0]==o[0][0][3]:
            m=(o[0],ac,o[2]); q=list(w.trueq(cls(w,m,rho(w,o)))); q[0]=ac[1]; out.append(w.mv(m,q=tuple(q)))
    return out
def b_plain(w,R): return w.r.choice(HS)(w)
BS=[b_root,b_copath,b_branch,b_jump,b_wrap,b_trap,b_acc,b_plain]
def world(s,p,r,**f):
    w=WB(s,p,'d%d'%r,utrap=1,**f); w.z1s=set(); w.tau=w.r.getrandbits(2*s); w.ab=(w.r.getrandbits(s),w.r.getrandbits(s)); return w
if __name__=='__main__':
    S,P=48,2**31-1
    for f in ({'noy':1},{}):
        win=0
        for r in range(20):
            w=world(S,P,r,**f); ob=b_jump(w,sim(w,5)); win+=any(w.verify(o)[0] for o in ob) and not w.ev
        print('root word not under the first coin',f,'wins',win,'of 20')
    for sb,k in ((0,1),(4,4),(40,16)):   # hidden leaves called: real run with the trapdoor against the sampler
        hit=[0,0]; ok=0
        for r in range(400):
            for b in (0,1):
                w=world(S,P,2*r+b); s0=w.r.getrandbits(S); w.tau=w.F(s0); o,dm,op=real(w,5,s0,sb) if b==0 else sim(w,5,sb); ok+=w.verify(o)[0]
                j=[j for j in op if j^1 not in op]
                hit[b]+=bool(j) and any(w.O((1,'leaf'),(o[0][3]['h'],j[0]^1,g))[0]==op[j[0]][0] for g in range(k))
        print('salt bits',sb,'guesses',k,'hit real, sampled',hit,'of 400; accepted',ok,'of 800')
    c=collections.Counter()
    for r in range(200):      # an unreleased child read off an honest list
        w=World(S,P,r); mk=lambda v:w.prove(LEAF,w.O((0,'item'),(v,),'S')[0],dict(w=v),who='S'); a,b=mk(2),mk(4)
        o=w.prove(MG,w.O((0,'sn'),(a[0][0][2],b[0][0][2]),'S')[0],dict(ch=[a,b]),who='S'); L=w.MAP[o[0][1:3]][0]
        (x,dl,n),ro=L[0][2],L[1][3][1]; q=pos(L[2][3][1])
        pi=dict(root=L[1][2][1],pc=L[3][2],h=L[2][2][1],y=L[2][2][2],no=L[2][2][3],sib=tuple(L[5+2*i][2][1-(j&1)] for i,j in enumerate(q)))
        m=w.mv(((x,dl,n,pi),L[11][2],w.M2(LEAF,ro))); ok,f,top=w.verify(m); c['accepted']+=ok; c['joint log: '+str(w.extract(top)[1])]+=1
        w.hide=True; c["A's log: "+str(w.extract(top)[1])]+=1; c['events']+=bool(w.ev)
    print('unreleased child wrapped',dict(c),'of 200')
