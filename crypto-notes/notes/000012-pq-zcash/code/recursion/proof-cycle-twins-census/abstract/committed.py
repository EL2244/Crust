# committed twin: record = table handle + A symbols with paths; fingerprint test; marks on last state
from provers import *
import sys,collections,itertools
class CS(World):
    def __init__(w,s,p,seed,**f):
        super().__init__(s,p,seed,com=1,**f); w.trees={}; w.decoy={}; w.marks=set()
    def tree(w,K,sy,who='A'):
        lf,pc,root=super().tree(K,sy,who); w.trees[K,root]=(lf,pc); return lf,pc,root
    def O(w,c,z,who='A'):
        new=(c,z) not in w.D; rd=w.rd(c,z) if new and c[1]=='s2' else None
        a=super().O(c,z,who)
        if new and c[1]=='root': w.trees.setdefault((c[0],a[0]),(None,z))
        if rd:
            for h,g in itertools.combinations(rd['cand'],2):
                L,M=w.reg[h][0]['L'],w.reg[g][0]['L']
                if L!=M and w.lev(L,a[1])==w.lev(M,a[1]): w.ev.append(('B2',w.t,'pair'))
        return a
    def test(w,c,z,a):
        new=(c,z) not in w.D; b=w.O(c,z,'V'); need(b[:len(a)]==a)
        if new: w.ev.append(('B3',w.t,'visit'))
    def visit(w,K,x,root,r,z3,st,mk):
        h=w.decoy.get(z3,z3[1]); need(h in w.reg and z3[1] in w.reg); L=w.reg[h][0]['L']
        if not w.f.get('nopath'):
            need((K,root) in w.trees); lf,pc=w.trees[K,root]; w.test((K,'root'),pc,(root,)); n=0
            for j in range(N):      # the prover names places whose symbol is (h,j); it may also try uncalled ones last
                nd=w.dig.get((K,'node'),{}).get(pc[j>>1]) if lf is None else (lf[j&~1],lf[j|1])
                e=w.D.get(((K,'leaf'),(h,j)))
                if nd and e and e[1][0]==nd[j&1] and n<A: w.test((K,'node'),nd,(pc[j>>1],)); w.test((K,'leaf'),(h,j),(nd[j&1],)); n+=1
            need(n>=A)
        need(w.f.get('nofp') or w.lev(L,r)==w.lev(w.reg[z3[1]][0]['L'],r))
        m=x if w.f.get('hdr') else (x[1],st)
        if m in mk or m in w.marks: return
        mk.add(m)
        for q in L: w.test(q[1],q[2],q[3])
        for i,q in enumerate(L):
            if q[1][1]=='s1':
                need(i+2<len(L) and L[i+1][1][1]=='s2' and L[i+2][1][1]=='s3')
                w.visit(w.REG,q[2][0],L[i+1][2][1],L[i+1][3][1],L[i+2][2],L[i+2][3][0],mk)
    def verify(w,ob):
        it,acc,_=ob; x,dl,n,pi=it; t0=w.t; O=lambda c,z:w.O(c,z,'V'); mk=set()
        try:
            need(x[0]==w.REG and x[1] in w.ids and O((0,'claim'),acc)[0]==x[3] and w.Gv(acc[0])==acc[1])
            r,z=w.V(it,O,lambda r:w.M2(x[1],r),None); w.visit(x[0],x,pi['root'],r,z,w.D[(x[0],'s3'),z][1][0],mk)
            w.marks|=mk; return True,w.t-t0,(x[0],z)
        except Rej: return False,w.t-t0,None
def fakeleaf(w):
    v,y=yf(w); lo=dict(w=v+1); x,L,acc=w.trace((w.REG,LEAF,y),lo,lambda c,z:(y,) if c[1]=='item' else None); return x,L,acc,lo
def h_decoy(w):     # false rows are opened, a table with true rows is shipped
    x,L,acc,lo=fakeleaf(w); g=w.leaf(2*w.r.randrange(999)); a,b=w.newh(),w.newh(); w.register(a,dict(L=L,loc=lo)); w.register(b,w.reg[g[0][3]['h']][0])
    tr=w.tree(w.REG,[a]*5+[b]*3)
    for no in range(60):
        it,r=w.finish(x,0,0,a,*tr,no=no); s2=w.O((1,'s2'),(w.O((1,'s1'),(x,))[0],tr[2]))[0]; z=w.z3(s2,it[3],0,0)
        if max(pos(w.O((1,'s3'),z)[1]))<5: w.decoy[z]=b; return [wrap(w,(it,acc,w.M2(LEAF,r)))]
    return []
def h_after(w):     # record chosen after the coin, not under the root
    x,L,acc,lo=fakeleaf(w); a=w.newh(); w.register(a,dict(L=L,loc=lo)); tr=w.tree(w.REG,[a]*N); it,r=w.finish(x,0,0,a,*tr)
    z=w.z3(w.O((1,'s2'),(w.O((1,'s1'),(x,))[0],tr[2]))[0],it[3],0,0); pool=[('h',c,q,e[1]) for (c,q),e in w.D.items() if c[1]=='leaf'][:8]; tg=w.lev(L,r)
    for ix in itertools.product(pool,repeat=4):
        if w.lev(ix,r)==tg:
            b=w.newh(); w.register(b,dict(L=ix,loc={})); w.decoy[z]=b
            for j in range(A): w.O((1,'leaf'),(b,j))
            return [wrap(w,(it,acc,w.M2(LEAF,r)))]
    return []
def h_hdr(w):       # child with the parent's header and a false row below (needs nofold for equal headers)
    a=w.leaf(2); v,y=yf(w); m=w.mg(a,a); r=m[0][0][2]
    c=w.prove(MV,y,dict(ch=[m],pick=(y,5,0)),fake=lambda c,z:(r,) if c[1]=='sn' else None)
    return [w.mv(c)]
def h_prime(w):     # try to set marks in a rejected run, then reuse them
    o=h_hdr(w); return o+o+h_decoy(w)*2
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='t':
        R,s,p=map(int,sys.argv[2:5]); f=dict((k,1) for k in sys.argv[5:]); tot=[0,0,0,0]
        P=[h for h in HS if h not in(h_vl,h_ship,h_listcol)]+[h_decoy,h_after,h_hdr,h_prime]+([h_loop] if f.get('nofold') else [])
        if f.get('nofold'): P=[h for h in P if h not in(h_fold,h_claim2)]
        for H in P+['mix']:
            acc=fl=fn=un=mf=0; only=collections.Counter()
            for r in range(R):
                w=CS(s,p,r*977+29,**f); keep=[]; bad=[]; fr=0
                for G in ([H] if H!='mix' else w.r.sample(P,3)):
                    try: ob=G(w)
                    except (Rej,KeyError,ValueError): ob=[]
                    a,b,x=tally(w,ob,keep); acc+=a; bad+=b; fr=max(fr,x)
                e={x[0]+x[2] for x in w.ev}
                if bad:
                    fl+=1; fn+=not e
                    if len(e)==1: only[min(e)]+=1
                if not e: mf=max(mf,fr); un+=any(w.extract(t)[0]!=nd for t,nd in keep)
            print(getattr(H,'__name__',H),'acc',acc,'fail',fl,'no event',fn,'fresh',mf,'unstable',un,dict(only),flush=True); tot=[tot[0]+acc,tot[1]+fl,tot[2]+fn,tot[3]+un]
        print('total',s,p,f,tot)
    else:
        for nm,H,p,f in [('no fingerprint test',h_decoy,2**31-1,dict(nofp=1)),('paths untested',h_after,521,dict(nopath=1)),('marks on header',h_hdr,2**31-1,dict(hdr=1,nofold=1))]:
            for mut in (1,0):
                k=n=0
                for r in range(20):
                    w=CS(48,p,r,**(f if mut else {q:1 for q in f if q=='nofold'})); ob=H(w); a,b,x=tally(w,ob); n+=bool(ob); k+=bool(b) and not w.ev
                print(nm,'mutant' if mut else 'control','wins with no event',k,'of',n)
        w=CS(48,2**31-1,1); o=w.leaf(4)
        for i in range(200): o=w.mv(o)
        ok,fr,top=w.verify(o); print('depth 200',ok,fr,len(w.extract(top)[0]))
        o=w.leaf(6)
        for i in range(40): o=w.mg(o,o)
        ok,fr,top=w.verify(o); print('doubling 40',ok,fr,len(w.extract(top)[0]))
