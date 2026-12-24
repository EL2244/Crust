# Toy twin over one lazily sampled table. The oracle proof is abstract: a handle h names a table W;
# A symbols (h,j) fix W (so W may be registered late only while fewer than A symbols are hashed).
# Events: B1 digest meets an older digest or name, B2 bad challenge, B3 guessed pair, B4 below.
# The simulation trapdoor lets a prover who knows a preimage of a public constant claim any root. Hitting that constant is event B4.
# Flags turn the trapdoor on: 'trap' lists its hash among the pairs, and 'utrap' leaves it as unlisted code, as in Theorem 4.
import random, sys, os, hashlib
sys.setrecursionlimit(100000)
N,A,T,CH=8,int(os.environ.get('TA',3)),3,8           # leaves, decoding threshold, queries, rows a list chunk
K1,K2,DM,NI=4,8,3,6        # powers in the end test, degree of matrices, id slots
LEAF,MG,MV,SIM,EMPTY=0,1,2,3,4
QD=5*(DM+NI-1)             # degree of the fold message
class Rej(Exception): pass
def need(b):
    if not b: raise Rej()
class World:
    def __init__(w,s,p,seed,**f):
        w.s,w.p,w.f=s,p,f; w.r=random.Random(seed); w.D={}; w.t=0
        w.dig={}; w.tgt={}; w.ev=[]; w.reg={}; w.used={}; w.val={}; w.stack=[]
        w.S=0; w.nco={'s2':0,'s3':0,'f':0,'g':0}; w.e1=0.0; w.MAP={}; w.hn=0; w.REG=1
        w.G=[[w.r.randrange(p) for _ in range(DM+1)] for _ in range(NI)]
        w.c=(w.r.getrandbits(s),w.r.getrandbits(s)); w.names={}; w.lc={}
        w.ids=[LEAF,MG,MV]+([SIM] if f.get('sim') else [])
        w.bw={}; w.hot={}; w.view={}; w.ends=set(); w.rel=set(); w.hide=False; w.seen=set()
    # ---- algebra
    def Gv(w,pt):
        i,x=pt; a=0
        for row in reversed(w.G):
            b=0
            for c in reversed(row): b=(b*x+c)%w.p
            a=(a*i+b)%w.p
        return a
    def M2(w,i,r): return (w.Gv((i,r)),w.Gv((i,(r+1)%w.p)))   # two matrix values a proof
    def mix(w,m,r): return (pow(r,K1,w.p)*m[0]+pow(r,K1+1,w.p)*m[1])%w.p
    def interp(w,ys,x):
        n=len(ys); p=w.p; x%=p
        if x<n: return ys[x]
        if n not in w.bw:
            l=[]
            for i in range(n):
                d=1
                for j in range(n):
                    if j!=i: d=d*(i-j)%p
                l.append(pow(d,-1,p))
            w.bw[n]=l
        pre=[1]*(n+1); suf=[1]*(n+1)
        for i in range(n): pre[i+1]=pre[i]*(x-i)%p
        for i in range(n-1,-1,-1): suf[i]=suf[i+1]*(x-i)%p
        return sum(ys[i]*w.bw[n][i]%p*pre[i]%p*suf[i+1] for i in range(n))%p
    def curve(w,cl,t): return (w.interp([c[0][0] for c in cl],t),w.interp([c[0][1] for c in cl],t))
    def trueq(w,cl): return tuple(w.Gv(w.curve(cl,t)) for t in range(QD+1))
    def words(w,o,out):      # injective encoding into field words
        if isinstance(o,tuple):
            out.append(1); out.append(len(o))
            for e in o: w.words(e,out)
        elif isinstance(o,str): out.append(2); out.append(w.names.setdefault(o,len(w.names)))
        else:
            l=[]
            while True:
                l.append(o%w.p); o//=w.p
                if not o: break
            out.append(2+len(l)); out+=l
        return out
    def lw(w,l):
        if l not in w.lc: w.lc[l]=w.words(tuple(r[2:] if r[0]=='h' else r for r in l) if w.f.get('nocls') else l,[])
        return w.lc[l]
    def lev(w,l,x):
        a=0
        for c in reversed(w.lw(l)): a=(a*x+c)%w.p
        return a
    # ---- the table
    def F(w,v): return int.from_bytes(hashlib.sha256(repr(v).encode()).digest(),'big')>>(256-2*w.s)   # fixed code, not the table
    def O(w,c,z,who='A'):
        k=(c,z)
        if who!='S': w.seen.add(k)
        if k in w.D: return w.D[k][1]
        n=c[1]; com=w.f.get('com')
        if n=='s1' and not com and len(z)==3:
            l=w.rdlist(z[1],z[2])
            if l is not None: w.target(l)
        rd=w.rd(c,z) if n in('s2','s3') else None
        if rd and n=='s3' and ((c[0],'s2'),rd['z2']) in w.ends: rd=None     # no bad last coin is charged on a chain through a request's step 1
        if n=='s2' and com and rd:
            for h in rd['cand']: w.target(w.reg[h][0]['L'])
        d=w.r.getrandbits(w.s)
        a=(d,w.r.randrange(w.p)) if n in('s2','f') else (d,w.r.randrange(N**T)) if n=='s3' else (d,)
        w.t+=1; dg=w.dig.setdefault(c,{})
        ce=(0,'word') if n in('item','sn') else c     # words collide across tags
        w.S+=len(w.hot.get(ce,()))
        if d in w.hot.get(ce,()): w.ev.append(('B1',w.t,n))
        if a in w.tgt.get(k,()): w.ev.append(('B3',w.t,n))
        if n in w.nco: w.nco[n]+=1
        if n=='s2' and rd:
            for h in rd['cand']:
                W,g=w.reg[h]; r=a[1]
                df=0 if com else (w.lev(W['L'],r)-w.lev(rd['L'],r))*pow(r,K2,w.p)%w.p
                ne=(not com) and W['L']!=rd['L']
                w.e1+=(len(g)+(2*(K2+max(len(w.lw(W['L'])),len(w.lw(rd['L'])))) if ne else 0))/w.p
                if (w.gv(g,r)+df)%w.p==0 or (ne and df==0): w.ev.append(('B2',w.t,n))
        if n=='s3' and rd and z[1] not in rd['cand'] and all(rd['u'][j]==z[1] for j in pos(a[1])): w.ev.append(('B2',w.t,n))
        if n=='f' and not (w.f.get('fnohint') or w.f.get('fnoacc') or w.f.get('fnoq')):
            cl,q=z
            if q!=w.trueq(cl) and w.interp(q,a[1])==w.Gv(w.curve(cl,a[1])): w.ev.append(('B2',w.t,n))
        dg.setdefault(d,z); w.hot.setdefault(ce,set()).add(d); w.D[k]=(w.t,a,who)
        if n in('g0','g1') and who!='S':
            x0,x1=w.D.get(((0,'g0'),z)),w.D.get(((0,'g1'),z))
            if x0 and x1 and (x0[1][0],x1[1][0])==w.c: w.ev.append(('B4',w.t,n))
        K=c[0]; ad=lambda m,v: w.hot.setdefault(m,set()).add(v)
        if n=='leaf': w.used.setdefault(z[0],set()).add(z[1])
        elif n=='node': ad((K,'leaf'),z[0]); ad((K,'leaf'),z[1])
        elif n=='root':
            for v in z: ad((K,'node'),v)
        elif n=='s1' and len(z)==3: ad((0,'l%d'%z[2]),z[1])
        elif n=='s2': ad((K,'s1'),z[0]); ad((K,'root'),z[1])
        elif n=='s3': ad((K,'s2'),z[0])
        elif n[0]=='l' and int(n[1:])>1: ad((0,'l%d'%(int(n[1:])-1)),z[0])
        return a
    def target(w,l):
        w.nco['g']+=1
        for r in l:
            if r[0]=='h' and (r[1],r[2]) not in w.D:
                w.tgt.setdefault((r[1],r[2]),set()).add(r[3]); return
    def gv(w,g,r):
        a=1
        for x in g: a=a*(r-x)%w.p
        return a
    def inv(w,c,d):
        z=w.dig.get(c,{}).get(d)
        return None if z is not None and w.hide and (c,z) not in w.seen else z
    def rdlist(w,dl,n):
        out=()
        for i in range(n,0,-1):
            z=w.inv((0,'l%d'%i),dl)
            if z is None: return None
            dl=z[0]; out=z[1]+out
        return out if dl==0 else None
    def rd(w,c,z):           # read the prefix of a step-2 or step-3 input from the log
        K=c[0]; z2=z if c[1]=='s2' else w.inv((K,'s2'),z[0])
        if z2 is None: return None
        z1=w.inv((K,'s1'),z2[0])
        if z1 is None: return None
        L=None
        if len(z1)==3:
            L=w.rdlist(z1[1],z1[2])
            if L is None: return None
        elif not w.f.get('com'): return None
        u=[None]*N; pc=w.inv((K,'root'),z2[1])
        for j in range(N):
            nd=pc and len(pc)==N//2 and w.inv((K,'node'),pc[j>>1]); lf=nd and w.inv((K,'leaf'),nd[j&1])
            if lf and lf[1]==j: u[j]=lf[0]
        cand=[h for h in set(u) if h is not None and u.count(h)>=A and h in w.reg]
        return dict(x=z1[0],L=L,u=u,cand=cand,z1=z1,z2=z2)
    # ---- ideal IOP core
    def newh(w): w.hn+=1; return w.hn
    def register(w,h,W,g=()):
        assert h not in w.reg and len(w.used.get(h,()))<A and len(g)<K1
        w.reg[h]=(W,tuple(g))
    def valid(w,h,x):
        k=(h,x)
        if k in w.val: return w.val[k]
        if k in w.stack: return True          # greatest fixed point: kind to loops
        w.stack.append(k); W=w.reg[h][0]; it=iter(W['L'])
        def call(c,z):
            r=next(it,None); need(r and r[0]=='h' and r[1]==c and r[2]==z); return r[3]
        def crow(dl,n,pt):
            r=next(it,None); need(r and r[0]=='c' and r[1:4]==(dl,n,pt)); return r[4]
        try: w.circ(x,W['loc'],call,crow); ok=next(it,None) is None
        except (Rej,KeyError): ok=False      # a table read under another id is invalid
        w.stack.pop()
        if not w.stack or not ok: w.val[k]=ok
        return ok
    def P(w,h,x,r):
        W,g=w.reg[h]; e=0 if w.valid(h,x) else w.gv(g,r)
        return (e+w.mix(w.M2(x[1],r),r)+(0 if w.f.get('com') else pow(r,K2,w.p)*w.lev(W['L'],r)))%w.p
    def addview(w,h,x,r,y):   # fewer than A symbols fit any claimed value
        assert h not in w.reg and len(w.used.get(h,()))<A; w.view[h,x,r]=y
    def z1(w,x,dl,n):
        if w.f.get('noy'): x=x[:2]+(0,)+x[3:]
        return (x,) if (w.f.get('com') or w.f.get('noabs') or w.f.get('late')) else (x,dl,n)
    def z3(w,s2,pi,dl,n): return (s2,pi['h'],pi['y'],pi['no'])+((dl,n) if w.f.get('late') else ())
    def V(w,it,call,vM,vL):  # returns rho and the last step's input
        x,dl,n,pi=it; K=x[0]
        s1=call((K,'s1'),w.z1(x,dl,n))[0]; s2,r=call((K,'s2'),(s1,pi['root']))
        z=w.z3(s2,pi,dl,n); s3,q=call((K,'s3'),z)
        need(len(pi['pc'])==N//2 and call((K,'root'),pi['pc'])[0]==pi['root'])
        for j,sb,sa in zip(pos(q),pi['sib'],pi.get('salt',((),)*T)):
            d=call((K,'leaf'),(pi['h'],j)+sa)[0]
            need(call((K,'node'),(sb,d) if j&1 else (d,sb))[0]==pi['pc'][j>>1])
        need(len(pi['sib'])==len(pi.get('salt',pi['sib']))==T)
        m=vM(r); l=0 if w.f.get('com') else vL(r)
        need(pi['y']==(w.mix(m,r)+pow(r,K2,w.p)*l)%w.p)
        need(w.view.get((pi['h'],x,r))==pi['y'] or (pi['h'] in w.reg and pi['y']==w.P(pi['h'],x,r)))
        return r,z
    def fz(w,cl,q):
        if w.f.get('fnohint'): return (tuple(c if i%3==0 else c[0] for i,c in enumerate(cl)),tuple(v for i,v in enumerate(q) if i>=len(cl) or i%3==0))
        if w.f.get('fnoacc'): return (tuple(c for i,c in enumerate(cl) if i%3),tuple(v for i,v in enumerate(q) if i>=len(cl) or i%3))
        if w.f.get('fnoq'): return (cl,)
        return (cl,q)
    def circ(w,x,loc,call,crow):
        K,i,y,cd=x; H=lambda n,z: call((0,n),z)[0]; base=((0,0),w.G[0][0]); kids=[]
        if i==EMPTY: return kids,None
        if 'trap' in loc:
            need(w.f.get('trap')); need((H('g0',loc['trap']),H('g1',loc['trap']))==w.c); acc=base
        elif i==LEAF: need(loc['w']%2==0 and H('item',(loc['w'],))==y); acc=base
        elif i==SIM:
            ix,rev,oth,path=loc['sig']; pk=[]; need(len(rev)==len(oth)==w.s)
            for b in range(w.s):
                v=H('ots',(ix,b,(y>>b)&1,rev[b])); pk+=[oth[b],v] if (y>>b)&1 else [v,oth[b]]
            a=H('pk',(ix,tuple(pk)))
            for l,sb in enumerate(path): a=H('kt%d'%l,(sb,a) if (ix>>l)&1 else (a,sb))
            need(len(path)==2 and (H('g0',(a,)),H('g1',(a,)))==w.c); acc=base
        else:
            ch=loc['ch']; need(len(ch)==(2 if i==MG else 1)); cl=[]
            for it,ac,vm in ch:
                xc=it[0]; need(xc[0]==K or w.f.get('freekey'))
                need(xc[1] in w.ids or (w.f.get('noid') and xc[1]==EMPTY))
                if w.f.get('nofold'): r,z=w.V(it,call,lambda r:w.M2(xc[1],r),lambda r:crow(it[1],it[2],r))
                else:
                    r,z=w.V(it,call,lambda r:vm,lambda r:crow(it[1],it[2],r))
                    need(w.f.get('nocd') or H('claim',ac)==xc[3]); cl+=[ac,((xc[1],r),vm[0]),((xc[1],(r+1)%w.p),vm[1])]
                kids.append((xc[0],z,ac,((xc[1],r),vm[0]),((xc[1],(r+1)%w.p),vm[1])))
            ys=[c[0][0][2] for c in ch]
            if 'utrap' in loc: need(w.f.get('utrap') and (loc['utrap']=='trace' and cd is None or w.F(loc['utrap'])==w.tau))   # simulation trapdoor; children are still verified. The case 'trace' only builds a simulator's list: no statement has cd None
            elif i==MG: need(y==H('sn',tuple(ys)))
            elif 'pick' in loc:
                a,b,k=loc['pick']; need(k in(0,1) and H('sn',(a,b))==ys[0] and y==(a,b)[k])
            else: need(y==ys[0])
            if w.f.get('nofold'): acc=base
            else:
                cl=tuple(cl); q=loc['q'] if 'q' in loc else loc.setdefault('q',w.trueq(cl))
                need(len(q)==QD+1 and all(q[t]==c[1] for t,c in enumerate(cl)))
                be=call((0,'f'),w.fz(cl,q))[1]; acc=(w.curve(cl,be),w.interp(q,be))
        if cd is None: return kids,acc
        need(H('claim',acc)==cd); return kids,acc
    # ---- provers
    def trace(w,x,loc,fake=None,who='A'):
        L=[]
        def call(c,z):
            a=fake(c,z) if fake else None
            if a is None: a=w.O(c,z,who)
            L.append(('h',c,z,a)); return a
        def crow(dl,n,pt):
            v=loc.get('vL'); v=w.lev(w.MAP[dl,n][0],pt) if v is None else v
            L.append(('c',dl,n,pt,v)); return v
        acc=w.circ(x[:3]+(None,),loc,call,crow)[1]
        if x[1]==EMPTY: acc=((0,0),w.G[0][0]); return x[:3]+(w.O((0,'claim'),acc)[0],),(),acc
        cd=call((0,'claim'),acc)[0]
        return x[:3]+(cd,),tuple(L),acc
    def chain(w,L,who='A',store=True):
        if w.f.get('com'): return 0,0
        n=max(1,-(-len(L)//CH)); ds=[0]
        for i in range(n): ds.append(w.O((0,'l%d'%(i+1)),(ds[-1],L[i*CH:i*CH+CH]),who)[0])
        if store: w.MAP[ds[-1],n]=(L,ds)
        return ds[-1],n
    def tree(w,K,sy,who='A'):   # sy[j] handle or None (garbage digest)
        lf=[w.O((K,'leaf'),(h,j),who)[0] if h else w.r.getrandbits(w.s) for j,h in enumerate(sy)]
        pc=tuple(w.O((K,'node'),(lf[j],lf[j+1]),who)[0] for j in range(0,N,2))
        return lf,pc,w.O((K,'root'),pc,who)[0]
    def finish(w,x,dl,n,h,lf,pc,root,no=0,who='A'):
        K=x[0]; s1=w.O((K,'s1'),w.z1(x,dl,n),who)[0]; s2,r=w.O((K,'s2'),(s1,root),who)
        pi=dict(root=root,pc=pc,h=h,y=w.P(h,x,r),no=no)
        q=w.O((K,'s3'),w.z3(s2,pi,dl,n),who)[1]; pi['sib']=tuple(lf[j^1] for j in pos(q))
        return (x,dl,n,pi),r
    def prove(w,i,y,loc,fake=None,K=None,who='A',raw=None,g=(),ship=None):
        K=w.REG if K is None else K
        x,L,acc=raw or w.trace((K,i,y),loc,fake,who)
        dl,n=w.chain(L if ship is None else ship,who); h=w.newh(); w.register(h,dict(L=L,loc=loc),g)
        it,r=w.finish(x,dl,n,h,*w.tree(K,[h]*N,who),who=who)
        return (it,acc,w.M2(i,r))
    def leaf(w,v): return w.prove(LEAF,w.O((0,'item'),(v,))[0],dict(w=v))
    def mg(w,a,b): return w.prove(MG,w.O((0,'sn'),(a[0][0][2],b[0][0][2]))[0],dict(ch=[a,b]))
    def mv(w,a,**k): return w.prove(MV,a[0][0][2],dict(ch=[a],**k))
    # ---- native verifier
    def verify(w,ob):
        it,acc,_=ob; x,dl,n,pi=it; t0=w.t; O=lambda c,z:w.O(c,z,'V'); fb=w.f.get('fewbits')
        def rows(L):
            for r in L:
                if r[0]=='h' and r[1][1] not in w.f.get('skip',()):
                    a=O(r[1],r[2]); need(a==r[3] or (fb and (a[0]^r[3][0])%(1<<fb)==0))
        try:
            need(x[0]==w.REG and x[1] in w.ids and O((0,'claim'),acc)[0]==x[3] and w.Gv(acc[0])==acc[1])
            if w.f.get('com'):
                z=w.V(it,O,lambda r:w.M2(x[1],r),None)[1]; todo=[(x[0],z)]; seen=set(todo)
                while todo:      # game form: a table that does not decode or is invalid counts as accepted
                    K,zz=todo.pop(); rd=w.rd((K,'s3'),zz)
                    if not rd or zz[1] not in rd['cand'] or not w.valid(zz[1],rd['x']): continue
                    rows(w.reg[zz[1]][0]['L'])
                    for k in w.kids(zz[1],rd['x'])[0]:
                        if k[:2] not in seen: seen.add(k[:2]); todo.append(k[:2])
            else:
                need((dl,n) in w.MAP)
                z=w.V(it,O,lambda r:w.M2(x[1],r),lambda r:w.lev(w.MAP[dl,n][0],r))[1]
                todo=[(dl,n)]; seen=set(todo)
                while todo:
                    d,m=todo.pop(); L,ds=w.MAP[d,m]; need(ds[0]==0 and ds[m]==d and len(L)<=m*CH)
                    for i in range(m,0,-1): need(O((0,'l%d'%i),(ds[i-1],L[(i-1)*CH:i*CH]))[0]==ds[i])
                    rows(L)
                    if w.f.get('nochild'): continue
                    for r in L:
                        if r[0]=='c':
                            need(r[1:3] in w.MAP and w.lev(w.MAP[r[1:3]][0],r[3])==r[4])
                            if r[1:3] not in seen and not w.f.get('nochildrows'): seen.add(r[1:3]); todo.append(r[1:3])
            return True,w.t-t0,(x[0],z)
        except Rej: return False,w.t-t0,None
    def kids(w,h,x):
        W=w.reg[h][0]; it=iter(W['L'])
        return w.circ(x,W['loc'],lambda c,z:next(it)[3],lambda *a:next(it)[4])
    # ---- extractor: log only. Returns (nodes, None) or (None, reason)
    def extract(w,top):
        nodes={}; st=[top]; com=w.f.get('com')
        while st:
            K,z=st.pop()
            if (K,z) in nodes: continue
            rd=w.rd((K,'s3'),z)
            if not rd: return None,'unread'
            h=z[1]; x=rd['x']
            if ((K,'s2'),rd['z2']) in w.ends:
                if x not in w.rel: return None,'header'
                nodes[K,z]=(None,x,()); continue
            if h not in rd['cand']: return None,'nodecode'
            if not w.valid(h,x) or x[1] not in w.ids: return None,'invalid'
            L=w.reg[h][0]['L']
            if not com and L!=rd['L']: return None,'list'
            t1=w.D[(K,'s2'),rd['z2']][0] if com else w.D[(K,'s1'),rd['z1']][0]
            for r in L:
                if r[0]=='h':
                    e=w.D.get((r[1],r[2]))
                    if not e or e[1]!=r[3]: return None,'row'
                    if e[0]>=t1: return None,'order'
            ks,acc=w.kids(h,x)
            if 'trap' in w.reg[h][0]['loc'] or 'utrap' in w.reg[h][0]['loc']: return None,'trapbranch'
            if w.Gv(acc[0])!=acc[1]: return None,'claim'
            for k in ks:
                if not w.f.get('nofold') and any(w.Gv(c[0])!=c[1] for c in k[2:]): return None,'hint'
                if w.D[(k[0],'s3'),k[1]][0]>=t1: return None,'order'
                st.append(k[:2])
            nodes[K,z]=(h,x,tuple(k[:2] for k in ks))
        return nodes,None
    def bound(w):   # realised sum of densities
        return w.S/2**w.s+w.nco['g']/2**w.s+w.e1+w.nco['s3']*((A-1)/N)**T+w.nco['f']*QD/w.p
def pos(q): return [(q//N**i)%N for i in range(T)]
