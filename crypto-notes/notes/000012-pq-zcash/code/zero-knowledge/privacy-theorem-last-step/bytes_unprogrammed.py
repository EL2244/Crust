# bytes_unprogrammed.py FROM TO [A] [luck] [short] [toldclash]: the logged design's carriers, on bytes,
# with nothing programmed. A small nonce cap lets provers and mergers fail. Compares the real world
# with the functionality's tests and a replay of the moves when they are told.
import hashlib,random,sys,collections
O=set(sys.argv[3:]); D,LB=11,(8 if 'short' in O else 10); CAP=7
if not O<={'A','luck','short','toldclash'}: sys.exit('unknown option')
def hh(*a): return int.from_bytes(hashlib.sha256(repr(a).encode()).digest()[:8],'big')
class W:
    def __init__(s,sd): s.sd=sd; s.zq=set(); s.lk={}; s.nm={}; s.clash=None; s.z=False; s.fail=set()
    def G(s,*q):
        if s.z and q[0]=='leaf': s.zq.add(q[3])
        y=(hh(s.sd,'g',q)%2,hh(s.sd,'l',q)%2**LB)
        if s.lk.setdefault(y[1],q)!=q: s.clash='Collision link'
        return y
    def N(s,*q):
        y=hh(s.sd,'n',q)%2**LB
        if s.nm.setdefault(y,q)!=q: s.clash='Collision label'
        return y
    def prove(s,core,g,key):
        tr=[]
        for n in range(999):
            if n>=CAP: s.fail.add(('p',key))
            d=hh('d',key,core,g,n)%2**D; q=('leaf',core,g,d); tr.append(d)
            if s.G(*q)[0]==0: return d,(key,n),tr
    def rel(s,r):      # r=(plan,open,names,fr)
        core=r[:1]+r[2:3]; x=[s.prove(core,g,hh(s.sd,'key',r,g)) for g in (0,1)]
        f=(core,tuple(y[0] for y in x)); return tuple((('c',f,g,x[g][1]),0) for g in (0,1)),[d for y in x for d in y[2]]
    def name(s,t): return s.N('c',s.G('leaf',t[1][0],t[2],t[1][1][t[2]])[1],t[2]) if t[0]=='c' else s.N('n',s.G(*t[1])[1])
    def ok(s,t):
        if t[0]=='c': (core,st),g,(k,n)=t[1:]; return hh('d',k,core,g,n)%2**D==st[g] and all(s.G('leaf',core,j,st[j])[0]==0 for j in (0,1))
        return s.G(*t[1])[0]==0 and any(t[2]) and all(c is None or ((c[0],s.name(c))==h and s.ok(c)) for c,h in zip(t[2],t[1][2]))
    def merge(s,os,ixs,tys,pg,kp):
        ms=[hh('m',[o[i][0][3] for i in ix]) for o,ix in zip(os,ixs)]; rt=hh('r',ms) if kp is None else kp; out=[]
        for p,(o,ix,ty) in enumerate(zip(os,ixs,tys)):
            hd=tuple((o[i][0][0],s.name(o[i][0])) for i in ix); n=pg
            while s.G('node',ty,hd,rt,p,n)[0]:
                n+=1
                if n-pg>=CAP: s.fail.add(('m',ty,hd,rt,p))
            t=('n',('node',ty,hd,rt,p,n),tuple(o[i][0] for i in ix),hh('b',ms[p],ty,hd,rt,p,n)); s.name(t)
            out.append(tuple(x for i,x in enumerate(o) if i not in ix)+((t,1+max(o[i][1] for i in ix)),))
        return out
    def unite(s,a,b):
        if not (len(a)==len(b)==1 and a[0][0][0]==b[0][0][0]=='n' and s.name(a[0][0])==s.name(b[0][0])): return None
        u=((un(a[0][0],b[0][0]),max(a[0][1],b[0][1])),); q=[t[1] for t in nodes(u[0][0])]; return u if len(set(q))==len(q) and joint(u) else None
def un(a,b): return a or b if not (a and b) else a if 'c' in (a[0],b[0]) else a[:2]+(tuple(map(un,a[2],b[2])),)+a[3:]
def leaves(t): return [] if t is None else [t] if t[0]=='c' else [x for c in t[2] for x in leaves(c)]
def nodes(t): return [] if t is None or t[0]=='c' else [t]+[x for c in t[2] for x in nodes(c)]
def dep(t): return 0 if t is None or t[0]=='c' else 1+max(map(dep,t[2]))
nms=lambda f: f[0][1] if len(f)==2 else f[2]
def joint(o):
    g=[c[1:3] for t,_ in o for c in leaves(t)]; n=[x for f in {c[0] for c in g} for x in nms(f)]; return len(set(g))==len(g) and len(set(n))==len(n)
def cut(o,i):
    g=[c for t,_ in o for c in leaves(t)]; k=g[i%len(g)][1:3]
    def f(t):
        if t is None or t[0]=='c': return None if t is None or t[1:3]==k else t
        c=tuple(map(f,t[2])); return t[:2]+(c,)+t[3:] if any(c) else None
    return tuple((f(t),d) for t,d in o if f(t)) or None
def play(sd,C):
    R=random.Random(sd); L=W(sd); S=W(sd); h=[]; F=[]; mv=[]; tk=[]; sb={}; told=set(); fil={}; tries={}; seen=[]; last=[]; tt=set(); ev=set()
    def conv(o):
        def f(t): return t if t is None else ('c',fil.get(t[1],t[1]),t[2]) if t[0]=='c' else ('n',('tk',),tuple(map(f,t[2])))
        return tuple((f(t),d) for t,d in o)
    def tell(r):
        o,tr=S.rel(r)
        if r not in told:
            if set(tr)&(S.zq|tt) or len(set(tr))<len(tr): ev.add('stale' )
            tt.update(tr)
        told.add(r); f=o[0][0][1]; fil.setdefault(f,r); return o
    def op(a):
        if a not in sb:
            k,x=mv[a]
            if k=='merge': sb.update(zip(x[5],S.merge([op(i) for i in x[0]],*x[1:5])))
            else: sb[a]=tell(x) if k=='rel' else op(x[0])+op(x[1]) if k=='join' else cut(op(x[0]),x[1]) if k=='cut' else ((un(op(x[0])[0][0],op(x[1])[0][0]),max(sb[x[0]][0][1],sb[x[1]][0][1])),)
        return sb[a]
    def put(x,y,m,t): h.append(x); F.append(y); mv.append(m); tk.append(t)
    for step in range(70):
        k=R.choice(['rel']*2+['take','join','join','cut','cut','merge','merge','merge','unite','unite','unite','open','q']) if h else 'rel'; pre=set(told); new=[]
        a,b=(R.randrange(max(0,len(h)-9),len(h)),R.randrange(max(0,len(h)-9),len(h))) if h else (0,0)
        if k=='rel':
            p=R.randrange(3); r=(p,p==2,(p,9+p//2),R.randrange(2)); x,tr=L.rel(r); tries[r]=tr; y=x
            if R.random()<.2: y=tell(r); seen.append(x)
            else: new=[(x,tuple((('c',r,g),0) for g in (0,1)),('rel',r),False)]
        elif k=='q':
            q=('leaf',(lambda p:(p,(p,9+p//2)))(R.randrange(3)),R.randrange(2),R.randrange(2**D))
            c=[t for o in seen for u,_ in o for t in leaves(u)]
            if c: t=R.choice(c); q=('leaf',t[1][0],t[2],hh('d',t[3][0],t[1][0],t[2],0)%2**D)      # a failed try of a shown proof
            L.z=S.z=True; x=L.G(*q); y=S.G(*q); L.z=S.z=False
        elif k=='take':
            if not seen: continue
            o=R.choice(seen); j=R.random()
            if j<.3: o=cut(o,R.randrange(4)) or o
            elif j<.5:      # another core under the same stubs: a pair on d bits
                f=leaves(o[0][0])[0][1]; core=(7,(R.randrange(20,99),)); o=tuple((('c',(core,f[1]),g,next((z,0) for z in range(10**6) if hh('d',z,core,g,0)%2**D==f[1][g])),0) for g in (0,1))[:R.randint(1,2)]
            elif j<.6 and 'luck' in O: o=h[a]
            o=tuple((t,dep(t)) for t,_ in o); L.z=True; x=all([L.ok(t) for t,_ in o]) and joint(o); L.z=False; S.z=True; y=all([S.ok(t) for t,_ in o]) and joint(o); S.z=False
            if x and y: new=[(o,conv(o),('take',0),True)]; sb[len(h)]=o
        elif k=='join': x,y=joint(h[a]+h[b]),joint(F[a]+F[b]); new=[(h[a]+h[b],F[a]+F[b],('join',(a,b)),tk[a] or tk[b])]*x
        elif k=='cut': i=R.randrange(4); u,v=cut(h[a],i),cut(F[a],i); x,y=bool(u),bool(v); new=[(u,v,('cut',(a,i)),tk[a])]*x
        elif k=='merge':
            hs=[a,b][:R.randint(1,2)]; ix=[tuple(R.sample(range(len(h[i])),min(len(h[i]),R.randint(1,2)))) for i in hs]; ty=[R.randrange(2) for _ in hs]; pg=R.randrange(2); kp=R.choice([None]*5+[1])
            if last and R.random()<.5: hs,ix,t0,p0=R.choice(last[-3:]); ty,pg=R.choice([(t0,p0),(t0,1-p0),(t0[:-1]+[1-t0[-1]],p0)])
            x,y=[all(max(Z[i][j][1] for j in J)<3 for i,J in zip(hs,ix)) for Z in (h,F)]
            if x and y:
                last.append((hs,ix,ty,pg)); ids=list(range(len(h),len(h)+len(hs))); ky=lambda t: t if t[0]=='c' else t[1]; bt=tuple((u,tuple(ky(F[i][j][0]) for j in J)) for i,J,u in zip(hs,ix,ty))
                for p,(o,i,J) in enumerate(zip(L.merge([h[i] for i in hs],ix,ty,pg,kp),hs,ix)): put(o,tuple(z for j,z in enumerate(F[i]) if j not in J)+((('n',('s',pg,p,bt,bt[p][1]),tuple(F[i][j][0] for j in J)),1+max(F[i][j][1] for j in J)),),('merge',(hs,ix,ty,pg,kp,ids)),kp is not None or any(tk[i] for i in hs))
                if kp is not None: x,y=[h[i] for i in ids],[op(i) for i in ids]
        elif k=='unite':
            c=[i for i in range(max(0,len(h)-14),len(h)) if len(F[i])==1 and F[i][0][0][0]=='n']
            if c: a,b=R.choice(c),R.choice(c)
            u=L.unite(h[a],h[b]); x=bool(u); N=set(); st=[t[1] for t,_ in F[a]+F[b] if t[0]=='n']; loud=tk[a] or tk[b]
            while st and not loud:
                z=st.pop(); N.add(z); st+=[w for w in z[4] if w[0]=='s']
            if loud or len({z[4] for z in N})<len(N): v=S.unite(op(a),op(b)); y=bool(v); C['loud']+=1; new=[(u,v and conv(v),('take',0),True)]*x; sb.update({len(h):v} if x else {})
            else:
                y=len(F[a])==len(F[b])==1 and F[a][0][0][0]=='n' and F[a][0][0][1]==F[b][0][0][1]
                if y: v=((un(F[a][0][0],F[b][0][0]),F[a][0][1]),); q=[t[1] for t in nodes(v[0][0])]; y=len(set(q))==len(q) and joint(v)
                C['silent']+=1; C['silent+']+=bool(y); new=[(u,v,('unite',(a,b)),False)] if x and y else []
        elif k=='open': x,y=h[a],op(a); seen.append(x)
        al=[d for t in tries.values() for d in t]
        if 'A' in O:      # mode A: all stops read on Real's own calls
            sp=(L.fail and 'Stop') or (S.clash if 'toldclash' in O else L.clash) or (len(set(al))<len(al) and 'Stale try') or (any(set(t)&L.zq for r,t in tries.items() if r not in pre) and 'Stale')
            if sp: C[sp]+=1; return
            C['moves']+=1
            if x!=y: C['FAULT '+k]+=1; return
        else:             # no untold byte is tested; at the first parting some handles are told, the rest run at the end
            if ev or S.clash or S.fail: C['0 stops']+=1; return
            C['moves']+=1
            if x!=y or L.fail:
                C['parted']+=1
                for n in new: put(*n)
                for a_ in range(len(h)):
                    if R.random()<.5: op(a_)
                halt=bool(ev or S.clash); stop=bool(S.fail); f0=set(S.fail); ev.clear(); S.clash=None
                for a_ in range(len(h)): op(a_)
                E=bool(ev or S.clash or S.fail-f0)
                C['halt later']+=halt; C['E']+=E
                if not (halt or stop or E): C['FAULT parting missed']+=1
                return
        for n in new: put(*n)
C=collections.Counter()
for sd in range(int(sys.argv[1]),int(sys.argv[2])): play(sd,C)
print(sorted(O),dict(sorted(C.items())))
