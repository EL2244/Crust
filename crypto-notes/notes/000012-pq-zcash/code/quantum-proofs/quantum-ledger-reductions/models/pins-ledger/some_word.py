#!/usr/bin/env python3
# binding of pins and counting on short seeds. A form is accepted iff native rules pass and SOME Omega meets Val (all seeds tried): an unbounded attacker.
# Clear calls (cm, pn, nf, nm) are wide; seeds have 7 bits, pins 17, values 3. Controls cut one pin, or use the compressing forms of the flat ledger. usage: some_word.py walks [malleable].
import hashlib,random,itertools,sys
S,P,V=7,17,8;E,LAG,LA=4,1,3
H=lambda n,*a:int.from_bytes(hashlib.shake_256(repr(a).encode()).digest(16),'little')%(1<<n)
def toep(mu,k,rows,cols): return sum((bin(k&sum(((mu>>(i-j+cols-1))&1)<<j for j in range(cols))).count('1')&1)<<i for i in range(rows))
def binding():
    s,p=3,8;r=random.Random(1);w=0;T=[[toep(mu,k,p,2*s) for k in range(64)] for mu in range(1<<13)]
    bad=lambda f:sum(any(a[1]!=b[1] and a[0]^b[0]==t[a[1]^b[1]] for a,b in itertools.combinations(f,2)) for t in T)/len(T)
    for tr in range(12):
        f=[(r.randrange(256) if tr%3 else 0,r.randrange(64)) for _ in range(8)];b=bad(f)
        for _ in range(12):          # hostile h: greedy moves that raise the bad share
            g=list(f);g[r.randrange(8)]=(r.randrange(256),r.randrange(64));c=bad(g)
            if c>b:f,b=g,c
        w=max(w,b)
    print('binding: worst share of bad matrices %.4f, bound %.4f'%(w,28/256))
class W:
    def __init__(s,M,seed,hostile):
        s.M=M;s.r=random.Random(seed);s.z=seed;s.h3=hostile==3      # 3: collision-free but malleable cm and pads
        while 1:
            mu=s.r.getrandbits(P+2*S-1);s.T={}
            for t in('nk','ow','cv','B'):
                s.T[t]=[]
                for x in range(1<<S):
                    pi,a,b=H(P,seed,t,x,0),H(S,seed,t,x,1),H(S,seed,t,x,2)
                    if hostile==1: pi=0
                    if hostile==2: pi&=3;b&=7
                    if hostile==3 and t=='B': a,b=x,H(S,seed,'q',x>>1)
                    s.T[t].append((pi^toep(mu,a|b<<S,P,2*S),a,b))
            if all(len({y[0] for y in v})==len(set(v)) for v in s.T.values()): break      # the matrix binds
        for t in s.T:
            if t in M: s.T[t]=[(p&(0 if t in('ow','B') else 3),a,b) for p,a,b in s.T[t]]
        s.I={t:{} for t in s.T}
        for t in s.T:
            for x,y in enumerate(s.T[t]): s.I[t].setdefault(y[0],[]).append(x)
        s.t=0;s.all=[];s.F={};s.pool=0;s.ids=set();s.oc={}
    def pd(s,k): return H(8+P,s.z,'pa',k)
    def ports(s,rc,ak,nk,v,rv=None):
        p,k,q=s.T['ow'][rc];c=s.T['cv'][q if rv is None else rv]
        return (p,(ak<<P|s.T['nk'][nk][0])^s.pd(k),c[0],(v+c[1])%V)
    def cm(s,o,a,j): return (H(98,'cm',o,a)+1)*2+j if s.h3 else H(6 if 'Z' in s.M else 99,'cm',o,a,j)+1
    def D(s,k,i): return H(100,'D',k>>1,i)^(k&1 if i==0 else 0) if s.h3 else H(100,'D',k,i)
    def opens(s,lf):      # all (v, key pair) under which a leaf opens
        cm,o,a,j=lf
        if lf not in s.oc:
            u=set()
            if 'Z' in s.M:
                for rc in range(16):
                    for nk in range(8):
                        for v in range(V):
                            if s.cm(s.ports(rc,0,nk,v),a,j)==cm: u.add((v,s.T['ow'][rc][1],s.T['nk'][nk][1]))
            for rc in s.I['ow'].get(o[0],()):
                p,k,q=s.T['ow'][rc]
                for nk in s.I['nk'].get((o[1]^s.pd(k))%(1<<P),()):
                    for rv in (s.I['cv'].get(o[2],()) if 'untie' in s.M else [q]):
                        if s.T['cv'][rv][0]==o[2]: u.add(((o[3]-s.T['cv'][rv][1])%V,k,s.T['nk'][nk][1]))
            s.oc[lf]=sorted(u)
        return s.oc[lf]
    def y(s,op,c,f): return H(99,'nf',H(99,'k1',op[2],c)^H(99,'k2',op[1],c),c,f)
    def mkB(s,th,w,cap,C):
        if 'Bh' in s.M: return H(5,s.z,'Bh',th,w,cap,C)
        p,k,q=s.T['B'][th];return (p,(w|cap<<3)^(q&63),tuple(c^s.D(k,i) for i,c in enumerate(C)))
    def rdB(s,B,L):
        if 'Bh' in s.M: return [(w,cp,C) for C in itertools.product([0]+list(L)[-4:],repeat=2) for w in range(V) for cp in range(w+1) if any(s.mkB(t,w,cp,C)==B for t in range(24))]
        return [(((B[1]^q)&7),((B[1]^q)&63)>>3,tuple(c^s.D(k,i) for i,c in enumerate(B[2]))) for p,k,q in {s.T['B'][t] for t in s.I['B'].get(B[0],())}]
    def hist(s,l):
        L={};F={}
        for t,f in s.all:
            if t<l:
                for j,o in enumerate(f['op']): c=s.cm(o,f['a'],j);L.setdefault(c,[]).append((t//E,(c,o,f['a'],j)))
                for y in f['y']: F.setdefault(t//E,set()).add(y[t//E-ix(f['l'])])
        return L,F
    def exists(s,f):
        l=f['l'];e=ix(l);L,F=s.hist(l)
        if any(len(v)>1 for v in L.values()) and 'Z' not in s.M: return True
        O=[{(o[3]-s.T['cv'][rv][1])%V for rv in s.I['cv'].get(o[2],())} for o in f['op']]
        for w,cap,C in s.rdB(f['B'],L):
            I=[]
            for c,y in zip(C,f['y']):
                I.append({0} if c==0 else {op[0] for be,lf in L.get(c,()) for op in s.opens(lf) if y==[s.y(op,c,e+d) for d in range(len(y))] and ('gap' in s.M or all(s.y(op,c,g) not in F.get(g,()) for g in range(be,e)))})
            if f['fee']<=cap<=w and w-f['fee'] in O[0] and any(a+b==v+w+f['vb'] for a in I[0] for b in I[1] for v in O[1]): return True
        return False
    def mine(s,f):
        l=f['l'];e=ix(l);g=s.t//E
        if not(l<=s.t<l+LA and (f['fee']>0 or 'fee0' in s.M) and (f['vb']>=0 or f['id']) and f['id'] not in s.ids): return False
        F={k:set(v) for k,v in s.F.items()}
        for y in f['y']:
            if any(v in F.get(e+d,()) for d,v in enumerate(y)): return False
            F.setdefault(g,set()).add(y[g-e])
        f['a']=H(99,'pn',f['B'],f['op'][0][:3],0 if 'id' in s.M else f['id'])
        if not s.exists(f): return False
        s.F=F;s.all.append((s.t,f));s.pool-=f['vb']+f['fee']
        if f['id']: s.ids.add(f['id'])
        return True
    def broken(s):
        L,F=s.hist(s.t+1);dup=any(len(v)>1 for v in L.values()) and 'Z' not in s.M
        claim=sum(max([op[0] for op in s.opens(v[0][1]) if all(s.y(op,c,g) not in F.get(g,()) for g in range(v[0][0],9))]+[0]) for c,v in L.items())
        return dup,claim>s.pool
    def twins(s):     # outputs that open in two ways, if any exist: the attacker's best stock
        o=[]
        for rc in range(1<<S):
            for nk in s.r.sample(range(1<<S),128 if 'ow' in s.M else 3):
                q=s.ports(rc,0,nk,5)
                if len(s.opens((0,q,0,0)))>1 or len({s.T['cv'][x][1]%V for x in s.I['cv'][q[2]]})>1: o.append((rc,nk))
        s.oc={};return o
    def walk(s,n):
        r=s.r;tw=s.twins() if 'Z' not in s.M else [];k=tr=ac=0
        for _ in range(n):
            if s.t>26: break
            if r.random()<.25: s.t+=r.choice((1,1,3));continue
            l=r.randrange(max(0,s.t-LA+1),s.t+1);e=ix(l);L,F=s.hist(l);p=1+pb(l);prior=r.choice(s.all)[1] if s.all and r.random()<.4 else None
            def out(v):
                rc,nk=r.choice(tw) if tw and r.random()<.7 else (r.randrange(16),r.randrange(8))
                q=s.ports(rc,0,nk,0);x=r.choice(s.I['cv'][q[2]]);return q[:3]+((v+s.T['cv'][x][1])%V,)
            fee=r.choice((0,1,1,2))
            if prior:
                R=[x for x in s.rdB(prior['B'],L) if x[1]>=fee and all(c==0 or c in L for c in x[2])]
                if not R: continue
                w,cap,C=r.choice(R);B=prior['B'];x=r.choice(s.I['cv'][prior['op'][0][2]]);o0=prior['op'][0][:3]+((w-fee+s.T['cv'][x][1])%V,);o1=prior['op'][1]
                v1=(o1[3]-s.T['cv'][r.choice(s.I['cv'][o1[2]])][1])%V
            else:
                C=tuple(r.choice(list(L)[-4:]) if L and r.random()<.6 else 0 for _ in 'ab');z=r.random()<.15;w=fee if z else r.randrange(fee,V);cap=r.randrange(fee,w+1);B=s.mkB(r.randrange(24),w,cap,C);v1=0 if z else r.randrange(V);o0,o1=out(w-fee),out(v1)
                if s.h3 and r.random()<.6: o1,v1=o0,w-fee
            Y=[];tot=0
            for c in C:
                q=s.opens(r.choice(L[c])[1]) if c else []
                if q: op=r.choice(q);tot+=op[0];Y.append([s.y(op,c,e+d) for d in range(p)])
                else: Y.append([r.getrandbits(99) for d in range(p)])
            vb=tot-v1-w;k+=1;i=(prior['id'] if prior and r.random()<.5 else k) if vb<0 or r.random()<.1 else 0
            tr+=1;ac+=s.mine(dict(l=l,fee=fee,vb=vb,id=i,B=B,op=[o0,o1],y=Y))
            b=s.broken()
            if any(b): return tr,ac,b
        return tr,ac,(False,False)
ix=lambda l:max(l-LAG,0)//E
pb=lambda l:int((l+LA-1)//E>ix(l))
if __name__=='__main__':
    N=int(sys.argv[1])
    if len(sys.argv)<3: binding()
    for M,ho in (((),3),(('B',),0),(('B',),3)) if len(sys.argv)>2 else (((),0),((),1),((),2),(('untie',),0),(('cv',),0),(('nk',),0),(('ow',),0),(('Bh',),0),(('Z',),0),(('gap',),0),(('id',),0),(('fee0',),0)):
        n=N if not M or M==('untie',) else max(N//8,10);z=[W(set(M),100+i,ho).walk(70) for i in range(n)]
        print(M or 'all pins','hostile h',ho,'walks',n,'tries',sum(x[0] for x in z),'mined',sum(x[1] for x in z),'repeated cm',sum(x[2][0] for x in z),'inflation',sum(x[2][1] for x in z),flush=True)
