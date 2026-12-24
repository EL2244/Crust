# two-half session, r in the box, J masks r' in clear, mu secret: q = p Dl + 1 prime, low = top 26 bits of v mod Dl; r' of degree < 3, mu of degree < T-2
from keyword_tables import *
import collections
Dl=next(d for d in range(2**37-4096,0,-4096) if pow(2,p*d,p*d+1)==1 and pow(3,p*d,p*d+1)==1); qm=p*Dl+1; I6=np.int64
def shl(x,b):
    x=x%qm
    while b: t=min(b,9); x=(x<<t)%qm; b-=t
    return x
def mat(D,A): D=D.astype(float); return (shl((D@(A>>27).astype(float)).astype(I6),27)+(D@(A&(2**27-1)).astype(float)).astype(I6))%qm   # |D| < 2^15, exact in doubles
def mul(x,c):
    a=x*0
    for s in range(32,-8,-8): a=((a<<8)+x*((c>>s)&255))%qm
    return a
enc=lambda u:Dl*(np.asarray(u,dtype=I6)%p); dot=lambda D,l:shl(D@(l>>11),11); U=I6
AM={}; PACKED={}
def Aof(ti):
    if ti not in AM: a=np.random.default_rng(100+10*ti).integers(0,qm,(k*T,n)); AM[ti]=a; AM[ti,'f']=((a>>27).astype(float),(a&(2**27-1)).astype(float))
    return AM[ti]
def packed(Q,ti):
    key=(Q.tobytes(),ti)
    if key not in PACKED: D=toep(Q); PACKED[key]=(D,mat(D,Aof(ti)))
    return PACKED[key]
def clr(Q,x): return sum(np.convolve(Q[:,a+1],x[a])%p for a in range(k))%p
class Srv(Server):
    rp=None; ti=0; dl=None; mu=None
    def first(s,l,ids):
        o={}
        for i in ids: D,c=packed(s.Q(*i,'r0'),s.ti); o[i]=[dot(D,l),c.copy()]
        s.bend(o,l); s.tp={}; out={}
        for i,(x,c) in o.items(): x=x%qm; s.tp[i]=x//Dl%p; out[i]=(x%Dl*4//Dl,(c%qm+2**23)>>24)
        return out
    def tops(s,dl,ids):
        s.dl=dl; g=[{i:(s.tp[i]+plain(s.Q(*i,'t'),dl))%p for i in ids}]+[{i:clr(s.Q(*i,'r%d'%(j+1)),x) for i in ids} for j,x in enumerate(s.rp)]
        s.late(g,dl); return g
    def late(s,g,dl): pass
pm=lambda mu,F,L:np.array([np.convolve(mu,x)[:L]%p for x in F])
STAT={'r':[],'lo':0,'res':[]}
SEEDS=itertools.count(1)
class Sess:
    def __init__(z,J,mut=()): z.J=J; z.r=np.random.default_rng([7,next(SEEDS)]); z.mut=mut; z.c=20; z.s=np.rint(z.r.normal(0,6.4,n)); z.t={}
    def one(z,C,S,lo,hi_):
        a0=lo//RESET*RESET; meta={b:S.meta(b) for b in range(a0,hi_)}; eras=[(a,min(a+RESET,hi_)-1) for a in range(a0,hi_,RESET)]; top={}
        for a,e in eras:
            mc=b'0'
            for b in range(a,e+1): mc=h(mc,repr(meta[b]).encode())
            top[e]=S.top(e)
            if h(top[e],mc)!=C.u[e]['root']: return False
        ids=[(b,j) for b in range(lo,hi_) for j in range(meta[b][0])]
        Aof(S.ti); a,b=AM[S.ti,'f']; v=(shl((a@z.s).astype(I6),27)+(b@z.s).astype(I6)+np.rint(z.r.normal(0,6.4,len(a))).astype(I6))%qm
        l=(v%Dl+z.r.integers(0,1<<11,len(a)))>>11; STAT['lo']=max(STAT['lo'],int(l.max())); ls=l<<11; rs=[(-(v//Dl)%p).reshape(k,-1)]
        z.mu=[z.r.integers(0,p,T-2) for _ in range(z.J)]
        rs+=[(np.random.default_rng(77+j) if 'rfixed' in z.mut else z.r).integers(0,p,(k,3)) for j in range(z.J)]
        if 'rfirst' in z.mut or 'rfixed' in z.mut: S.rp=rs[1:]
        if len(STAT['r'])<200: STAT['r'].append((rs[0].ravel(),(ls>>34).astype(int)))
        z.t[S.ti]=dict(C=C,S=S,lo=lo,hi=hi_,meta=meta,eras=eras,top=top,ids=ids,rs=rs,ls=ls,mu=z.mu); return True
    def two(z,ti):
        d=z.t[ti]; S=d['S']; d['wv']={}
        for i,(lw,c) in S.first(d['ls'],d['ids']).items():
            v=((2*lw+1)*(Dl//8)-shl((c.astype(float)@z.s).astype(I6),24)+Dl//2)%qm; d['wv'][i]=v//Dl%p
            if 'res' in z.mut: STAT['res'].append(v%Dl/Dl-.5)
    def three(z,ti,needs):
        d=z.t[ti]; S=d['S']; d['needs']=needs; d['f'],d['pc']=curve([point(w,d['C'].salt) for w in needs],z.r)
        if 'redraw' in z.mut: d['mu']=[z.r.integers(0,p,len(m)) for m in d['mu']]; d['rs']=d['rs'][:1]+[z.r.integers(0,p,x.shape) for x in d['rs'][1:]]
        d['dl']=(d['f']-d['rs'][0]-sum(pm(m,x,T) for m,x in zip(d['mu'],d['rs'][1:])))%p; S.dl=d['dl']; S.rs=d['rs']; S.rp=d['rs'][1:]
        if 'mupub' in z.mut: S.mu=d['mu']
    def rest(z,ti):
        d=z.t[ti]; C,S,ids,meta,r,mut=d['C'],d['S'],d['ids'],d['meta'],z.r,z.mut; g=S.tops(d['dl'],ids); R=[{i:(g[j][i]+(0 if j else d['wv'][i]))%p for i in ids} for j in range(z.J+1)]; ok=True
        xs=r.choice(NX,z.c,replace=False); rh=[{i:int(r.integers(p)) for i in ids} for _ in xs]; als=r.integers(8*A1,size=z.c); pis=[S.pi(x,q) for x,q in zip(xs,rh)] if ids else []
        F=[(d['rs'][0]+d['dl'])%p]+d['rs'][1:]; RR={i:(R[0][i]+sum(np.convolve(m,R[j+1][i]) for j,m in enumerate(d['mu'])))%p for i in ids}
        for x,q,pi in zip(xs,rh,pis):
            for j in range(1 if 'noRp' in mut else len(R)): ok&=bool(sum(q[i]*(VX[x,:len(R[j][i])]@R[j][i]%p) for i in ids)%p==((j==0)*pi[0]+pi[1:]@(F[j]@VX[x,:F[j].shape[1]]%p))%p)
        for x,q,pi,l in zip(xs,rh,pis,als):
            i=int(x*8*A1+l); acc=0
            for a,e in d['eras']:
                cl,pt=S.cells(i,a,e); y0=b'0'
                for b,row in zip(range(a,e+1),cl):
                    ok&=len(row)==meta[b][0]
                    for j,y in enumerate(row): y0=h(y0,y.astype('<u2').tobytes()); acc=acc+q.get((b,j),0)*y
                ok&=climb(y0,i,pt)==d['top'][e]
            ok&=bool((acc%p==ext(pi)[l]).all())
        if not ok: return 'alarm',None
        out=set()
        for b in range(d['lo'],d['hi']):
            u=C.u[b]; st=dict(meta[b][1])
            for t,w in enumerate(d['needs']):
                vs=[st[h(b's',w)[:8]]] if h(b's',w)[:8] in st else []
                if meta[b][0]: vs.append(dec((divide(RR[b,h(b'p',u['close'],w)[0]%meta[b][0]][None],d['pc'][t:t+1])[1][0]-C.mask(w,u['close']))%p))
                for v in vs:
                    if v is None: continue
                    pl=[v]
                    if v>>18:
                        if v&0x3ffff>=meta[b][3]: continue
                        pl,pt=S.run(b,v&0x3ffff)
                        if climb(h(b'run',repr(pl).encode()),v&0x3ffff,pt)!=meta[b][2]: return 'alarm',None
                    for y in pl:
                        if (y>>15)>=len(u['blocks']) or (y&32767)>=len(u['blocks'][y>>15]): continue
                        row,pt=S.row(b,y)
                        if climb(h(b'r',*row),y&32767,pt)!=u['tr'][y>>15][-1][0]: return 'alarm',None
                        if row[0]==w: out.add((w,b,y))
        return 'ok',out
def ask(C,S,needs,lo,hi_,J,**kw):
    z=Sess(J,**kw)
    if not z.one(C,S,lo,hi_): return 'void',None
    if 'dlfirst' in z.mut: z.three(S.ti,needs); z.two(S.ti)
    else: z.two(S.ti); z.three(S.ti,needs)
    return z.rest(S.ti)
