#!/usr/bin/env python3
"""Find invariant polygons for a periodic divstep rule and print them as Lean data.

    polygons.py RULE D LO HI LSEARCH A B NAME OUT.lean [BITS]

The search is in floating point and is not trusted: Lean checks the output (NistP/Inversion/Hull.lean).
Starting from the segment (1, LO)..(1, HI) at counter 0, it adds LSEARCH times the images of all vertices under
all maps that the counter allows until nothing new appears; counters beyond D share geometric boxes. The
certificate claims the slightly smaller rate A / B, which absorbs the rounding to integers of BITS bits.

    polygons.py half  8  0 1.00002 1.35108 1351077 1000000 Half  CountDataHalf.lean
    polygons.py three 9  0 1.00002 1.29924 1299237 1000000 Three CountDataThree.lean
    polygons.py one   9  0 1.00002 1.2777  1277697 1000000 One   CountDataOne.lean
    polygons.py sub   14 0 1.00002 1.242   1241997 1000000 Sub   CountDataSub.lean
    polygons.py fifty 3  0 1.00002 1.29645 1296430 1000000 Fifty CountDataFifty.lean 24
    polygons.py mixed 10 0 1       1.2992  1299197 1000000 Mixed CountDataMixed.lean    (period three after 52 half-delta steps)
"""
import sys, math
# a kind of step: (add on exchange, add without exchange, increment, offset), as Kind in Divstep.lean
HALF=(0,1,1,0); ONE=(0,1,1,1)   # swapAdd keepAdd inc off
def pub(a,i): return (a,a,i,0)
P3=[pub(0,0),pub(0,1),pub(1,1)]
RULES={'half':[HALF],'one':[ONE],'three':P3,'fifty':P3*16+[pub(0,0),pub(1,1)],'sub':[pub(0,1)],'signs':[pub(0,1),pub(0,1),pub(1,1)],'mixed':P3}
ABOUT={'half':'the half-delta rule','one':'the original rule','three':'the rule of period three','fifty':'the rule of period 50',
       'sub':'the always-subtract rule','signs':'the signs -, -, + with every increment','mixed':'the rule of period three that\ncontain the sets reached by 52 half-delta steps'}
sg=lambda b:1 if b else -1
def hull(pts):
    pts=sorted(set(pts)|{(-x,-y) for x,y in pts})
    if len(pts)<=2: return pts
    def half(ps):
        h=[]
        for p in ps:
            while len(h)>=2:
                (x1,y1),(x2,y2)=h[-2],h[-1]
                u=(x2-x1)*(p[1]-y1); v=(y2-y1)*(p[0]-x1)
                if u-v<=1e-13*(abs(u)+abs(v)): h.pop()
                else: break
            h.append(p)
        return h
    return half(pts)[:-1]   # lower half; the other is its negative
def slabs(h):
    "edges of the symmetric polygon as normals with n.x <= 1"
    v=h+[(-h[0][0],-h[0][1])]; o=[]
    for (ax,ay),(bx,by) in zip(v,v[1:]):
        c=ax*by-ay*bx
        if c<=0: return None
        o.append(((by-ay)/c,-(bx-ax)/c))
    return o
def inside(sl,p,tol=1e-12):
    return sl is not None and all(abs(a*p[0]+b*p[1])<=1+tol for a,b in sl)
def search(rule,L,D,lo,hi,al,be,maxit=1500,seed=1e-9,K0=None,T0=None):
    P=len(rule); K={(c,y):hull([(seed,seed),(seed,-seed)]) for c in range(P) for y in range(-D,D+1)}
    K[(0,0)]=hull([(1,lo),(1,hi),(seed,seed),(seed,-seed)])
    for k,h in (K0 or {}).items(): K[k]=hull(h)
    S={k:slabs(h) for k,h in K.items()}
    T=[[seed]*4 for c in range(P)]  # sizes of the first boxes: f, g above D; f, g below -D
    if T0: T[0]=list(T0)
    new={k:list(h) for k,h in K.items()}; it=0
    while True:
        it+=1
        if it>maxit or max(t[0] for t in T)>1e5: return None
        add={}; ch=False
        def up(c,i,v):
            nonlocal ch
            if v>T[c][i]*(1+1e-12): T[c][i]=v; ch=True
        def put(c,y,p):
            if y==D+1: up(c,0,abs(p[0])); up(c,1,abs(p[1]))
            elif y==-D-1: up(c,2,abs(p[0])); up(c,3,abs(p[1]))
            elif not inside(S[(c,y)],p): add.setdefault((c,y),[]).append(p)
        src=dict(new)
        for c in range(P): src[(c,-D-1)]=[(T[c][2],T[c][3]),(T[c][2],-T[c][3])]
        for (c,y),h in src.items():
            s,t,i,o=rule[c]; d=(c+1)%P
            for x,z in h:
                put(d,y+i,(L*x,L*z/2))
                if y>=0: put(d,-y-o,(L*z,L*(z+sg(s)*x)/2))
                else: put(d,y+i,(L*x,L*(z+sg(t)*x)/2))
        for c in range(P):
            s,t,i,o=rule[c]; d=(c+1)%P; F,G,U,V=T[c]
            up(d,0,L*F/al**i); up(d,1,L*G/2/be**i); up(d,2,L*G/be**o); up(d,3,L*(F+G)/2/al**o)
            up(d,2,L*U*be**i); up(d,3,L*(U+V)/2*al**i)
        new={}
        for k,ps in add.items():
            old=set(K[k]); K[k]=hull(K[k]+ps); S[k]=slabs(K[k])
            new[k]=[p for p in K[k] if p not in old and (-p[0],-p[1]) not in old]
        if not add and not ch: break
    return K,S,T,it
def tails(rule,L,slack=1.0):
    P=len(rule); I=sum(k[2] for k in rule)
    return (L**(P/I))*slack,((L/2)**(P/I))*slack
def after_half(D,al,be,pre=52):
    "starting sets that contain those of the half-delta certificate for |y| <= pre"
    D1=8; a1,b1=1.35108,0.67554; K,S,T,it=search([HALF],a1,D1,0.0,1.00002,a1,b1); F,G,U,V=T[0]; e=1+2e-6
    def k1(y):
        if y>D1: x,z=F*a1**(y-D1-1),G*b1**(y-D1-1)
        elif y<-D1: x,z=U*b1**(-y-D1-1),V*a1**(-y-D1-1)
        else: return [(x*e,z*e) for x,z in K[(0,y)]]
        return [(x*e,z*e),(x*e,-z*e)]
    top=lambda s,i,r: max(k1(s*(D+1+m))[0][i]/r**m for m in range(pre-D))
    return {(0,y):k1(y) for y in range(-D,D+1)},[top(1,0,al),top(1,1,be),top(-1,0,be),top(-1,1,al)]
def main():
    name,D,lo,hi,Lg,A,B,N,out=sys.argv[1:10]; D=int(D); rule=RULES[name]; Lg=float(Lg); A=int(A); B=int(B)
    bits=int(sys.argv[10]) if len(sys.argv)>10 else 30
    al,be=tails(rule,Lg); E=10**6; up=math.ceil(al*E); dn=math.ceil(be*E)
    K0=T0=None
    if name=='mixed': dn=675000; K0,T0=after_half(D,up/E,dn/E)
    K,S,T,it=search(rule,Lg,D,float(lo),float(hi),up/E,dn/E,K0=K0,T0=T0)
    c=1<<bits; TT=1<<bits; kind=lambda k:'⟨%s⟩'%', '.join('true' if x else 'false' for x in k)
    eps=(Lg*B/A-1)/4
    o=['import NistP.Inversion.Hull','','/-! Generated data: invariant polygons for %s, found by a floating-point search\n(`tools-divstep/polygons.py %s`)\nand checked by the checker of `Hull.lean`. -/'%(ABOUT[name],' '.join(sys.argv[1:9]+[out.split('/')[-1]]+sys.argv[10:])),'namespace NistP.Inversion','namespace '+N,'',
     '/-- The slab `|a x + b z| ≤ 2^%d`. -/'%bits,'@[reducible] def s (a : Nat) (b : Int) : Slab := ⟨a, b, %d⟩'%c,'']
    for cc in range(len(rule)):
        for y in range(-D,D+1):
            sl=[]
            for a,b in S[(cc,y)]:
                a,b=round(a*c*(1-eps)),round(b*c*(1-eps))
                if a<0 or (a==0 and b<0): a,b=-a,-b
                sl.append('s %d %s'%(a,b if b>=0 else '(%d)'%b))
            lines=[];cur='  ['
            for i,t in enumerate(sl):
                t+=(', ' if i+1<len(sl) else ']')
                if len(cur)+len(t)>100: lines.append(cur.rstrip()); cur='   '
                cur+=t
            lines.append(cur)
            o.append('def k%d%s%d : Poly :='%(cc,'m' if y<0 else 'p',abs(y))); o+=lines
        o.append('def phase%d : Phase :='%cc)
        o.append('  ⟨%s,\n   [%s],\n   %s⟩'%(kind(rule[cc]),', '.join('k%d%s%d'%(cc,'m' if y<0 else 'p',abs(y)) for y in range(-D,D+1)),', '.join(str(math.ceil(t*TT*(1+eps))) for t in T[cc])))
        o.append('')
    o+=['def cert : Cert :=','  { A := %d, B := %d, D := %d, T := %d, E := %d, up := %d, down := %d,'%(A,B,D,TT,E,up,dn),'    phases := [%s] }'%', '.join('phase%d'%i for i in range(len(rule))),'','end '+N,'end NistP.Inversion','']
    open(out,'w').write('\n'.join(o)); print('slabs',sum(map(len,S.values())),'it',it)
if __name__=='__main__': main()
