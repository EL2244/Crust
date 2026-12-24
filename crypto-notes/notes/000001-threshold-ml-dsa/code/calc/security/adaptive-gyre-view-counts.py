# A small copy of Gyre's coordinator engine (specs/gyre.md, B.2 to B.4 and B.6) over F_10007. For sampled runs it counts the coins that give
# the full view (all messages, and the history of f fallen parties) for several secrets that fit the opened values. Equal counts mean one
# distribution of views. The secrets are a bit b of R, a factor u of a product and the key s.
# Real: dealing with streams, items and the sum Sigma, extraction, padded parts in groups of 2f + 1, a second request for a value, a false view,
# one fold of arity 3 in place of 16, the last fold on a fresh pair, the openings of psi and psi', and gifts to a committee with f' = 1.
# Ideal: streams and pads are independent variables, challenges are constants of F_10007, all dealings are honest, and tags, echoes, links
# and signatures are left out. Signing and resharing share one batch. The values x and xi are uniform, and the other bits of R are one
# uniform value, so a bit that shows does not give the key here. adaptive-gyre-split-view.py takes that step on all bits of R.
# A batch uses 15 values, so the sums Sigma with no chi fix all three secrets, and the end F1 with no alpha fixes the bit. At full size each
# is one value of the extension field, on all rows of a dealer or on all claims.
# Rows are (members, T, f). The last three figures count the runs whose view tells a change of one secret alone.
# Rows 6 to 12 are controls that must fail. Row 13 shows a limit of the control on chi: rows that no step reads hide Sigma as chi does.
# A batch that needs fewer than six folds leaves such values (B.2, step 5).
# Run: python3 adaptive-gyre-view-counts.py
import random
from _adaptive_gyre_counting import *
def trial(m,T,f,rnd,off=()):
    coin=[]
    def var(): coin.append(rnd.randrange(p)); return Lin({len(coin)-1:1})
    poly=lambda:[var() for _ in range(f+1)]
    at=lambda P,x:sum((c*pow(x,k,p) for k,c in enumerate(P)),Z())
    add=lambda *t:[sum((P[k]*(c%p) for c,P in t),Z()) for k in range(f+1)]
    ONE=[Lin({-1:1})]+[Z()]*f
    ev=lambda l:sum(v*(1 if k==-1 else coin[k]) for k,v in l.items())%p
    view=[]  # (linear part, [(coef,lin,lin)], value)
    def show(l,qs=()): view.append((l,list(qs),(ev(l)+sum(c*ev(a)*ev(b) for c,a,b in qs))%p)); return view[-1][2]
    D=list(range(1,m+1)); C=rnd.sample(D,f+(1 if 'extra' in off else 0)); H=[h for h in D if h not in C]
    need=15; Y=m-f; rows=-(-need//Y)+('spare row' in off); R={}
    for i in D:   # B.2, step 3
        R[i]=[poly() for _ in range(rows)]; chi=poly(); nxt=[D[(D.index(i)+k)%m] for k in range(1,f+2)]; gam=rnd.randrange(2,p)
        for P in R[i]+[chi]:
            for l in D:
                if l==i: continue
                if l in nxt: st=at(P,l)
                else: st=var(); show(at(P,l)-st)
                if l in C or i in C: show(st)
        Sg=add(*([(pow(gam,t+1,p),P) for t,P in enumerate(R[i])]+([] if 'chi' in off else [(1,chi)])))
        for c in Sg: show(c)
    prim=[add(*[(pow(k,g,p),R[k][r]) for k in D]) for r in range(rows) for g in range(Y)]   # B.2, step 5
    k1,k2,k3,k4,j1,j2,al,be,a,u,l2,x,xi,mk,vv=prim[:need]
    s=poly()
    for c in C: show(at(s,c))
    pads={}
    def rnd_open(label,G,send,X,L):   # B.3: the members of send answer under this label, which names view and value; X is a list of (coef,poly,poly)
        for h in G:
            if h in C or h not in send: continue
            pad=Z()
            for g in G:
                if g==h or 'pads' in off: continue
                key=(label,G,min(g,h),max(g,h))
                if key not in pads:
                    pads[key]=var()
                    if g in C: show(pads[key])
                pad=pad+pads[key]*(1 if h<g else p-1)
            show(pad-at(L,h)*lam(h,G),[(c*lam(h,G)%p,at(A,h),at(B,h)) for c,A,B in X])
        return (sum(c*ev(A[0])*ev(B[0]) for c,A,B in X)-ev(L[0]))%p
    zero=[Z()]*(f+1)
    one=H[:T-f]; two=H[T-f:]
    grp=lambda pool:tuple(sorted(rnd.sample(pool,2*f+1)))
    sq=rnd_open('r1',grp(D),H,[(1,a,a)],zero); rnd_open('r1',grp(D),H,[(1,a,a)],zero)
    if sq==0: return None
    root=next(r for r in range(1,p) if r*r%p==sq); fake=min(2*root,p-2*root)   # the false square is 4 sq
    b=add((inv(2),ONE),(inv(2*root),a)); bf=add((inv(2),ONE),(inv(2*fake),a))
    Rr=add((1,b),(2,mk)); Rf=add((1,bf),(2,mk)); G1=lambda:grp(C[:f]+one)
    g2=rnd_open('r2a',G1(),one,[(1,b,u)],l2); Dv=rnd_open('r2b',G1(),one,[],add((1,Rr),(-1,x)))
    G2=tuple(sorted((C[:f]+two+one)[:2*f+1]))       # the false view, on the group with the fewest members of the true view
    rnd_open('r2a-false',G2,two,[(1,bf,u)],l2); rnd_open('r2b-false',G2,two,[],add((1,Rf),(-1,x)))
    rnd_open('r2a',G2,one,[(1,b,u)],l2); rnd_open('r2b',G2,one,[],add((1,Rr),(-1,x)))   # these members answer for that group on their own view
    # B.4: three claims a a = sq, b u = g2 + l2 and 0 0 = D - (x - R), one fold, then the last fold on a fresh pair
    w=rnd.randrange(2,p); r=rnd.randrange(p); r2=rnd.randrange(1,p)
    thru=lambda Ps,U:add(*[(lam(j,range(len(Ps)),U),P) for j,P in enumerate(Ps)])
    X=lambda U:thru([a,b,zero],U); Yf=lambda U:thru([a,u,zero],U)
    claim=add((sq,ONE),(w*g2,ONE),(w,l2),(w*w*Dv,ONE),(-w*w,x),(w*w,Rr))
    h=[add((rnd_open(('c',U),G1(),one,[(1,X(U),Yf(U))],k),ONE),(1,k)) for U,k in enumerate((k1,k2,k3,k4),1)]
    hr=thru([add((1,claim),(-w,h[0]),(-w*w,h[1]))]+h,r)
    X2=lambda U:thru([X(r),zero if 'alpha' in off else al],U); Y2=lambda U:thru([Yf(r),be],U)
    e=[add((rnd_open(('d',U),G1(),one,[(1,X2(U),Y2(U))],j),ONE),(1,j)) for U,j in enumerate((j1,j2),1)]
    S=thru([hr]+e,r2)
    for P in (X2(r2),Y2(r2),S):
        for l in one: show(at(P,l))
    assert ev(X2(r2)[0])*ev(Y2(r2)[0])%p==ev(S[0])
    c,A,t=(rnd.randrange(1,p) for _ in range(3)); psi=add((1,xi),(8*c,s)); ps2=add((1,x),(-16*c*t,ONE),(16*c*A,s))   # A.7, step 2
    for P in (psi,ps2):
        for l in H: show(at(P,l))
    for j in (3,5) if 'give2' in off else (3,):   # resharing with one coefficient v, so one share may be seen
        for l in H: show(at(add((1,s),(j,vv)),l))
    o=dict(psi=ev(psi[0]),ps2=ev(ps2[0]))
    def expo(av,uv,sv):   # the rank of the equations on the coins for these secrets, or 'no' if no coins give the view
        bv=(1+av*inv(root))*inv(2)%p; xv=(o['ps2']+16*c*(t-A*sv))%p
        fix=[(a,av),(u,uv),(l2,bv*uv-g2),(x,xv),(s,sv),(xi,o['psi']-8*c*sv),(mk,(xv-Dv-bv)*inv(2))]
        E=Sys()
        for P,v in fix: assert E.add(P[0]-v%p)
        n0=len(E.r); todo=list(view)
        while todo:
            nx=[]
            for l,qs,v in todo:
                q=l-v; ok=True
                for cf,F,G in qs:
                    va,vb=E.val(F),E.val(G)
                    if va is not None: q=q+G*(cf*va%p)
                    elif vb is not None: q=q+F*(cf*vb%p)
                    else: ok=False;break
                if not ok: nx.append((l,qs,v))
                elif not E.add(q): return 'no'
            assert len(nx)<len(todo),'a product with no known factor: the count is not made'
            todo=nx
        return len(E.r)-n0
    av,uv,sv=ev(a[0]),ev(u[0]),ev(s[0]); other=lambda v:(v+rnd.randrange(1,p))%p
    true=expo(av,uv,sv); assert true!='no'
    same=all([expo(sg*av%p,other(uv),other(sv))==true for sg in (1,-1,-1)])
    return same,expo(-av%p,uv,sv)!=true,expo(av,other(uv),sv)!=true,expo(av,uv,other(sv))!=true
rnd=random.Random(7)
def many(m,T,f,off=(),n=12):
    r=[trial(m,T,f,rnd,off) for _ in range(n)]; r=[v for v in r if v is not None]; k=[sum(c) for c in zip(*r)]
    print((m,T,f),off,"one distribution in",k[0],"of",len(r),"| told apart: bit %d, factor %d, key %d"%tuple(k[1:]),flush=True)
for c in [(4,3,1),(5,4,1),(7,5,2),(8,6,2),(10,7,3)]: many(*c)
many(6,4,1,('T+f+1 members',)); many(9,6,2,('T+f+1 members',))
for o in ('pads','chi','alpha','extra','give2'): many(7,5,2,(o,))
many(7,5,2,('chi','spare row'))
