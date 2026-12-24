# Dual basis identity: with s0=X, s_{j+1}=s_j^2+s_j, X_u = prod s_j over bits of u, sigma=s_l, uhat = prod(1+(1+th_j)s_j):
# the sigma-adic top coefficients of uhat*X_u are (eq(th,u), 0, ...).  Also the whole polynomial commitment on a toy field, against fractions.
import random, itertools
from second_polynomial import GF, interp, sum_el
K=GF(2,[1,1,0,0,1]); rnd=random.Random(1); ok=0
for l in (1,2,3):
    s=[[K.zero,K.one]]
    for j in range(l): s.append(K.trim(K.padd(K.pmul(s[-1],s[-1]),s[-1])))
    for _ in range(200):
        th=[rnd.randrange(16) for _ in range(l)]; uh=[K.one]
        for j in range(l): uh=K.pmul(uh,K.padd([K.one],K.pmul([K.A[K.one][th[j]]],s[j])))
        for u in range(2**l):
            f=uh; e=K.one
            for j in range(l):
                if u>>j&1: f=K.pmul(f,s[j])
                e=K.Mu[e][th[j] if u>>j&1 else K.A[K.one][th[j]]]
            top=[]
            while f:
                f,rem=K.pdm(f,s[l]); f=K.trim(f); top.append(rem[-1] if len(rem)==2**l else K.zero)
            assert K.trim(top)==K.trim([e]); ok+=1
print("dual basis identity:",ok,"cases ok")
# commitment: B=F7, F=F49, sigma=X^2, H=1, product weights; rows are fractions; every (chi, v, h, zeta, g2) with > Theta passing points
p=7; B=GF(p,[0,1]); F=GF(p,[1,0,1]); em=lambda x:F.c(x); gens=[z for z in range(F.q) if F.el[z][1]]
def lift(y,z):
    b=F.el[y][1]*pow(F.el[z][1],-1,p)%p; return [(F.el[y][0]-b*F.el[z][0])%p,b]
mu,H,r,w=2,1,1,2; k=2; k2=4; worst=0; hits=0
for tr in range(60):
    d=rnd.choice([0,1,1]); D=[rnd.randrange(p) for _ in range(d)]+[1]; P=[[rnd.randrange(p) for _ in range(k+r)] for _ in range(w)]
    S=[x for x in range(p) if B.ev(D,x)]; U=[{x:B.ev(P[i],x)*pow(B.ev(D,x),-1,p)%p for x in S} for i in range(w)]
    tab=[(B.pdm(P[i],D)[0]+[0]*k)[:k] for i in range(w)]          # polynomial part modulo sigma^H
    for chi in range(F.q):
        y1=[F.one,F.Mu[chi][chi]]; true=sum_el(F,[F.Mu[y1[i]][F.ev([em(c) for c in tab[i]],chi)] for i in range(w)]); cnt={}
        for z in gens:
            M=[[a,0,b] for a,b in (lift(y,z) for y in y1)]; word={x:sum(B.ev(M[i],x)*U[i][x] for i in range(w))%p for x in S}
            for T in itertools.combinations(S,k2):
                g=interp(B,T,word)
                if sum(B.ev(g,x)==word[x] for x in S)>=k2+r:
                    g=g+[0]*(4-len(g)); val=F.A[F.ev([em(g[0]),em(g[2])],z)][F.Mu[chi][F.ev([em(g[1]),em(g[3])],z)]]
                    hits+=1
                    if val!=true: cnt[val]=cnt.get(val,0)+1
                    break
        worst=max([worst]+list(cnt.values()))
print("commitment: openings with > Theta points",hits,"; most zeta that pass one false value",worst,"<= H+r-1 =",H+r-1)
