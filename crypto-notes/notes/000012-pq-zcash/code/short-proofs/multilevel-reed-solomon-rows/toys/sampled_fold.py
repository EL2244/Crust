# sampled_fold.py: main step of sampled folds, one fold, GF(p), k=2, one sample; all samples, values, slopes; planted words
import random,itertools
random.seed(1);p=11;n=11;lines=lv=mx=viol=cases=hit=nouniq=0
for it in range(400):
    A1,j2=random.choice([(2,2),(2,3),(3,2),(2,1),(3,1)]);m=random.choice([1,2,3,4])
    T=[[random.randrange(p) for _ in range(4)] for _ in range(m)]
    W=[];c=[random.randrange(p) for _ in range(2)]
    for x in range(n):
        r=random.random()
        if r<.5: t=random.choice(T);W.append(((t[0]+t[1]*x)%p,(t[2]+t[3]*x)%p))
        elif r<.8: a=random.randrange(1,p);u=random.randrange(p);W.append((u,(u+(c[0]+c[1]*x-u)*pow(a,-1,p))%p))
        else: W.append((random.randrange(p),random.randrange(p)))
    fit=lambda f,a:{x for x in range(n) if (f[0]+f[1]*x-(1-a)*W[x][0]-a*W[x][1])%p==0}
    L={a:[(f,s) for f in itertools.product(range(p),repeat=2) for s in [fit(f,a)] if len(s)>=A1] for a in range(p)}
    S0=[(f,g,s&t) for f,s in L[0] for g,t in L[1] if len(s&t)>=A1]
    for e2 in range(p):
        ev=lambda f:((1-e2)*f[0]+e2*f[1])%p
        for v0,v1 in random.sample(list(itertools.product(range(p),repeat=2)),12):
            V={a:[(f,s) for f,s in L[a] if ev(f)==((1-a)*v0+a*v1)%p] for a in range(p)}
            e1=random.randrange(p);sv=[z for z in S0 if ((1-e1)*(ev(z[0])-v0)+e1*(ev(z[1])-v1))%p==0]
            if len(sv)>1: nouniq+=1;continue
            G=[a for a in range(p) if any(len(s)>=A1+j2 and not(sv and all((f[i]-(1-a)*sv[0][0][i]-a*sv[0][1][i])%p==0 for i in(0,1)) and len(s-sv[0][2])<=j2) for f,s in V[a])]
            Bk=[(a,f) for a in range(p) for f,s in V[a] if len(s)>=A1+j2 and not(sv and all((f[i]-(1-a)*sv[0][0][i]-a*sv[0][1][i])%p==0 for i in(0,1)) and len(s-sv[0][2])<=j2)]
            for (a,f),(b,g) in itertools.combinations(Bk,2):
                if a!=b:
                    on=sum(1 for d,h in Bk if all(((d-b)*f[i]+(a-d)*g[i]+(b-a)*h[i])%p==0 for i in(0,1)))
                    lines+=1;lv+=on*(j2+1)>n;mx=max(mx,on*(j2+1)/n)
            cases+=1;j3=len(G)-n//(j2+1)
            if j3<1: continue
            hit+=1;P=[(a,f) for a in range(p) for f,s in V[a]]
            tr=sum(1 for (a,f),(b,g),(d,h) in itertools.permutations(P,3) if len({a,b,d})==3 and any(((d-b)*f[i]+(a-d)*g[i]+(b-a)*h[i])%p for i in(0,1)))
            viol+=tr<len(G)*(len(G)-1)*j3
print('lines',lines,'over n/(j2+1)',lv,'worst',round(mx,2),'cases',cases,'premise met',hit,'violations',viol,'not unique',nouniq)
assert lv==viol==0
