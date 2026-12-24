# cells per payment and notes held under the coin-selection rule (values only; log-normal; all notes ripe; intact host)
import random
def run(ratio,sig,seed,n=4000,v0=4,cap=4,fee=1):
    r=random.Random(seed); val=lambda m:max(v0,int(m*r.lognormvariate(0,sig))); N=[[0,val(3000)*5]]; t=1; cells=sends=0; held=[]
    cl=lambda l:max(1,-(-len(l)//3))
    for _ in range(n):
        t+=1
        if r.random()<ratio/(1+ratio): N.append([t,val(3000/ratio*1.1)]); continue
        w=val(3000)+cap; big=sorted(N,key=lambda y:-y[1])
        def take(l):
            l=list(l)
            for y in big:
                if l and sum(x[1] for x in l)>=w: break
                if y not in l: l.append(y)
            return l if sum(x[1] for x in l)>=w and len(l)<=64 else None
        i=take([])
        if not i: continue
        j=take([y for y in N if y[1]>=v0][:1])
        if j and cl(j)==cl(i): i=j
        for y in big[::-1]:
            if len(i)<3*cl(i) and len(N)-len(i)+1>8 and y not in i: i.append(y)
        N=[y for y in N if y not in i]+[[t,sum(y[1] for y in i)-w+cap-fee]]; cells+=cl(i); sends+=1; held.append(len(N))
    return cells/sends,sum(held)/len(held),held[-1]
for ratio in(.2,.5,1,1.5,2,3,5):
    for sig in(.5,1.5):
        x=[run(ratio,sig,s) for s in range(5)]; print('receipts a send',ratio,'sigma',sig,'cells %.3f notes mean %.1f last %.0f'%tuple(sum(y[i] for y in x)/5 for i in range(3)))
