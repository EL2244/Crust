# The wait of Theorem 4.2(b), over 90 sessions 384 blocks apart; 'age' is the checkpoint's age at the last one. Three servers, nl liars (colluding), rotating pairs; lasting acts read only an agreed anchor under the length cap. 'off' names a deleted rule.
import random
E,lag,K,DAY=4096,511,15,1152; X=lambda l:max(l-1-lag,0)//E; R=random.Random(4)
def play(nl,off,age0,rate):
    z=0;bar=0;far=0;idle=0;wait=0;clash=0; asked=set(); marked=set()
    for s in range(90):
        age=age0+384*s; l=int(rate*age); cap=1.06*age+64
        a,b=s%3,(s+1)%3; la,lb=a<nl,b<nl
        view=l+R.randrange(1,100*E) if la else l            # a liar claims a longer chain
        agreed=(la==lb) or off=='agree'
        if not agreed:                                       # try the other pairs
            a,b=b,(s+2)%3; la,lb=a<nl,b<nl; view=l+R.randrange(1,100*E) if la else l; agreed=la==lb
            if not agreed: a,b=s%3,(s+2)%3; la,lb=a<nl,b<nl; view=l+R.randrange(1,100*E) if la else l; agreed=la==lb
        if not agreed: idle+=1; continue
        v=X(int(view if off=='cap' else min(view,cap))-K)
        for f in range(z,v):
            if f not in marked or off=='mark': asked.add(f)
        z=max(z,v); far=max(far,v-X(l))
        e=X(l-K)
        if e>=z or (e in marked and e+1 in marked): marked|={e,e+1}
        else: bar+=1
        if not la and v<e: idle+=1
        wait=max(wait,(z*E+lag+1+K-l)/E); clash|=bool(asked&marked)
    return bar,far,idle,wait,clash
for nl,off,age,rate in ((0,'',90,1),(0,'mark',90,1),(1,'',90,1),(1,'agree',90,1),(2,'',90,1),(2,'cap',90,1),(0,'',270,1.05),(0,'',90,1.1),(2,'',90,.97)):
    o=[play(nl,off,age*DAY-89*384-R.randrange(E),rate) for _ in range(200)]
    print('liars',nl,'off',off or '-','age',age,'days, rate',rate,'| sends barred %.1f/90, epochs signed ahead max %d, no act %.1f, wait max %.2f E, asked and shown %d/200'%(sum(x[0] for x in o)/200,max(x[1] for x in o),sum(x[2] for x in o)/200,max(x[3] for x in o),sum(x[4] for x in o)))
