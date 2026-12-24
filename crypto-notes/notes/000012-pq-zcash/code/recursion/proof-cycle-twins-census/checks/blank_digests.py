# Blank leaf digests, filled at release, with delayed arming of caps. A hostile oracle returns any digest that is not barred,
# preferring values seen anywhere. I1: readings of steps not called in an attempt never change. I2: an attempt's step 2 is a new cell.
# I3: a logged verifier path shows the column read.
import random
D=40
def run(seed,mut):
    R=random.Random(seed); L={c:{} for c in 'lnr12'}; blank={}; own=set(); rd0={}; bad=[0,0,0]; salt=[100]
    inv=lambda c,d:next((k for k,v in L[c].items() if v==d),None)
    def barred(c):
        b=set(L[c].values())
        if c=='l':
            b|=set(blank)|{h for k in L['n'] for h in k}
        if c=='n':
            named={k[1] for k in L['2']}
            b|={h for k,v in L['r'].items() if v in named and mut!='noarm' for h in k}
        if c=='r': b|={k[1] for k in L['2']}
        if c=='1': b|={k[0] for k in L['2']}
        return b
    def draw(c,free=False):
        b=set(L[c].values())|set(blank) if free else barred(c)
        ok=[v for v in range(D) if v not in b]
        if not ok: raise StopIteration
        seen={h for cc in 'nr2' for k in L[cc] for h in k}
        pr=[v for v in ok if v in seen]
        return R.choice(pr if pr and R.random()<.8 else ok)
    def read(z):
        if inv('1',z[0]) is None: return None
        r=inv('r',z[1]); out=[]
        for i in range(4):
            n=r and inv('n',r[i>>1]); l=n and inv('l',n[i&1])
            out.append(l[2] if l and l[0]==i else 0)
        return tuple(out)
    def call(c,k,mine=False):
        if k not in L[c]:
            if c=='2':
                rd0[k]=read(k)
                if mine: own.add(k)
            L[c][k]=draw(c)
        return L[c][k]
    anyv=lambda c:R.choice(list(L[c].values())+(list(blank) if c=='l' else [])+[R.randrange(D)])
    def adv():
        c=R.choice('lnr12')
        k={'l':lambda:(R.randrange(4),R.randrange(3),R.randrange(1,4)),'n':lambda:(anyv('l'),anyv('l')),'r':lambda:(anyv('n'),anyv('n')),
           '1':lambda:R.randrange(4),'2':lambda:(anyv('1'),anyv('r'))}[c]()
        call(c,k)
    def fill(d,i):
        salt[0]+=1; del blank[d]; L['l'][(i,salt[0],R.randrange(1,4))]=d
    def attempt():
        ds=[]
        for i in range(4):
            d=draw('l',free=(mut=='free')); blank[d]=i; ds.append(d)
        r=call('r',(call('n',(ds[0],ds[1])),call('n',(ds[2],ds[3])))); z=(call('1',R.randrange(4)),r)
        bad[1]+= z in L['2']; call('2',z,True)
        if mut=='open':
            for _ in range(3): adv()
        i=R.randrange(4); fill(ds[i],i)
    n=0
    try:
        for t in range(26):
            u=R.random()
            if u<.15: attempt()
            elif mut=='late' and u<.25 and blank: d=R.choice(list(blank)); fill(d,blank[d])
            else: adv()
            for z in L['2']:
                if z in own: continue
                n+=1; bad[0]+= read(z)!=rd0[z]
                if rd0[z] is None: continue
                for rk,rv in L['r'].items():
                    if rv!=z[1]: continue
                    for lk,lv in L['l'].items():
                        i=lk[0]
                        for nk,nv in L['n'].items():
                            if nv==rk[i>>1] and nk[i&1]==lv and rd0[z][i]!=lk[2]: bad[2]+=1
    except StopIteration: pass
    return n,bad
for mut in ['none','free','open','late','noarm']:
    N=0;B=[0,0,0]
    for s in range(6000):
        n,b=run(s,mut); N+=n; B=[x+(y>0) for x,y in zip(B,b)]
    print(mut,'readings',N,'runs breaking I1,I2,I3:',B)
