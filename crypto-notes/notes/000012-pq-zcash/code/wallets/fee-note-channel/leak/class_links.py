# Link rates of tag-key classes, bits of a list row, and the share of follow-ups that reopen a channel.
import random, math
random.seed(1)
def adv(q,Q,T=4000):
    # world same wallet: classes never repeat -> no cross collision; world two wallets: independent
    c=0
    for _ in range(T):
        a=set(random.sample(range(q),Q)); b=set(random.sample(range(q),Q))
        c+= 1 if a&b else 0
    return c/T
print("public class, never repeated: advantage", [(q,Q,adv(q,Q)) for q,Q in [(4096,32),(4096,64),(4096,128),(1<<20,1024),(1<<20,2048)]])
# blind issuer (no advice): the same wallet shares a tag key
def blind(q,Q,T=4000):
    c=0
    for _ in range(T):
        a={random.randrange(q) for _ in range(Q)}; b={random.randrange(q) for _ in range(Q)}
        c+= 1 if a&b else 0
    return c/T
print("blind issuers: advantage", [(q,Q,blind(q,Q)) for q,Q in [(4096,8),(4096,64),(1<<20,1024)]])
# fraction of classes held after Q blind asks
print("held share", [(q,Q,1-math.exp(-Q/q)) for q,Q in [(4096,4096),(4096,4096*8),(1<<20,1<<20)]])
# list bits
for tps in (1,10,36,100):
  for s in (.05,.2,.4):
    N=tps*s*86400/3
    out=[]
    for b,t in ((64,None),(64,48),(64,64),(32,None)):
        tt = t if t else math.log2(4096*N*1024)
        bits = max(b-math.log2(N),0)+1.9+tt
        out.append((b,round(tt,1),round(bits,1),round(bits*N*3/8e6,2), round(math.log2(4096*N)-tt,1)))
    print(tps,s,out)
# share of long follow-ups with one payment in flight: Poisson channel with rate lam per day, window w hours, life x days
def sim(lam,w,x,days=3650,T=60):
    fat=tot=0
    for _ in range(T):
        t=0; bat=[] # (free_at, dies_at)
        first=True
        while True:
            t+=random.expovariate(lam)
            if t>days: break
            bat=[b for b in bat if b[1]>t]
            fr=[b for b in bat if b[0]<=t]
            if fr:
                b=random.choice(fr); bat.remove(b)
            else:
                if not first: fat+=1
            if not first: tot+=1
            first=False
            bat.append((t+w/24,t+x))
    return round(fat/max(tot,1),4)
for lam in (1/365,1/90,1/30,1/7,1,10):
    print("rate/day",round(lam,4),[(w,x,sim(lam,w,x)) for w in (.6,8) for x in (58,365)])
