# Replay-time bounds for the masked merge tree, with replays read at 9T/8: the worst case of the
# inequality, adaptive-stop values against their bounds, and how many masks let two false vector votes agree.
import random, math
import numpy as np
random.seed(1)

# Worst case over 0 <= x <= m <= 1 of (m-x)*f(x)+1-m for three weights f:
# max(1,8(1+2x)/9) with two units, 1+x/2, and max(1,(1+2x)/1.12)
g=np.linspace(0,1,1201); w=0;wb=0;w1=0
for m in g:
    x=g[g<=m]; w=max(w,np.max((m-x)*np.maximum(1,8*(1+2*x)/9)+1-m)); wb=max(wb,np.max((m-x)*(1+x/2)+1-m)); w1=max(w1,np.max((m-x)*np.maximum(1,(1+2*x)/1.12)+1-m))
print('max of Q max(1,8t/9T)+Qp',w,'with 1+t/2T',wb,'at 1.12',w1,'slack',np.log2(3*2**14/2**35))

# adaptive DP: budget n, hits pay 2^b, final factor max(1,8(T+2Qe)/9T): go q first, then choose esc or seal
def dp(T,b):
    p=2.0**-b; H=int(T*p*3+40); h=np.arange(H+2)*2.0**b; V=h.copy()
    for r in range(1,T+1):
        x=np.array([0,r])[:,None]; stop=np.max(h[None,:]*np.maximum(1,8*(T+2*x)/(9*T))+(r-x),0)
        V=np.maximum(stop,(1-p)*V+p*np.append(V[1:],V[-1]))
    return V[0]/T-1,3*(2.0**b/T)**.5
print('DP excess, bound',[tuple(round(float(z),4) for z in dp(T,3)) for T in (512,2048,8192)])

# best adaptive stop (grind, then esc): value hits*(1+u*rest/T) over c*T, kappa=T/2^b
def dp(kap,u,steps):
    p=kap/steps; H=int(kap+8*math.sqrt(kap)+20); h=np.arange(H+1.); V=h.copy()
    for n in range(steps-1,-1,-1):
        go=(1-p)*V+p*np.append(V[1:],V[-1]+1); V=np.maximum(go,h*(1+u*(steps-n)/steps))
    return V[0]/kap
for u in (1,2,3): print('u',u,'limit',(1+u)**2/4/u,[(k,round(float(dp(k,u,max(2000,20*k))),4),'bound',round((1+u)**2/4/u+(1+u)/math.sqrt(k),3)) for k in (1,16,256,1024)])

# vector votes, GF(2^8): chance over eta0 that two false draws vote alike; all error pairs in K^2 sampled
ex=[1]*510
for i in range(1,255):
    x=ex[i-1]<<1^ex[i-1]; ex[i]=x^0x11b if x&256 else x
lg={ex[i]:i for i in range(255)}
mul=lambda a,b:0 if not a or not b else ex[(lg[a]+lg[b])%255]
worst=0
for _ in range(20000):
    e1=[random.choice((0,random.randrange(256))) for _ in range(3)]; s=random.randrange(1,256)
    e2=[mul(s,x) for x in e1] if random.random()<.7 else [random.choice((0,x,random.randrange(256))) for x in e1]
    if not any(e1) or not any(e2): continue
    a,b=random.sample(range(256),2)
    for io in (1,2):
        pw=lambda x:x if io==1 else mul(x,x)
        worst=max(worst,sum(all(mul(x,pw(b^z))==mul(y,pw(a^z)) for x,y in zip(e1,e2)) for z in range(256) if z not in(a,b)))
print('most eta0 with equal false votes',worst)
