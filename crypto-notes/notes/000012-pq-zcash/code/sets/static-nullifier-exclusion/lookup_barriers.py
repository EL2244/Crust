# Theorem 5: early reads (a), random interval schemes against the two-point barrier (b), and the race (c) and the drop (e)
# that link a session, a dead version and a mined one, on forward tags read by key in the clear
import random
# early read: least t - h over versions anchored at h and mined at t that show a tag already read in a view without them (views may differ to depth f)
def early(anchors,shown,first,last,read,f):
    return min((t-h for h in anchors for y in shown(h) for t in [max(first(h),read(y)-f+1)] if t<=last(h)),default=None)
def flat(E,lag,grid,a,back):   # flat evolving tags, unit tiles: frontier U, expiry U(h) + 1, tile y read once it is cut at the anchor of tip - back
    U=lambda t:max(0,t-lag)//E; an=lambda v:max(0,v-a)//grid*grid; rd={}
    for v in range(8*E):
        for y in range(len(rd),U(an(v-back))): rd[y]=v
    return early(range(0,4*E,grid),lambda h:(U(h),U(h)+1),lambda h:h+2,lambda h:(U(h)+2)*E-1,rd.get,0)
print('early read, flat evolving tags: grid 1, no margins',flat(4096,1024,1,0,0),'grid 8, margins 8 and 128',flat(4096,1024,8,8,128))
print('early read, forward tags, f = 0 and 128:',[early(range(0,4*4096,8),lambda h:(h//4096,h//4096+1),lambda h:h+11,lambda h:h+64,lambda y:(y+1)*4096+3072,f) for f in (0,128)])
# Theorem 5(b) on random schemes: point i is shown at the anchors iv[i], and rho[i] is the page's r(x)
r=random.Random(5); H=14; sound=noa=viol=two=0
for _ in range(400000):
    g=r.randrange(2,4); Lam=g; k=r.randrange(2,6)
    iv=[(a,a+r.randrange(1,9)) for a in (r.randrange(-3,H) for _ in range(k))]; rho=[r.choice([99,b+r.randrange(0,5)]) for a,b in iv]
    Sh=lambda h:{i for i,(a,b) in enumerate(iv) if a<=h<=b}
    h1=r.randrange(0,4); S=Sh(h1)
    if not S: continue
    Fl=set(r.sample(sorted(S),r.randrange(1,len(S)+1))); t1=h1+r.randrange(1,g+1)
    adm=lambda h:[{i for i in range(k) if rho[i]<=h and r.random()<.8} for _ in range(2)]   # alternatives among points read so far
    if not all(Fl&(R|Sh(h)) for h in range(max(0,t1-g),H) for R in adm(h)): continue
    sound+=1
    if any(rho[i]<iv[i][1]+Lam for i in range(k)): continue
    noa+=1; x=min(Fl,key=lambda i:rho[i])
    if rho[x]<=H: two+=1; viol+=not any(j!=x and j in Sh(rho[x]-1) and rho[x]-1>=iv[x][1]+Lam-1 for j in Fl)
print('random schemes: sound',sound,'no early read',noa,'with a filed point that is read',two,'without a second point',viol)
E,G=16,4; e=lambda x:x//E
for cut in (3,10,15,40):
    n=t=0
    for h1 in range(2*E,3*E):
        for h2 in range(h1-G,h1+G+1):
            for t2 in range(max(h1,h2)+1,h2+G+1):
                s1={(i,y) for i in (1,2) for y in (e(h1),e(h1)+1)}; s2={(i,y) for i in (1,3) for y in (e(h2),e(h2)+1)}
                K={(i,y) for y in range(9) for i in (1,2,3) if not(i in (1,3) and t2<=(y+1)*E+cut)}
                assert not K&s2; t+=1; n+=bool(s1&s2 and K&s1)
    print('race, cut',cut,'clear keys link',n,'of',t)
# Theorem 5(e), forward tags with one input: a version at h1 is dropped, and a retry at h2 that shares a tag with it
# can still be mined (by h2 + 64) after a tag of the dropped version has been read
E=4096; tags=lambda h:{h//E,h//E+1}; read=lambda y:(y+1)*E+3072; an=range(2*E,3*E,8)
print('drop, anchors with a linking retry',sum(any(tags(h1)&tags(h2) and min(map(read,tags(h1)))<h2+64 for h2 in range(h1,5*E,8)) for h1 in an),'of',len(an))
