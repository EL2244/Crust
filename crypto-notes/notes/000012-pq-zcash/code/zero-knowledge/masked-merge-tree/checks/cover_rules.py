# Toy checks of the cap's rules, with ideal proofs and oracles: time rules, cover rules, reused randomness,
# the inequality of Lemma T, a new validator's window test, naming bits, the key points and anchor windows.
import itertools,random,hashlib

# ---- Time rules, cover rules and tapes ----

# Time rules. E=8,gam=2,Lam=4. A note is born at block b; two spends (h,e,p); anchors and windows are not modeled here.
E,G,L=8,2,4; ep=lambda h:h//E; ix=lambda l:max(l-G,0)//E
def ok_time(mode,h,e,p):
    if mode=='rule': return e<=ix(h) and h<(e+1)*E+G+L-1 and ep(h)<=e+p
    if mode=='untested': return e<=ep(h)+1 and e>=ep(h)-1   # control: any e near the epoch of h, nothing tested
def time_rules(mode):
    n=bad=0
    for b in range(0,24):
      sp=[(h,e,p) for h in range(b+1,32) for e in range(5) for p in(0,1) if ok_time(mode,h,e,p)]
      for (h1,e1,p1),(h2,e2,p2) in itertools.product(sp,sp):
        if h2<h1: continue
        i=ep(h1)-e1; f=ep(h1) if 0<=i<=p1 else None      # recorded name; none if the verifier records no such nullifier
        n+=1
        seen=f is not None and (e2<=f<=e2+p2 or (ep(b)<=f<e2 and (f+1)*E<=h2))  # seen in the spend's epoch range, or in an earlier epoch whose epoch tree is closed
        bad+=not seen
    return n,bad
for m in('untested','rule'): print('time rules',m,'pairs, respends',time_rules(m))

# Cover rules. A bundle is a ring of C groups; a group is true (Check+phi), tied (names = ports), has a ca;
# the octet binds one ca; the adversary picks each group's place.
# Tests that can be switched on: 'all' (no group left unplaced), 'nv' (a one-slot group must be true),
# 'head' (a one-slot group must be tied).
R=random.Random(2)
def cover(tests,N=200000):
    acc=mint=0
    for _ in range(N):
        C=R.randint(1,3); named=R.random()<.5; root=R.random()<.8; ok=True; sound=root
        pl=[R.choice(['full','cap','open','one','none']) for g in range(C)]
        for g,p in enumerate(pl):
            t=R.random()<.8; tie=R.random()<.8; sound&=t and tie and p!='none'
            if p=='none': ok&='all' not in tests
            elif p=='full': ok&=t and tie
            elif p=='one': ok&=(t or 'nv' not in tests) and (tie or 'head' not in tests)
            else: ok&=t and tie
        if named: ok&=root and 'cap' in pl                  # a named bundle needs the root and a cap group
        else: ok&=root or (pl[0]=='none') or (pl[0]=='one' and 'head' not in tests)  # first group's item ties ac
        if all(p=='none' for p in pl): continue
        acc+=ok; mint+=ok and not sound
    return acc,mint
for f in[(),('head','nv'),('all','nv'),('all','head'),('all','head','nv')]: print('cover rules, tests on',f,'accepted, unsound',cover(f))

# Tapes. The field mod p stands for K x K; 6 grinding bits.
P=2**127-1; Gq=lambda *a:int.from_bytes(hashlib.sha256(repr(a).encode()).digest(),'big')
def cap(fr,x,w,readx):
    t=Gq('tape',fr,x if readx else 0,w); ke,em=Gq(t,0)%P,Gq(t,1)%P; lk=Gq('lk',x,t); ex=1
    while Gq('esc',lk,ex,(ke+ex*em)%P)%64: ex+=1
    return ke,ex,(ke+ex*em)%P,Gq('tg',ke)
def tapes(readx,N=300):
    hit=0
    for k in range(N):
        a,b=cap(k,'tip1','w',readx),cap(k,'tip2','w',readx)   # fresh bytes reused at two tips
        if a[1]!=b[1]:
            m=(a[2]-b[2])*pow(a[1]-b[1],-1,P)%P; hit+=Gq('tg',(a[2]-a[1]*m)%P)==a[3]
    return hit
print('tapes: key from two posted points, bytes reused: tape reads x',tapes(1),'/300; control, no x',tapes(0),'/300')

# Lemma T: the bound (Q theta+Q')/T, maximized on a grid.
m=max(a*max(1,8*(1+2*b)/9)+(1-a-b) for a in[i/400 for i in range(401)] for b in[i/400 for i in range(401)] if a+b<=1)
print('max (Q theta+Q\')/T',round(m,6),' 3*2^14/2^35<2^-19',3*2**14/2**35<2**-19)

# ---- A new validator ----
# A new validator (joiner) runs the spend checks (the epoch check has no l) and takes one cap over two blocks,
# its window tested at one height only. E=8, names ideal.
EJ=8; epj=lambda h:h//EJ
def run(per_block):
    N={}; spent=0
    chain=[(7,'X',dict(note='n',l=9,e=0,p=1)),(8,'Y',dict(makes='n')),(17,'Z',dict(note='n',l=16,e=2,p=0))]
    born={'n':8}; caps={'X':(0,9,9),'Z':(8,16,17)} # lo,hi,height at which the window was tested
    for h,nm,b in chain:
        if 'note' not in b: continue
        lo,hi,ht=caps[nm]; ht=h if per_block else ht
        if not(hi<=ht and lo<=b['l']<=hi and born['n']<b['l']): return nm+' refused'
        beta=epj(born['n'])
        if any(('n',f) in N.get(f,()) for f in range(beta,b['e'])): return nm+' caught in an earlier epoch'
        if any(('n',f) in N.get(f,()) for f in range(b['e'],b['e']+b['p']+1)): return nm+' caught in its epoch range'
        N.setdefault(epj(h),set()).add(('n',epj(h))); spent+=1
    return 'spent %d times'%spent
print('joiner: window at cover height:',run(False),'| at each octet block:',run(True))

# ---- Naming bits and the key points ----
# Naming bits (named or unlifted) left out of x. Ideal IOP: the verifier accepts iff committed sum == target(A).
# GF(2^128) as 128-bit vectors.
def trial(n,bound,R):
    A0=(1<<n)-1
    def coins(A):
        r=random.Random(hash((R,A if bound else 0))); return r.getrandbits(128),[r.getrandbits(128) for _ in range(n)]
    e,lam=coins(A0)            # array: all entries parity 1, one false equation (weight e)
    B={}
    for i,v in enumerate(lam):
        m=1<<i
        while v:
            h=v.bit_length()
            if h not in B: B[h]=(v,m);break
            v^=B[h][0];m^=B[h][1]
    v=e;m=0
    while v:
        h=v.bit_length()
        if h not in B: return 0
        v^=B[h][0];m^=B[h][1]
    A=A0^m; e2,l2=coins(A); s=e2   # octets in m are declared unlifted: parity target 0
    for i in range(n):
        if not A>>i&1: s^=l2[i]
    return s==0
for n in (100,140,910): print('naming bits:',n,'bits outside x',sum(trial(n,0,r) for r in range(200)),'inside x',sum(trial(n,1,r) for r in range(200)),'of 200')
# Key points (R6), with r lines and b grinding bits. The honest prover grinds on each line; the lazy one posts its first try.
# The reader pairs each posted point with the logged queries and tests the key against tg. Control: V skips the grinding bits.
def key_points(lazy,test,r=2,b=3,N=5000):
    R=random.Random(1); acc=blank=0
    for lk in range(N):
        ke=R.randrange(P); tg=Gq('tg',ke); log=[]; pts=[]
        for i in range(r):
            em=R.randrange(P); ex=0
            while True:
                ex+=1; ey=(ke+ex*em)%P; log.append((i,ex,ey))
                if Gq('esc',lk,i,ex,ey)%2**b==0 or lazy: break
            pts.append((i,ex,ey))
        if test and any(Gq('esc',lk,*p)%2**b for p in pts): continue
        keys=((y-x*(y-y2)*pow(x-x2,-1,P))%P for i,x,y in pts for i2,x2,y2 in log if i2==i and x2!=x)
        acc+=1; blank+=not any(Gq('tg',k)==tg for k in keys)
    return acc,blank
print('key points, (accepted, blank) of 5000: honest',key_points(0,1),'lazy',key_points(1,1),'lazy, bits untested',key_points(1,0))

# ---- Anchor windows ----
# Anchor windows: anchors of life outside every allowed window; heights one proof serves.
LIFE=4096; out=set(); o2=set()
for h in range(8192,8192+64):
    his=[h]+[x for x in range(h-63,h+1) if x%16==0]; lo=lambda hi:min(x for x in range(hi-LIFE-hi%16,hi+1,16) if hi+64<x+LIFE)
    out.add(min(map(lo,his))-(h-LIFE+1)); o2.add(lo(h)-(h-LIFE+1)); assert len(set(his))<=5 and all(hi<=h<lo(hi)+LIFE for hi in his)
print('anchor windows: last anchors missed',min(out),max(out),' at hi=h',min(o2),max(o2))
