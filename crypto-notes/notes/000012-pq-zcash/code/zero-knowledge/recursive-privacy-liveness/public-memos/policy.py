# Policies with a quorum step on a lazy oracle: what the list of calls, the test of fit and the derivation of keys must cover.
# The ledger modelled here has no tokens: the second word of a key leaf is uw, a child of the seed reserved for a later change of signature scheme, where leak.py has the token key tk.
import random, itertools
R=random.Random(7)
W=lambda: R.getrandbits(64)|1
class O:
    def __init__(s,over=None): s.t={}; s.over=over or {}; s.log=None
    def __call__(s,tag,*a):
        k=(tag,)+a
        kk=s.over[tag](a) if tag in s.over else k
        if kk not in s.t: s.t[kk]=W()
        if s.log is not None: s.log[k]=s.t[kk]
        return s.t[kk]
gen=lambda r:('vk',r*3+1); sign=lambda r,m:('sg',r*3+1,m); ver=lambda vk,m,s:s==('sg',vk[1],m)
def tree(H,l,d=4):
    if not l: return 0
    if d==0: return l[0]
    h=2**(d-1); return H('kr',tree(H,l[:h],d-1),tree(H,l[h:],d-1))
def path(H,l,i,d=4):
    if d==0: return []
    h=2**(d-1)
    return (path(H,l[:h],i,d-1)+[(0,tree(H,l[h:],d-1))]) if i<h else (path(H,l[h:],i-h,d-1)+[(1,tree(H,l[:h],d-1))])
def climb(H,x,p):
    for b,s in p: x=H('kr',s,x) if b else H('kr',x,s)
    return x
def Qu(H,avk,thr,kr,hv,slots,msg,lam):
    if H('pol',thr,kr,hv)!=avk or thr>lam or len(slots)!=lam: return False
    pl=[]
    for vk,uw,p,sg in slots:
        if len(p)!=4 or climb(H,H('lf',vk,uw),p)!=kr or not ver(vk,msg,sg): return False
        pl.append(sum(b<<i for i,(b,_) in enumerate(p)))
    return all(pl[i]<pl[i+1] for i in range(thr-1))
clean=lambda L: len(set(L.values()))==len(L) and 0 not in L.values()
# list D without and with Qu's calls; H_pol ignores kr
def listed():
    H=O({'pol':lambda a:('pol',a[0],a[2])}); D={}; H.log=D
    sk=W(); r,uw,vr=H('key',sk,5),H('key',sk,'uw'),H('key',sk,4)
    lv=[H('lf',gen(r),uw)]; kr=tree(H,lv); hv=H('hv',vr); avk=H('pol',1,kr,hv)   # named roster, listed
    be=H('key',vr,1,0); A=H('cell',H('rk',W(),H('ak',avk,be)),W()); msg=H('msg',H('tx',A),0,1)  # listed
    H.log=None; r2,uw2=W(),W(); l2=[H('lf',gen(r2),uw2)]; k2=tree(H,l2); sl=[(gen(r2),uw2,path(H,l2,0),sign(r2,msg))]
    ok=Qu(H,avk,1,k2,hv,sl,msg,1); c1=clean(D); H.log=D; Qu(H,avk,1,k2,hv,sl,msg,1)
    return ok,c1,clean(D)
# verdict of the quorum step against the test of fit
def fits(thr,mem,signers,lam):
    H=O(); ks=sorted([(gen(r),W(),r) for r in [W() for _ in range(mem)]]); lv=[H('lf',v,u) for v,u,_ in ks]
    kr=tree(H,lv); hv=W(); avk=H('pol',thr,kr,hv); msg=W(); sg=sorted(set(signers))
    sl=[(ks[i][0],ks[i][1],path(H,lv,i),sign(ks[i][2],msg)) for i in sg][:lam]
    while sl and len(sl)<lam: sl.append(sl[-1])
    fit=len(sg)>=max(1,thr) and thr<=lam
    return Qu(H,avk,thr,kr,hv,sl,msg,lam),fit
# quorums on all small sizes: any slots from roster keys (repeats allowed); count backing places
def quorums():
    n=bad=0
    for lam in(1,2,3):
      for mem in range(0,4):
        for rep in (0,1):
          H=O(); rr=[W() for _ in range(mem)]
          if rep and mem>1: rr[1]=rr[0]
          ks=[(gen(r),r+2,r) for r in rr]; lv=[H('lf',v,u) for v,u,_ in ks]; kr=tree(H,lv); hv=W(); msg=W()
          for thr in range(0,5):
            avk=H('pol',thr,kr,hv)
            for ch in itertools.product(range(mem),repeat=lam):
              sl=[(ks[i][0],ks[i][1],path(H,lv,i),sign(ks[i][2],msg)) for i in ch]; n+=1
              if Qu(H,avk,thr,kr,hv,sl,msg,lam) and len(set(ch))<max(1,thr): bad+=1
    H=O(); z=Qu(H,H('pol',0,5,6),0,5,6,[],9,0)
    return n,bad,z
# control for the premise that only leaves read uw: here uwB, vrB are children of uwA. Term closure after a key move on policy A.
def nested():
    T={'rA':['skA'],'uwA':['skA'],'vrA':['skA'],'rB':['skB'],'uwB':['uwA'],'vrB':['uwA'],'hvA':['vrA'],'hvB':['vrB'],
       'lfB':['uwB'],'krB':['lfB'],'avkB':['krB','hvB'],'beB':['vrB'],'nkB':['vrB'],'akB':['avkB','beB'],'hnB':['nkB'],'pkB':['akB','hnB']}
    K={'rA','uwA','hvA'}; ch=True          # vkB is a plain word, so no node
    while ch:
        ch=False
        for n,a in T.items():
            if n not in K and all(x in K for x in a): K.add(n); ch=True
    return 'pkB' in K, 'rB' in K
# control: seed as an argument under key 1; H_key(x,x) reads 8 bits, H_ak ignores avk
def seedarg():
    H=O({'key':lambda a:('kd',a[0]%256) if len(a)==2 and a[0]==a[1] else ('key',)+a,'ak':lambda a:('ak',a[1])})
    pk=lambda vr,k:H('pk',H('ak',0,H('key',vr,1,k)),H('nk',H('key',vr,2,k)))
    s=[W(),W()]; vr=[H('key',x,x) for x in s]; b=R.getrandbits(1)
    w0,w1=pk(vr[0],0),pk(vr[b],1)
    g=[H('key',x,x) for x in range(256) if pk(H('key',x,x),0)==w0][0]
    return (pk(g,1)!=w1)==bool(b)
# control for the hypothesis that each policy has its own vr: under a contrived H_pol that ignores thr, two policies on one vr have the same addresses
def sharedvr():
    H=O({'pol':lambda a:('pol',a[1],a[2])}); s=[W() for _ in range(3)]; vr=H('key',s[0],4)
    kr=tree(H,[H('lf',v,x) for v,x in sorted((gen(H('key',y,5)),H('key',y,'uw')) for y in s)])
    pk=lambda thr,k:H('pk',H('ak',H('pol',thr,kr,H('hv',vr)),H('key',vr,1,k)),H('nk',H('key',vr,2,k)))
    b=R.getrandbits(1); return (pk(3,b)!=pk(2,0))==bool(b)
print('(Qu passes, D clean without Qu calls, D clean with Qu calls)',{listed() for _ in range(200)})
print('(Qu passes, fit): thr 2, one signer',{fits(2,2,[0],2) for _ in range(100)},'two signers',{fits(2,2,[0,1],2) for _ in range(100)},'wide',{fits(3,3,[0,1,2],2) for _ in range(50)})
mis=n=0
for lam in(1,2,3):
  for mem in range(0,4):
    for thr in range(0,5):
      for k in range(mem+1):
        for s in itertools.combinations(range(mem),k):
          a,b=fits(thr,mem,list(s),lam); n+=1; mis+=a!=b
print('fit equals box verdict: cases',n,'mismatch',mis)
print('cases, short quorums, lam=0 passes',quorums())
print('nested derivation (pkB open, rB known)',nested())
print('seed as an argument: wins of 300',sum(seedarg() for _ in range(300)))
print('shared vr: wins of 300',sum(sharedvr() for _ in range(300)))
