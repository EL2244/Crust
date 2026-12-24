"""Freshet, in one process: parties deal lots and locks, vote, and assemble a signature that OpenSSL's ML-DSA-65 verifier judges.
Key, nonces, locks and identity signatures have their full size. Links, echoes and the coins of tests are ideal, and lots are dealt with no test unless a line names one.
A move drops or weakens one rule. The coalition reads messages and the states of its own parties, and the same move runs under all rules.
The move on shares in the clear is not run at N = 4, where 2f shares are too few. At N = 37 only the move with stolen vote keys runs.
Run: python3 code/calc/run.py variants/freshet_demo.py
"""
import _fips204
from _mldsa_plain import *
from _freshet import *
from cryptography.hazmat.primitives.asymmetric import mldsa
from scipy.special import ndtr


def run(N, VIEWS):
    rng.bit_generator.state=np.random.default_rng([2026,N]).bit_generator.state
    f=(N-1)//3; T=N-f; Dl=f+1; k=3 if f==3 else min(5,f+1); d=f+k-1; G_=-(-5//k); b=13 if N<=25 else 14
    P=list(range(1,N+1)); C=sorted(int(x) for x in rng.permutation(P)[:f]); Hn=[int(x) for x in rng.permutation([i for i in P if i not in C])]; SL=[Q-1-i for i in range(k)]
    rho=X("rho"); A=ExpandA(rho); g=lambda s,n: np.rint(rng.normal(0,s,(n,256))).astype(np.int64)
    def share(x):  # five polynomials, k to a sharing polynomial of degree f + k - 1
        x=np.concatenate([x%Q,np.zeros((G_*k-5,256),np.int64)]).reshape(G_,k,256).transpose(1,0,2)
        free=rng.integers(0,Q,(f,G_,256)); return mm(lag(SL+P[:f],P),np.concatenate([x,free]))
    def slots(xs,V): return centre(mm(lag(xs,SL),V).transpose(1,0,2).reshape(-1,256)[:5],Q)
    Enc=lambda w:((w%Q)*2**(b+1)+Q)//(2*Q)%2**b
    Dec=lambda x:(2*Q*x+2**b)//2**(b+1)
    s1=[g(90.5,5) for _ in range(Dl)]; s2=[g(40.5,6) for _ in range(Dl)]
    t=(matvec(A,sum(s1))+sum(s2))%Q; t1,t0=Power2Round(t); pk=rho+pack(t1,10); tr=H(pk,64); S1=sum(share(x) for x in s1)%Q
    PK=mldsa.MLDSA65PublicKey.from_public_bytes(pk)
    ids={i:mldsa.MLDSA65PrivateKey.generate() for i in P}; idp={i:ids[i].public_key() for i in P}
    def rot(v,e): r=np.roll(v,e%256,-1).copy(); r[...,:e%256]*=-1; return -r if e>=256 else r
    R0=np.array([rot(A[:,0],e).reshape(-1)%Q for e in range(512)]); R1=[rot(A[:,1],e).reshape(-1)%Q for e in range(16)]
    def nonce(false=False):
        ys=[(g(8000,5),g(2142,6)) for _ in range(Dl)]
        ex=rng.integers(0,512,Dl); w=Dec(sum(rot(Enc(matvec(A,y)+e),x) for (y,e),x in zip(ys,ex))%2**b).reshape(-1); Y=sum(rot(share(y),x) for (y,_),x in zip(ys,ex))%Q
        if false: Y=(Y+share(g(90000,5)))%Q
        best=None
        for bb in range(16):
            low=((w+R1[bb]+R0+GAMMA2)%Q)%(2*GAMMA2); sc=ndtr(-np.minimum(low,2*GAMMA2-low).astype(np.float32)/17700).sum(1); a=sc.argmin()
            if best is None or sc[a]<best[0]: best=(sc[a],a,bb)
        _,a,bb=best; one=np.zeros(256,np.int64); one[0]=1; dl=np.zeros((5,256),np.int64); dl[0]=rot(one,a); dl[1]=rot(one,bb)
        return dict(Y=Y,w1=HighBits(((w+R0[a]+R1[bb])%Q).reshape(6,256)),dl=dl)
    def verify(sig,M,ctx):
        try: PK.verify(sig,M,ctx); return True
        except Exception: return False
    def digest(v,M,nz): return X("dig",pk,v.to_bytes(8,"little"),pack(nz["w1"],4),M,n=64)
    def notarize(LN,i,dig): o=LN.vote(i,dig); o["sig"]=ids[i].sign(dig+o["chk"],b"notarize"); return o
    def cert_ok(dig,phi,sigs):
        try:
            for i,s in sigs.items(): idp[i].verify(s,dig+chk(dig,i,ev(phi,i)),b"notarize")
            return len(sigs)>=T
        except Exception: return False
    def chall(dig,phi,M,nz):
        salt=X("coin",dig,el(phi),n=48); ct=H(mu_of(tr,salt,M)+pack(nz["w1"],4),48); return salt,ct,SampleInBall(ct)
    def padq(dig,i,key): 
        bts=X("pad",dig,bytes([i]),el(key),n=G_*256*4+400); v=[x for j in range(0,len(bts)-2,3) if (x:=int.from_bytes(bts[j:j+3],"little")&0x7FFFFF)<Q]
        return np.array(v[:G_*256]).reshape(G_,256)
    def finalize(LF,i,dig,c,nz,pad=1): o=LF.vote(i,dig); o["ct"]=(nz["Y"][i-1]+mul(c,S1[i-1])+pad*padq(dig,i,o["key"]))%Q; return o
    def sign(z,ct,c,nz):
        z=z+nz["dl"]; w=(matvec(A,z)-mul(c,t1<<13))%Q; h=(HighBits(w)!=nz["w1"]).astype(np.int64)
        if size(z)>=GAMMA1-BETA or h.sum()>55 or (UseHint(h,w)!=nz["w1"]).any(): return None
        return sigEncode(ct,z,h)
    def assemble(pay,ct,c,nz,M,salt,cap=6000):  # pay: party -> decrypted share
        xs=sorted(pay); V=np.array([pay[i] for i in xs]); tryit=lambda ix:(lambda s:s if s and verify(s,M,salt) else None)(sign(slots([xs[j] for j in ix],V[ix]),ct,c,nz))
        s=tryit(sorted(rng.permutation(len(xs))[:d+1]))
        if s: return s,0,[]
        mix=rng.integers(0,Q,V[0].size); y=[int(((v.reshape(-1)*mix)%Q).sum()%Q) for v in V]; gg=max(0,(len(xs)-T)-(T-d-1)); seen=set()
        for n in range(1,cap if gg else 2):
            keep=sorted(rng.permutation(len(xs))[gg:]); good=bw([xs[j] for j in keep],[y[j] for j in keep],d)
            if good is None: continue
            ix=[keep[j] for j in good[:d+1]]; fit=mm(lag([xs[j] for j in ix],xs),np.array([[y[j]] for j in ix]))[:,0]; ag=tuple(j for j in range(len(xs)) if fit[j]==y[j])
            if len(ag)<T or ag in seen: continue
            seen.add(ag); s=tryit(list(ag[:d+1]))
            if s: return s,n,[xs[j] for j in range(len(xs)) if j not in ag]
        return None,cap,[]
    def falserow(o,fool):  # a row that is true at the points in fool
        z=np.array([1],np.int64)
        for x in fool: z=(np.append(0,z)-x*np.append(z,0))%Q
        o["row"]=(o["row"]+z[:,None]*rng.integers(1,Q,9))%Q; return o
    def view(v,mode):
        nz=nonce(mode=="false lot"); LN=Lock(N,f,2,C if mode!="calm" else ()); LF=Lock(N,f,0); M=b"block %d"%v; dig=digest(v,M,nz)
        order=list(rng.permutation(P)) if mode=="calm" else C+list(rng.permutation(Hn)); got=[]
        for n1,i in enumerate(order,1):
            o=notarize(LN,int(i),dig)
            if mode=="false rows" and i in C: falserow(o,list(rng.permutation(Hn)[:f]))
            got.append(o); r=open_lock(got,dig,N,f)
            if r: break
        phi,ok,_=r; assert cert_ok(dig,phi,{o["i"]:o["sig"] for o in got if o["i"] in ok})
        salt,ct,c=chall(dig,phi,M,nz); got=[]; out=None
        if mode=="false shares":
            zz=lag(list(Hn[:d])+[SL[0]],P)[:,d]; e=rng.integers(1,Q,(G_,256))   # cheaters move to a polynomial that fits d honest points
        for n2,i in enumerate(order,1):
            o=finalize(LF,int(i),dig,c,nz)
            if mode=="false rows" and i in C: falserow(o,list(rng.permutation(Hn)[:f]))
            if mode=="false shares" and i in C: o["ct"]=(o["ct"]+zz[i-1]*e)%Q
            got.append(o); r=open_lock(got,dig,N,f)
            if r and (mode!="false shares" or n2==N) :
                out=assemble({o["i"]:(o["ct"]-padq(dig,o["i"],ev(r[0],o["i"])))%Q for o in got if o["i"] in r[1]},ct,c,nz,M,salt,20 if mode=="false lot" else 6000)
                if out[0]: break
        return n1,n2,out,(nz,LN,LF,M,dig,phi,salt,ct,c)
    def assemble0():
        _,_,_,(nz,LN,LF,M,dig,phi,salt,ct,c)=view(300,"calm"); zz=lag(list(Hn[:d])+[SL[0]],P)[:,d]; e=rng.integers(1,Q,(G_,256))
        V=np.array([(nz["Y"][i-1]+mul(c,S1[i-1])+(zz[i-1]*e if i in C else 0))%Q for i in P]); mix=rng.integers(0,Q,V[0].size); y=[int(((v.reshape(-1)*mix)%Q).sum()%Q) for v in V]
        good=bw(P,y,d)
        if good is None: return "no polynomial"
        s=sign(slots([P[j] for j in good[:d+1]],V[good[:d+1]]),ct,c,nz); return "signed" if s and verify(s,M,salt) else "a false polynomial, no signature"
    sent=lambda o:{x:y for x,y in o.items() if x!="key"}
    class View:  # one view with honest voters. Each casts one notarize vote, and one finalize vote on a notarization that passes V2
        def __init__(s,v,K=2,off=None,base=None): s.v,s.nz,s.LN,s.LF,s.M,s.c=v,nonce(),Lock(N,f,K,off=off,base=base),Lock(N,f,0,base=base),{},{}
        def dig(s,M): return digest(s.v,M,s.nz)
        def v1(s,i,M):
            if s.M.setdefault(i,M)==M: return sent(notarize(s.LN,i,s.dig(M)))
        def v3(s,i,M,phi,sigs):
            if i not in s.c and cert_ok(s.dig(M),phi,sigs): s.c[i]=chall(s.dig(M),phi,M,s.nz)[2]; return sent(finalize(s.LF,i,s.dig(M),s.c[i],s.nz))
    at0=lambda votes:mm(lag([o["i"] for o in votes],[0]),np.array([o["row"] for o in votes]))[0]
    def signed(dig,phi,votes,keys):  # the signatures of votes whose checks fit phi, and new ones under the identity keys that the coalition holds
        return {o["i"]:o["sig"] for o in votes if o["chk"]==chk(dig,o["i"],ev(phi,o["i"]))}|{i:ids[i].sign(dig+chk(dig,i,ev(phi,i)),b"notarize") for i in keys}
    def opened(dig,votes): psi,ok,_=open_lock(votes,dig,N,f); return {o["i"]:(o["ct"]-padq(dig,o["i"],ev(psi,o["i"])))%Q for o in votes if o["i"] in ok}
    def split(K):  # the leader shows a block of its own to each of f + 1 voters, names a challenge, and has that block signed
        V=View(400,K); seen={b"block for %d"%i:V.v1(i,b"block for %d"%i) for i in Hn[:f+1]}
        ct,M=min((chall(V.dig(M),at0(list(seen.values())+[V.LN.vote(l,V.dig(M)) for l in C]),M,V.nz)[1],M) for M in seen); dig=V.dig(M)
        votes=[seen[M]]+[V.v1(i,M) for i in Hn[f+1:]]+[notarize(V.LN,l,dig) for l in C]; phi=open_lock(votes,dig,N,f)[0]; salt,ct2,c=chall(dig,phi,M,V.nz)
        s=assemble(opened(dig,[V.v3(i,M,phi,signed(dig,phi,votes,())) for i in Hn]),ct2,c,V.nz,M,salt)[0]; assert s; return s[:48]==ct
    def holders(L,b,through):  # the degree test of P3 on the rows of dealer b, which publishes the scores through the points of f + 1 parties of its choice
        w,mask=rng.integers(0,Q,(16,9*L.K+9)),rng.integers(0,Q,(f+1,16)); score={l:(ev(mask,l)+mm(w,L.col[:,b,l-1].reshape(-1,1))[:,0])%Q for l in P}
        return [l for l in Hn if (mm(lag(through,[l]),np.array([score[x] for x in through]))[0]==score[l]).all()]
    def two_salts(V,voters,own,keys,S,l,shift,known):
        # After the notarize votes the coalition forms a second polynomial, true at S and moved by shift at l, and shows it to as many voters as it can spare.
        # It holds the dealt states of own and the identity keys of keys. It adds to known what it takes for shares of s1, and gives the number of salts that pass.
        M=b"block %d"%V.v; dig=V.dig(M); votes=[V.v1(i,M) for i in voters]; phi=at0((votes+[V.LN.vote(i,dig) for i in own])[:T])
        phis=[phi,(phi+np.array(solve(vander(S+[l],f),[0]*f+[1]))[:,None]*shift)%Q]; certs=[(ph,signed(dig,ph,votes,keys)) for ph in phis]
        c1,c2=[chall(dig,ph,M,V.nz)[2] for ph in phis]; B=[i for i in voters if i not in known][:len(voters)+len(own)-d-1]
        fin=[i in B and V.v3(i,M,*certs[1]) or V.v3(i,M,*certs[0]) or V.v3(i,M,*certs[1]) for i in voters]
        pay=opened(dig,fin+[finalize(V.LF,i,dig,c1,V.nz) for i in own]); base=[i for i in pay if i not in B][:d+1]; h=_fips204.ntt(c2-c1)
        for i in B if h.all() else (): known[i]=_fips204.intt(_fips204.ntt(pay[i]-mm(lag(base,[i]),np.array([pay[j] for j in base]))[0])*np.array([inv(x) for x in h])%Q)
        return sum(cert_ok(dig,*x) for x in certs)
    def forges(s):  # a block that nobody voted for, signed from s1 and the public key
        for _ in range(20):
            y=g(20000,5); w1=HighBits(matvec(A,y)); ct=H(mu_of(tr,bytes(48),b"no vote")+pack(w1,4),48); c=SampleInBall(ct); sig=sign(y+mul(c,s),ct,c,dict(dl=0,w1=w1))
            if sig and verify(sig,b"no vote",bytes(48)): return True
        return False
    def loot(play,own):  # up to three views: salts that pass and true shares of honest parties in the first, and the view after which the key shows and signs
        known={i:S1[i-1] for i in own}; first=None
        for n in (1,2,3):
            salts=play(500+n,known); true=sum(bool((x==S1[i-1]).all()) for i,x in known.items() if i not in own); first=first or (salts,true); xs=list(known)[:d+1]
            if len(xs)>d and ((key:=slots(xs,np.array([known[i] for i in xs])))==sum(s1)).all() and forges(key): return (*first,n)
        return (*first,None)
    def off(test):  # a corrupt dealer of the base moves the point of one honest party. Rows outside the base come from all columns, and the checks read columns alone
        b,l=C[0],Hn[-1]; base=sorted(([b]+[i for i in P if i!=b])[:T])
        def play(v,known):
            V=View(v,off=(b,l),base=base); return two_salts(V,holders(V.LN,b,test) if test else Hn,C,C,Hn[:f],l,lag(base,[0])[0,base.index(b)],known)
        return loot(play,C)
    def stolen():  # all parties keep their dealt states and vote, and a thief holds N - 2f identity keys, or one fewer
        out=[loot(lambda v,known:two_salts(View(v),P,[],P[:n],P[-f:],1,1,known),[]) for n in (N-2*f,N-2*f-1)]; assert out[0][0]==2 and out[0][2] and out[1]==(1,0,None)
        print("stolen vote keys and no dealt state (salts, key shares, views until the key): N - 2f keys %s | one fewer %s"%tuple(out))
    if not VIEWS: return stolen()
    hs=[]
    for v in range(VIEWS):
        n1,n2,out,_=view(v,"calm"); assert out[0] and n1==n2==T; hs.append(out[0][-1])
    print("calm: %d of %d views give a signature that the stock verifier accepts, each at vote %d; hints mean %.1f, most %d"%(len(hs),VIEWS,T,np.mean(hs),max(hs)))
    for mode in ("false rows","false shares","false lot"):
        rs=[view(100+j,mode) for j in range(1 if mode=='false lot' else 3)]; assert all(bool(r[2][0])==(mode!="false lot") for r in rs)
        print(mode,"| votes read:",[(r[0],r[1]) for r in rs],"| signed:",[bool(r[2][0]) for r in rs],"| trials:",[r[2][1] for r in rs],"| points off the polynomial:",[len(r[2][2]) for r in rs])
    out=assemble0(); assert out!="signed"
    print("such false shares, decoded with no guess (unique decoding alone):",out)
    # hiding: forms that honest rows show on the free part, over F_q[U]/(U^9-10) read as one coordinate with scalars in F_q
    def hidden(K,groups):
        Dm=T-f; al=[np.append(1,rng.integers(1,Q,K)) for _ in groups]; vec=lambda a,x:np.kron(a,vander([x],Dm-1)[0])%Q
        F=[vec(a,x) for a,G in zip(al,groups) for x in G]; return [rank(F+[vec(a,0)])>rank(F) for a in al]
    print("ranks: salt hidden at a split f, f:",hidden(2,[Hn[:f],Hn[f:2*f]]),"| at f + 1, f:",hidden(2,[Hn[:f+1],Hn[f+1:]]),"| on f + 1 blocks with one vote each:",all(hidden(2,[[i] for i in Hn[:f+1]])),"| with no multipliers, split 1, f:",hidden(0,[Hn[:1],Hn[1:f+1]]))
    out=split(0),split(2); assert out==(True,False)
    print("f + 1 blocks with one vote each, the signature holds the challenge that the leader named then: unbound salt %s | bound salt %s"%out)
    _,_,_,(nz,LN,LF,M,dig,phi,salt,ct,c)=view(200,"calm")
    few=Hn[:f]+C
    def found(L,pad=1):  # the rows of the 2f votes, interpolated at X = 0 and set right at the cheaters' own keys: true keys for pads, and a signature from the 2f shares
        votes=[sent(finalize(L,i,dig,c,nz,pad)) for i in few]; psi=at0(votes); fix=mm(lag(C,Hn+C),np.array([L.col[0,0,l-1]-ev(psi,l) for l in C]))
        key={i:(ev(psi,i)+x)%Q for i,x in zip(Hn+C,fix)}; s=2*f>d and sign(slots(few[:d+1],np.array([o["ct"]-pad*padq(dig,o["i"],key[o["i"]]) for o in votes[:d+1]])),ct,c,nz)
        return sum(bool((key[i]==L.col[0,0,i-1]).all()) for i in Hn),bool(s) and verify(s,M,salt)
    out=[found(LF),found(Lock(N,f,0,T=2*f)),found(Lock(N,f-1,0,T=T)),found(LF,0)]; assert out==[(0,False),(T,2*f>d),(T,2*f>d),(0,2*f>d)]
    print("f honest finalize votes, honest keys for pads found and a signature: under all rules %s | a lock of degree 2f - 1 in X %s | of degree f - 1 in Y %s | shares in the clear %s"%(*out[:3],out[3][1] if 2*f>d else "not run, 2f shares are too few"))
    out=off(None),off(Hn[:f+1]),off(Hn[:f]+Hn[-1:]); assert out[0][0]==2 and out[0][2] and out[1]==out[2]==(1,0,None)
    print("a false point from a dealer (salts, key shares, views until the key): no degree test %s | the test, scores on the true rows %s | scores through the false point %s"%out)
    stolen()
    def spare(false):  # P5 on one spare lot. A false dealer moves its slots by a polynomial that vanishes at f + 1 honest points. Beside a true dealer the cheaters send false sums
        x=g(20000,5); true=share(x); Z=lag(Hn[:f+1]+SL[:k-1],P)[:,f+1]; moved=(true+Z[:,None,None]*rng.integers(1,Q,(G_,256)))%Q
        dealt={i:moved[i-1] if false and i in Hn else true[i-1] for i in P}; salts={i:rng.bytes(32) for i in P}; root={i:X("leaf",salts[i],el(dealt[i])) for i in P}
        sums={i:dealt[i] if false or i in Hn else (dealt[i]+1)%Q for i in P}      # a sender that does not fit shows the leaf that it was dealt
        part=mm(lag(SL,P),np.concatenate([x%Q,np.zeros((G_*k-5,256),np.int64)]).reshape(G_,k,256).transpose(1,0,2)); mix=rng.integers(0,Q,part[0].size)
        zero=[inv(np.prod([i-a for a in SL],dtype=object)) for i in P]; fit=bw(P,[int((((sums[i]-part[i-1]).reshape(-1)%Q*mix)%Q).sum())*zero[i-1]%Q for i in P],f-1) or []
        stands=[i for i in P if i-1 not in fit and root[i]==X("leaf",salts[i],el(dealt[i])) and (dealt[i]==sums[i]).all()]
        return len(fit)>=T,len(fit)>=2*f and not stands,bool((slots(Hn[:d+1],np.array([dealt[i] for i in Hn[:d+1]]))==x).all())
    out=spare(True),spare(False); assert out==((True,False,False),(True,True,True))
    print("a spare passes a count of agreeing points, passes the rule on showings, and is the true lot at the honest parties: false dealer %s | true dealer %s"%out)


for N in (4, 10, 16, 25, 37):
    print("N =", N)
    run(N, 10 if N < 37 else 0)
