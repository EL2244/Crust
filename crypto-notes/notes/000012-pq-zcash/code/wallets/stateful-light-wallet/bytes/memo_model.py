# Byte model of the wallet's addresses, channels, memos, device, Rec and Scan. Hashes are blake2b and shake256; the KEM is a toy (true lengths, re-encryption, no secrecy); channel numbers are bounded by 2^8 in place of 2^16. Balance, spends, transaction ids and paths are not modelled.
# DEL holds the names of rules switched off in a control.
import hashlib, random, struct
DEL=set(); MB=256
def enc(x):
    if isinstance(x,bool): x=int(x)
    if isinstance(x,int): x=x.to_bytes(32,'little')
    if isinstance(x,str): x=x.encode()
    return struct.pack('<I',len(x))+x
def H(tag,*xs,n=32):
    b=enc(tag)+b''.join(enc(x) for x in xs)
    return hashlib.blake2b(b,digest_size=32).digest()[:n] if n<=32 else hashlib.shake_256(b).digest(n)
FMT=12   # format byte
PAR=H('par',FMT,4,2,256,100,'kem-text')
def F(k,t,*xs,n=32): return H('F',k,PAR,t,*xs,n=n) if n>0 else b''   # t: role; here coins (roles 3, 21) are drawn at random and addresses pass without the registry (8, 9)
def xor(a,b): assert len(a)==len(b); return (int.from_bytes(a,'little')^int.from_bytes(b,'little')).to_bytes(len(a),'little')
lo=lambda y:y[:8]
I=lambda b:int.from_bytes(b,'little')
MAX=21*10**14; V=4
def keygen(d,z): ek=hashlib.shake_256(b'ek'+d).digest(1568); return ek,(ek,z)
def encaps(ek,m):
    h=hashlib.sha3_256(ek).digest(); return xor(m,h)+hashlib.shake_256(b'c'+h+m).digest(1536), hashlib.sha3_256(b'K'+h+m).digest()
def decaps(dk,ct):
    h=hashlib.sha3_256(dk[0]).digest(); c,K=encaps(dk[0],xor(ct[:32],h)); return K if c==ct else None
class Acct:
    def __init__(s,seed):
        s.avk=H('avk',seed); s.vr=H('vr',seed); s.ik,s.ovk,s.chg=[F(s.vr,i) for i in range(3)]; s.cache={}
    def pk(s,j): return H('pk',H('ak',s.avk,H('key',s.vr,1,j)),H('nk',H('key',s.vr,2,j)))
    def inner(s,w): return I(w[:15])+FMT*2**120+2**127
    def label(s,a,i): u=F(s.ik,6,a,i,n=9); return u+xor((4*a+i).to_bytes(7,'little'),F(s.ik,7,u,n=7))
    def addr(s,a):
        if a not in s.cache:
            ek,dk=keygen(F(s.ik,4,a),F(s.ik,5,a)); st=bytes([FMT])+s.pk(a+FMT*2**120)+b''.join(s.label(a,i) for i in range(V))+ek
            s.cache[a]=(st,H('fp',PAR,st),dk)
        return s.cache[a]
    def nf(s,nt,e): j,v,psi,rcm=nt; return H('nf',H('mk',H('key',s.vr,2,j),H('ak',s.avk,H('key',s.vr,1,j)),rcm,psi),e)
def cmof(rcm,pk,psi,v): return H('cm',H('k',rcm,pk),psi,v)
SALT={}
def salt(ovk,st,i): return SALT.setdefault((ovk,st,i),random.Random(ovk+st[:40]+bytes([i])).randrange(256))
def chan(ovk,st,i,r=None):
    r=salt(ovk,st,i) if r is None else r
    fp=H('fp',PAR,st); ct,K1=encaps(st[97:],F(ovk,10,fp,i,0 if 'nosalt' in DEL else r)); return fp,ct,H('K',PAR,K1,fp,i,H('ct',ct))
FORCE={}
def name(K,m): return FORCE.get((K,m)) or F(K,11,m,n=6)
NC={}
def names(K):
    if K not in NC: NC[K]={F(K,11,m,n=6):m for m in range(MB-1,-1,-1)}
    return NC[K]
def region(x,slot,L,j): return [(0,0),(j*L,L),(j*L+slot*(L//4),L//4)][x]
yy=lambda y: b'' if 'ctrpad' in DEL else y
def entry(k,y,tag,field): return tag+F(k,12,lo(yy(y)),tag,n=3)+xor(field.to_bytes(7,'little'),F(k,13,yy(y),tag,n=7))
def chk(k,loy,tag,c): return 'nochk' in DEL or F(k,12,yy(loy),tag,n=3)==c
def rcmof(k,psi,tag,field,bit,text): return F(k,14,psi,tag,field,0 if 'nobit' in DEL else bit,H('text',text))
def feekeys(A,tags,Ds,tid=0,w=0):
    r=[0 if 'now' in DEL else w,tid,(b'' if 'notags' in DEL else b''.join(tags)),H('cleardigest',tid)]+([] if 'noD' in DEL else [b''.join(Ds[:-1])]); return A.inner(F(A.chg,18,*r)),F(A.chg,19,*r)
def press(A,q):
    acts=q['acts']; n=len(acts); c=(n+3)//4; n1=n+(q['id']!=0)
    f=sum(1 for a in acts if a['k']=='pay' and a['m']==0); T=q['words']*32-2-16*n1-1620*f
    if T<0 or f>255 or not n: return None
    L=T//c; tags=[];cms=[];info=[];used=[];us=[]
    for p,a in enumerate(acts):
        if a['k']=='spend':
            j,v,psi,rcm=a['note']; cms.append(cmof(rcm,A.pk(j),psi,v)); tags.append(a['tag']); info.append(None); continue
        if not 0<=a['x']<=2: return None
        psi=a['psi']; o,l=region(a['x'],p%4,L,p//4); text=a['text'].ljust(l,b'\0')
        if len(text)!=l or not 0<=a['v']<=MAX: return None
        if 'noover' not in DEL and any(o<o2+l2 and o2<o+l for o2,l2 in used): return None
        if l: used.append((o,l))
        if a['k']=='pay':
            if not 0<=a['i']<V or len(a['st'])!=1665 or a['m']<0 or ('nobound' not in DEL and a['m']>=MB): return None
            fp,ct,k=chan(A.ovk,a['st'],a['i']); tag=name(k,a['m']); pk=a['st'][1:33]; bit=a['m']==0
            if bit: us.append(a['st'][33+16*a['i']:42+16*a['i']])
        else: fp=ct=None;k=A.chg;tag=a['tag'];pk=A.pk(A.inner(F(A.chg,15,psi)));bit=False
        fld=a['v']+2**54*a['x']; cms.append(cmof(rcmof(k,psi,tag,fld,bit,text),pk,psi,a['v'])); tags.append(tag); info.append((k,fld,text,o,l,fp,ct,bit))
    if q['id']: tags.append(q['idtag'])
    if len(set(tags))!=len(tags) or ('nolab' not in DEL and len(set(us))!=len(us)): return None
    Ds=[]
    for j in range(c):
        al=[H('spend' if acts[p]['k']=='spend' else 'output',acts[p]['theta'],cms[p]) if p<n else b'\0'*32 for p in range(4*j,4*j+4)]; af=b'\0'*32
        if j==c-1: jj,rc=feekeys(A,tags,Ds+[None],q['id'],q['w']); kch=H('k',rc,A.pk(jj)); af=H('fee',kch,q['w'],q['feemax'])
        Ds.append(H('desc',H('rk',q['zeta'][j],A.avk),H('link',H('acts',*al,af),q['rho'],q['sigma'][j],q['emax'])))
    D=Ds[-1]; ents=b'';ops=[]; tail=bytearray(F(A.chg,17,D,n=T))
    for p,a in enumerate(acts):
        if info[p] is None: ents+=entry(A.chg,D,tags[p],q['w']); continue
        k,fld,text,o,l,fp,ct,bit=info[p]; ents+=entry(k,a['psi'],tags[p],fld)
        if l: tail[o:o+l]=xor(text,F(k,16,tags[p] if 'ctrpad' in DEL else a['psi'],n=l))
        if bit: lb=a['st'][33+16*a['i']:49+16*a['i']]; ops.append(mkop(lb,fp,D,ct,xor(fp+bytes([salt(A.ovk,a['st'],a['i'])]),F(A.ovk,20,D,lb[:9],n=33))))
    if q['id']: ents+=entry(A.chg,D,q['idtag'],q['w'])
    ops.sort(key=lambda o:I(o[:9]))
    return dict(n=n,id=q['id'],D=Ds,memo=bytes([FMT,f])+ents+b''.join(ops)+bytes(tail),kch=kch,cms=cms)
def mkop(lb,fp,D,ct,rec): u=lb[:9]; return lb+F(fp,12,lo(D),u,n=3)+rec+ct
def form(A,q,ef,e,fee):
    prs=[(A.nf(a['note'],e),A.nf(a['note'],e+1)) if a['k']=='spend' else (ef['cms'][p],a['psi']) for p,a in enumerate(q['acts'])]
    return dict(n=ef['n'],id=ef['id'],D=ef['D'],memo=ef['memo'],e=e,fee=fee,pairs=prs,cmchg=H('cm',ef['kch'],ef['D'][-1],q['w']-fee))
def size(b): return 60+32*len(b['D'])+64*b['n']+len(b['memo'])+(64 if b['id'] else 0)
def parse(b):
    m=b['memo']; n1=b['n']+(b['id']!=0)
    if len(m)<2 or m[0]!=FMT or b['n']<1 or len(b['pairs'])!=b['n'] or len(b['D'])!=(b['n']+3)//4: return None
    f=m[1]; o=2+16*n1; T=len(m)-o-1620*f
    if T<0: return None
    return [m[2+16*p:18+16*p] for p in range(n1)],[m[o+1620*r:o+1620*(r+1)] for r in range(f)],m[o+1620*f:],T//len(b['D'])
def fits(A,b,P,p,k,a,bit):
    en,_,tail,L=P; cm,psi=b['pairs'][p]; t=en[p][:6]
    if not chk(k,lo(psi),t,en[p][6:9]): return None
    fld=I(xor(en[p][9:],F(k,13,yy(psi),t,n=7))); v,x=fld%2**54,fld>>54
    if x>2 or v>MAX: return None
    o,l=region(x,p%4,L,p//4); text=xor(tail[o:o+l],F(k,16,t if 'ctrpad' in DEL else psi,n=l))
    j=A.inner(F(A.chg,15,psi)) if a is None else a+FMT*2**120; rcm=rcmof(k,psi,t,fld,bit,text)
    return (j,v,psi,rcm,text.rstrip(b'\0')) if cmof(rcm,A.pk(j),psi,v)==cm else None
def feefit(A,b,P):
    D=b['D'][-1]
    for e_ in P[0]:
        if not chk(A.chg,lo(D),e_[:6],e_[6:9]): continue
        w=I(xor(e_[9:],F(A.chg,13,yy(D),e_[:6],n=7)))
        if w<b['fee'] or w>MAX: continue
        j,rc=feekeys(A,[t[:6] for t in P[0]],b['D'],b['id'],w)
        if cmof(rc,A.pk(j),D,w-b['fee'])==b['cmchg']: return (j,w-b['fee'],D,rc,b'')
def inv(A,lb):
    z=I(xor(lb[9:16],F(A.ik,7,lb[:9],n=7))); a,i=z//4,z%4
    return (a,i) if F(A.ik,6,a,i,n=9)==lb[:9] else None
def opens(A,b):
    P=parse(b); out=[]
    for op in (P[1] if P else []):
        r=inv(A,op)
        if not r: continue
        a,i=r; st,fp,dk=A.addr(a); D=b['D'][-1]; u=op[:9]
        if 'nochk' not in DEL and F(fp,12,lo(D),u,n=3)!=op[16:19]: continue
        ct=op[52:]; K1=decaps(dk,ct)
        if not K1: continue
        K=H('K',PAR,K1,fp,i,H('ct',ct)); t0=F(K,11,0,n=6)
        if 'nofit0' in DEL or any(P[0][p][:6]==t0 and fits(A,b,P,p,K,a,1) for p in range(b['n'])): out.append((K,a))
    return out
def posted(A,b):
    "keys listed by a post: own output named F(chg;22,e',b'), fits, fee note fits too"
    P=parse(b); out=[]
    if not P or ('nopostfee' not in DEL and not feefit(A,b,P)): return out
    nm={F(A.chg,22,e_,k_,n=6) for e_ in range(3,8) for k_ in range(4)}
    for p_ in range(b['n']):
        if P[0][p_][:6] not in nm: continue
        r=fits(A,b,P,p_,A.chg,None,0)
        if not r: continue
        tx=r[4]
        if tx[:2]!=b'PK': continue
        c=I(tx[2:4]); tx=tx.ljust(4+42*c,b'\0')
        out+=[(tx[4+42*q_+7:4+42*q_+39],I(tx[4+42*q_:4+42*q_+7])//4) for q_ in range(c)]
    return out
def table(Ks):
    t={}
    for K,a in Ks:
        for g,m in names(K).items(): t.setdefault(g,[]).append((K,a,m))
    return t
def credits(A,b,tb,own=True,anyv=False):
    P=parse(b); out={}
    if not P: return out
    if own and 'noand' not in DEL and not feefit(A,b,P): own=False
    for p in range(b['n']):
        for k,a,bit in ([(A.chg,None,0)] if own else [])+[(K,a,m==0) for K,a,m in tb.get(P[0][p][:6],[])]:
            r=fits(A,b,P,p,k,a,bit)
            if r and (r[1]>0 or anyv): out[b['pairs'][p][0]]=r
    r=feefit(A,b,P) if own else None
    if r and (r[1]>0 or anyv): out[b['cmchg']]=r
    return out
def Rec(A,chain,anyv=False):
    tb=table(dict.fromkeys(k for b in chain for k in opens(A,b)+posted(A,b))); out={}
    for b in chain: out.update(credits(A,b,tb,True,anyv))
    return out
ROWS=[0]
def Scan(A,chain):
    clear=[]
    for b in chain:
        P=parse(b); clear.append(([o[:19] for o in P[1]],[e[:9] for e in P[0]],lo(b['D'][-1])) if P else ([],[],b''))
    def row(i): ROWS[0]+=1; return chain[i]
    Ks={}
    for i,(lbs,_,lD) in enumerate(clear):
        if any((r:=inv(A,l)) and ('nochk' in DEL or F(A.addr(r[0])[1],12,lD,l[:9],n=3)==l[16:19]) for l in lbs): Ks.update(dict.fromkeys(opens(A,row(i))))
    for i,(_,ens,lD) in enumerate(clear):
        if any(chk(A.chg,lD,e[:6],e[6:9]) for e in ens): Ks.update(dict.fromkeys(posted(A,chain[i])))
    tb=table(Ks); out={}
    for i,(_,ens,lD) in enumerate(clear):
        own=any(chk(A.chg,lD,e[:6],e[6:9]) for e in ens)
        if own or any(e[:6] in tb for e in ens): out.update(credits(A,row(i),tb,own))
    return out
R=random.Random(11); rb=lambda n:R.randbytes(n)
def fund(A): return (A.inner(rb(32)),R.randrange(10**6,10**12),rb(32),rb(32))
def plan(A,nin,pays,nown,idv=0,tailw=0,texts=True,post=None,shuffle=True):
    acts=[dict(k='spend',note=fund(A),tag=rb(6)) for t in range(nin)]
    for st,i,m in pays: acts.append(dict(k='pay',st=st,i=i,m=m,v=R.randrange(1,10**9),x=0,text=b''))
    for t in range(nown): acts.append(dict(k='own',tag=rb(6),v=R.choice([0,R.randrange(1,10**9)]),x=0,text=b''))
    if shuffle: R.shuffle(acts)
    n=len(acts);c=(n+3)//4;f=sum(1 for p in pays if p[2]==0); base=2+16*(n+(idv!=0))+1620*f
    words=(base+(len(post) if post else 0)+31)//32+tailw; L=(words*32-base)//c
    for j in range(c):
        o=[a for a in acts[4*j:4*j+4] if a['k']!='spend']
        if post is not None: [a for a in o if a['k']=='own'][0].update(x=1,text=post,v=0,tag=F(A.chg,22,5,R.randrange(4),n=6))
        elif texts and o:
            s=R.sample(o,R.randrange(len(o)+1))
            for a in s: a['x']=1 if len(s)==1 else 2; l=L if len(s)==1 else L//4; a['text']=bytes(R.randrange(1,256) for _ in range(R.randrange(l+1)))
    for a in acts:
        a['theta']=rb(32)
        if a['k']!='spend': a['psi']=rb(32)
    return dict(acts=acts,id=idv,idtag=rb(6),words=words,w=R.randrange(40000,10**11),feemax=40000,rho=rb(32),zeta=[rb(32) for _ in range(c)],sigma=[R.randrange(2**64) for _ in range(c)],emax=7)
def mine(A,q,fee=10000):
    ef=press(A,q); return form(A,q,ef,6,fee) if ef else None
def idx(q,k): return [p for p,a in enumerate(q['acts']) if a['k']==k]
def paycm(b,q): return b['pairs'][idx(q,'pay')[0]][0]
def setm(b,o,x): b=dict(b); m=bytearray(b['memo']); m[o:o+len(x)]=x; b['memo']=bytes(m); return b
