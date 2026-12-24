# chain.py: forms, validator rule, pruned node, unpruned twin, ideal, row and real payment proofs
from relation import *
FCAP=8000; SUB=1000; TK={}      # issuance, a transparent coin of the miner; transparent keys (ideal signatures: owner -> secret)
tsig=lambda sk,m:G('tp','tsig',sk,m); oid=lambda m,i:b'\1'+G('tp','out',m,i)[:31]
trb=lambda r:bytes([len(r[0])])+b''.join(r[0])+bytes([len(r[1])])+b''.join(o+le(v) for o,v in r[1])
flags=lambda f:(f['exp'] is not None)|(f['tr'] is not None)<<1
sv=lambda v:v.to_bytes(8,'little',signed=True)
def txid(f):
    t=trb(f['tr']) if f['tr'] and on('mtr') else b''; d=PID+b'\0'+le(f['br'],4)+bytes([2,flags(f)])+sv(f['vbal'])+le(f['exp'] or 0,4)+le(len(t),2)+t+f['cm1']+le(len(f['memo']),2)+(f['memo'] if on('mmemo') else b'')+(f['a'] if on('ma') else b'')
    return hl('tx',d,len(d))[:32]
idw=lambda f:f['tr'][0][0] if f['tr'] and f['tr'][0] else bytes(32)
def ser(f):
    t=trb(f['tr'])+b''.join(f['ts']) if f['tr'] else b''
    return bytes([2,flags(f)])+sv(f['vbal'])+le(f['br'],4)+le(len(f['memo']),2)+le(f['l'],4)+le(f['fee'])+(le(f['exp'],4) if f['exp'] is not None else b'')+(le(len(t),2)+t if f['tr'] else b'')+f['cm1']+f['a']+f['memo']+f['cm0']+b''.join(f['nf'][0]+f['nf'][1])
def parse(b):
    try:
        n,fl,vb,br,ml,l,fee=struct.unpack_from('<BBqIHIQ',b); o=28; f=dict(vbal=vb,br=br,l=l,fee=fee,exp=None,tr=None,ts=[]); assert n==2 and ml==EL+7 and (len(b)<=FCAP or not on('fcap'))
        if fl&1: f['exp']=num(b[o:o+4]); o+=4
        if fl&2:
            t=b[o+2:o+2+num(b[o:o+2])]; o+=2+len(t); a=t[0]; c=t[1+32*a]; q=2+32*a
            f['tr']=(cut(t,1,*[32]*a),[(t[k:k+32],num(t[k+32:k+40])) for k in range(q,q+40*c,40)]); f['ts']=cut(t,q+40*c,*[32]*a)
        f['cm1'],f['a'],f['memo'],f['cm0']=cut(b,o,OM,32,ml,OM); o+=2*OM+32+ml; f['p']=p=pb(l) if on('pown') else (len(b)-o)//64-1
        f['nf']=[cut(b,o,32,32),cut(b,o+64,32,32) if p else []]; assert len(b)==o+64+64*p and ser(f)==b; return f
    except (AssertionError,IndexError,struct.error): return None
class Ideal:      # a stub is a token for (statement, ports, witness); relation.py decides
    params=build=kb=b'ideal'; db={}; memo={}
    def prove(s,stm,wit,ck,po=None,x={},forcing=0):
        po=po or pport(ports(ustm(stm),uwit(wit),x)); st=G('ch',stm,po,wit,ck,n=SB); s.db[st]=(stm if on('bind') else 0,po,wit,x); return st,po
    def check(s,stm,st,body):
        k=(G('ch',stm,st,body),frozenset(OFF))
        if k not in s.memo: r=s.db.get(st); u=ustm(stm); s.memo[k]=bool(r) and r[:2]==(stm if on('bind') else 0,body) and not rel(u,uwit(r[2]),uport(body),x=r[3])+tie(u,uport(body),r[3])
        return s.memo[k]
class Rows(Ideal):      # the bit rows decide; dis counts disagreements with relation.py (strict)
    def __init__(s,path): s.L=C.CDLL(path); s.L.rw_init(Gr('mx',PID+b'\0',128)); s.o=C.create_string_buffer(1024); s.n=s.dis=s.wn=s.wbad=0
    def word(s,stm,po,w):      # true rows: the cells of entry 16, strips 0-15, hold the word, and a flip of one of its bits is refused
        o=w['ke'] if RT==1 else w['th']+b''.join(i['nk']+i['rcm'] for i in w['in'])+b''.join(x[208:] for x in w['ow']); p=C.c_void_p.in_dll(s.L,'RW').value; c=[(C.c_uint64*16).from_address(p+13312*((k//64*4+(k>>4&2))*32+k%32)+12800) for k in range(len(o)//2)]
        b=sum((x>>16&1)<<16*k+a for k,y in enumerate(c) for a,x in enumerate(y))!=num(o)
        for _ in range(2): k=s.wn*37%(8*len(o)); s.wn+=1; c[k//16][k%16]^=65536; b|=s.L._Z3chkPK3StmPK5PortsPSt6vectorIiSaIiEE(stm,po,None)!=1; c[k//16][k%16]^=65536
        s.wbad+=b
    def check(s,stm,st,body):
        k=G('ch',stm,st,body); r=s.db.get(st)
        if k not in s.memo and r and r[:2]==(stm,body): u=ustm(stm); a=s.L.rw_run(stm,r[2],body,0,s.o)==0; a and RT+KR>1 and s.word(stm,body,uwit(r[2])); s.n+=1; s.dis+=a!=(not rel(u,uwit(r[2]),uport(body),True)); s.memo[k]=a and not tie(u,uport(body))
        return s.memo.get(k,False)
class Real:
    def __init__(s,path):
        s.L=L=C.CDLL(path); L.pay_init(PID+b'\0'); z=(C.c_uint64*8)(); L.pay_sizes(z); assert list(z[:2])==[SH+64*KS,WH+2*IN],list(z); s.n=z[2]; b=C.create_string_buffer(32); L.pay_params(b); s.params=b.raw; L.pay_build(b); s.build=b.raw; s.kb=open(os.path.dirname(path)+'/src.id','rb').read(32) if hasattr(L,'pay_del') else b.raw; s.memo={}; s.np=0
    def prove(s,stm,wit,ck,po=None,x={},forcing=0):
        st=C.create_string_buffer(SB+64); b=C.create_string_buffer(s.n+64); hk=C.CFUNCTYPE(None,C.c_int,C.c_void_p)(lambda i,p:s.hook(i,p,po))
        if hasattr(s.L,'pay_del'): C.c_void_p.in_dll(s.L,'pay_hook').value=C.cast(hk,C.c_void_p).value if po or s.flip else None      # test builds only
        s.own(stm); r=s.L.pay_prove(stm,wit,ck,st,b,forcing); s.np+=1; return (st.raw[:SB],b.raw[:s.n]) if forcing or not r else (None,None)
    flip=None; eq=[0,0]
    def own(s,stm):      # release builds make the statement themselves; it must equal mkstm's
        if hasattr(s.L,'pay_del'): return
        b,rt,R=FORM[stm[208:240]]; o=C.create_string_buffer(len(stm)); r=s.L.pay_stm(o,PID,b,C.c_size_t(len(b)),rt,b''.join(R)+Z,len(R),E,LAG,LA); s.eq[bool(r) or o.raw!=stm]+=1
    def hook(s,i,p,po):
        if po and i==0: C.memmove(p+32,po,len(po))
        if s.flip and i==s.flip[0]: C.c_uint8.from_address(p+s.flip[1]).value^=s.flip[2]
    def code(s,stm,st,body): s.own(stm); return s.L.pay_check(stm,st+Z,body+Z)
    def check(s,stm,st,body):
        k=G('ch',stm,st,body)
        if k not in s.memo: s.memo[k]=len(st)==SB and len(body)==s.n and s.code(stm,st,body)==0
        return s.memo[k]
class Whole:      # blocks carry lists of n bodies whole; st names records and bodies
    n=16; close=lambda s,l:[[x[3] for x in l[i:i+s.n]] for i in range(0,len(l),s.n)]
    def verify(s,l,z):
        if list(map(len,z))==cuts(len(l)) and all(PF[0].check(x,st,b) for (x,_,st),b in zip(l,sum(z,[]))): return [G('bd',*sum(l[i*s.n:i*s.n+s.n],()),*p) for i,p in enumerate(z)]
    dig=lambda s,z:G('bd',*map(len,z),*sum(z,[]))
import sys; sys.path.append(os.path.dirname(os.path.abspath(__file__))+'/../../../../shared/keccak-block-proof'); import block_proof; BP=block_proof.load()      # with BLOCK set, a block carries block proofs in place of the bodies
class Proved(Whole):      # one block proof for each list of n; st is its state after the last round
    close=lambda s,l:[BP.prove(l[i:i+s.n]) if all(x[2] for x in l) else b'' for i in range(0,len(l),s.n)]
    def verify(s,l,z):
        st=[BP.verify(l[i*s.n:i*s.n+s.n],p) for i,p in enumerate(z)] if len(z)==len(cuts(len(l))) and all(len(x[2])==SB for x in l) else [None]
        if all(st): return st
    dig=lambda s,z:G('bd',*map(len,z),*z)
cuts=lambda n:[min(PF[1].n,n-i) for i in range(0,n,PF[1].n)]
P0=PID+b'\0'; Z0=Gp(0,bytes(32),P0)
def zblk(w,l,st,fs):      # pins: the word after block l
    for j,d in enumerate(st): w=Gp(1|l<<4|j<<34,w,d)
    return Gl(b'pq-chain-G-block',u32(l,len(st),len(fs))+w+u32(*cuts(len(fs)))+b''.join(le(len(b),4)+b for b in fs))
def zlv(w,g,lv,y):      # key: chain over leaves
    for c in lv: w=Gp(2|g<<4,w,leaf(c,y)); g+=1
    return w,g
zfl=lambda w,f,nm:Gl(b'pq-chain-G-files',u32(f,len(nm))+w+b''.join(sorted(nm,key=num))); ztop=lambda lw,g,fw,e:Gp(3,lw,fw+u64(g,e))
PF=[Real(os.environ['PAY']) if os.environ.get('PAY') else Rows(os.environ['ROWS']) if os.environ.get('ROWS') else Ideal(),Proved() if BP else Whole()]
ty=lambda br,tm=(E,LAG,LA):Gr('id',PID+b'\0'+u32(br,2,KS,*tm)+PF[0].params)
FORM={}
def core(b,f):      # the version: the form without its transparent signatures
    o=30+4*(f['exp'] is not None)+len(trb(f['tr'])) if f['tr'] else 0; return b[:o]+b[o+32*len(f['ts']):]
def mkstm(b,f,rt,R,zd): zd=zd if on('zid') else bytes(32); nx=Gr('nx',core(b,f)+rt+zd); FORM[nx]=b,rt+zd,R; return pstm(dict(e=ix(f['l']),p=f['p'],l=f['l'],fee=f['fee'],vbal=f['vbal'],m=txid(f),a=f['a'],idw=idw(f),id=ty(f['br']),nx=nx,nr=Gr('nr',b''.join(R)),nf=f['nf'],cm=[f['cm0'],f['cm1']],rt=rt,zid=zd,R=R))
def native(s,fs):      # all tests but proofs, for block s.t; returns (statements, leaves, names, spent, made, outflow) or the test that fails
    t=s.t; y=t//E; X_,lv,nm,sp,mk,out=[],[],[],{},{},0
    if 2*len(fs)>RM[0] and on('room') or y>=1023 or sum(map(len,fs))+SB*len(fs)>WT[0] and on('wt'): return 'room'
    for b in fs:
        f=parse(b)
        if not f: return 'parse'
        l=f['l']; e=ix(l); m=txid(f); rt=s.root(l) if l<=t else None
        if rt is None or t>=l+LA and on('life'): return 'anchor'
        if e>KS: return 'type'
        if f['br']!=BRANCH and on('branch'): return 'branch'
        if f['exp'] is not None and t>f['exp'] and on('exp'): return 'exp'
        if not on('fee0')<=f['fee']<LIM or abs(f['vbal'])>=LIM: return 'range'
        v=f['vbal']
        for i,(q,g) in enumerate(zip(f['tr'][0],f['ts']) if f['tr'] else ()):
            if q in sp and on('once'): return 'tr'
            c=mk.get(q) or s.coin(q)
            if not c or c[0] not in TK and on('town') or g!=tsig(TK.get(c[0],b''),m) and on('tsig'): return 'tr'
            sp[q]=c; v+=c[1]
        for i,c in enumerate(f['tr'][1] if f['tr'] else ()): mk[oid(m,i)]=c; v-=c[1]
        if v and on('trbal'): return 'tr'
        for i in(0,1):
            for d in range(1+f['p']):
                if on('test%d'%d) and (s.has(e+d,f['nf'][d][i]) or e+d==y and f['nf'][d][i] in nm and on('inblk')): return 'name'
            nm.append(f['nf'][min(y-e,f['p']) if on('file') else 0][i])
        lv+=[f['cm0'],f['cm1']]; out+=f['vbal']+f['fee']; X_.append(mkstm(b,f,rt,s.roots(e),s.zid(l)))
    return X_,lv,nm,sp,mk,out
RM=[ROOM]; WT=[1<<24]; rts=lambda s:G('hr',s.t,s.root(s.t),*s.roots(s.t//E))      # the state the block extends: height, note root, all file roots
head=lambda B:G('hd',B['prev'],B['rt'],B['zid'],B['to'],len(B['f']),*B['f'],*B['s'],PF[1].dig(B['z']))
def valid(s,B):
    r=native(s,B['f']) if B['prev']==s.hd and (B['rt']==rts(s) or not on('hrt')) and (B['zid']==s.zid(s.t) or not on('hz')) and (len(B['z'])<=NPF or not on('np8')) and len(B['z'])<=len(B['f'])==len(B['s']) and (type(B['to']) is bytes and len(B['to']) in(0,32) or not on('hto')) and (B['h']==head(B) or not on('hdr')) else 'head'
    if B['to'] and type(r) is not str:
        r[4][oid(s.hd,256)]=B['to'],SUB
        if B['f']: r[4][oid(s.hd,257)]=B['to'],sum(parse(b)['fee'] for b in B['f'])
    if type(r) is str: return r
    st=PF[1].verify(list(zip(r[0],B['f'],B['s'])),B['z']); return r+(st,) if type(st) is list and len(st)==len(B['z']) else 'proof'
def block(s,rs,to=b''):      # closer: rs = releases (form, stub, body, stm)
    B=dict(prev=s.hd,rt=rts(s),zid=s.zid(s.t),to=to,f=[r[0] for r in rs],s=[r[1] for r in rs],z=[] if type(native(s,[r[0] for r in rs])) is str else PF[1].close([(r[3],)+r[:3] for r in rs])); B['h']=head(B); return B
class Full:      # a function of the block list; keeps all
    def __init__(s,p=None,B=None,r=([],[],[],{},{},0)):
        s.B=B; s.path=(p.path if p else [])+[s]; s.t=len(s.path)-1; s.hd=B['h'] if B else bytes(32); s.lv,s.nm=r[1],set(r[2]); s.pool=(p.pool if p else 0)-r[5]; s.c={}; s.x=r[0]; s.st=r[6:]
        s.z=(zlv(*p.z,r[1],p.t//E) if p else (P0,0)) if RT==1 else zblk(p.z,p.t,r[6],B['f']) if p else Z0
        s.ut={k:v for k,v in {**(p.ut if p else {}),**r[4]}.items() if k not in r[3] or not on('once')}
    def add(s,B): r=valid(s,B); return r if type(r) is str else Full(s,B,r)
    def memo(s,k,f):
        if k not in s.c: s.c[k]=f()
        return s.c[k]
    def span(s,f): return s.path[f*E+1:f*E+E+1]
    def era(s,b): n=s.path[min(s.t,b*E+E)]; return n.memo(('e',b),lambda:levels('nd',[leaf(c,b) for x in n.span(b) for c in x.lv],EN,DN))
    def top(s): return s.memo('t',lambda:levels('nd',[(s.era(b)[-1] or [EN[DN]])[0] for b in range(s.t//E+1)],EN,DT,DN))
    def root(s,l): return s.path[l].top()[-1][0]
    def file(s,f): n=s.path[f*E+E]; return n.memo('f',lambda:File([v for x in n.span(f) for v in x.nm]))
    def roots(s,e): return [s.file(f).root for f in range(e)]
    def fw(s,e): n=s.path[e*E]; return n.memo('w',lambda:zfl(n.fw(e-1),e-1,{v for x in n.span(e-1) for v in x.nm}) if e else P0)
    def zid(s,l): return ztop(*s.path[l].z,s.fw(ix(l)),ix(l)) if RT==1 else s.path[l].z
    def has(s,f,v): return any(v in x.nm for x in s.span(f))
    def coin(s,q): return s.ut.get(q)
    def mpath(s,b,i): return b<<DN|i,sibs(s.era(b),EN,i)+sibs(s.top(),EN,b,DN)
class Front:
    def __init__(s,n,h0): s.n,s.h0,s.c,s.v=n,h0,0,[None]*n
    def copy(s): o=Front(s.n,s.h0); o.c,o.v=s.c,s.v[:]; return o
    def add(s,x):
        k=0
        while s.c>>k&1: x=h('nd',s.v[k],x,s.h0+k+1); k+=1
        s.v[k]=x; s.c+=1
    def root(s,x=None):
        x=x or EN[s.h0]
        for k in range(s.n): x=h('nd',s.v[k],x,s.h0+k+1) if s.c>>k&1 else h('nd',x,EN[s.h0+k],s.h0+k+1)
        return x
class Pruned:      # holds two frontiers, LA + d anchors, the name sets still read, roots, d blocks of undo data
    def __init__(s,d): s.d,s.t,s.hi,s.hd,s.a,s.b,s.rt,s.F,s.R,s.ut,s.pool,s.un,s.peak=d,0,0,bytes(32),Front(DN,0),Front(DT,DN),{0:EN[-1]},{},[],{},0,[],0; s.lw,s.fw,s.z=(P0,0),[P0],{0:ztop(P0,0,P0,0) if RT==1 else Z0}
    root=lambda s,l:s.rt.get(l); zid=lambda s,l:s.z[l]; roots=lambda s,e:s.R[:e]; has=lambda s,f,v:v in s.F.get(f,()); coin=lambda s,q:s.ut.get(q)
    def add(s,B):
        r=valid(s,B)
        if type(r) is str: return r
        y=s.t//E; s.un=s.un[-s.d+1:]+[(s.hd,s.a.copy(),s.b.copy(),r,s.lw)]; s.F.setdefault(y,set()).update(r[2]); s.ut.update(r[4])
        for q in r[3]: s.ut.pop(q,0) if on('once') else 0
        for c in r[1]: s.a.add(leaf(c,y))
        s.t+=1; s.hd=B['h']; s.pool-=r[5]; s.hi=max(s.hi,s.t)
        if s.t%E==0: s.R.append(File(s.F[y]).root); s.fw.append(RT==1 and zfl(s.fw[-1],y,s.F[y])); s.b.add(s.a.root()); s.a=Front(DN,0)
        s.rt[s.t]=s.b.root(s.a.root())
        if RT==1: s.lw=zlv(*s.lw,r[1],y); s.z[s.t]=ztop(*s.lw,s.fw[ix(s.t)],ix(s.t))
        else: s.z[s.t]=zblk(s.z[s.t-1],s.t-1,r[6],B['f'])
        for l in [l for l in s.rt if l<=s.hi-s.d-LA and on('life')]: del s.rt[l],s.z[l]
        for f in [f for f in s.F if s.hi-s.d>=(f+1)*E+LAG+LA-1-(not on('hold'))]: del s.F[f]
        s.peak=max(s.peak,len(s.F)); return s
    def undo(s):
        assert s.t>s.hi-s.d; s.hd,s.a,s.b,r,s.lw=s.un.pop(); del s.rt[s.t],s.z[s.t]
        if s.t%E==0: s.R.pop(); s.fw.pop()
        s.t-=1; s.F[s.t//E]-=set(r[2]); s.pool+=r[5]; s.ut.update(r[3])
        for q in r[4]: s.ut.pop(q,0)
