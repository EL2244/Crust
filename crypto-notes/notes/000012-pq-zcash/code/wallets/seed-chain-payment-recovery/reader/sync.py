# Server and Sync on bytes.  Node = wallet.Chain + ix + files; Server: override methods to lie; boxes Ideal (the server sees places: any predicate) and Real (two-level private read)
import sys,os,time,random,copy,bisect,zlib,ctypes as C
unz=zlib.decompress
_h=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[_h+'/../writer',_h+'/../../../shared/private-read']
import wallet as d
from wallet import H,N,I,B,Z,P,nf,ep,pb,path,lg
L=C.CDLL(_h+'/libreader.so'); V,I8,S=C.c_void_p,C.c_long,C.create_string_buffer; RW=1638; HDR=1500
for f in 'unit_build enc trials gen_block file_build rows_check rice40 blob_ok listed rows1 open_unit relist'.split(): getattr(L,f).restype=I8
L.st_new.restype=V
class Cut(C.Structure): _fields_=[('D',C.c_uint32),('lgc',C.c_uint8),('ty',C.c_uint8),('lng',C.c_uint8),('p',C.c_uint8),('W',C.c_uint64),('n',C.c_uint64),('d',C.c_uint64),('o',C.c_uint64),('bd',C.c_uint32),('r',C.c_uint32)]
class Q: depth=3; pad=4; cut=64; notes=16; maxnotes=128; deep=100; npass=64; clear=80000; small=160; rclear=950000; scalar=0; share=0; proof=59792; openmax=5000000
COIN=random.Random(0)   # test coins, seeded so that runs repeat
def setup(**k): d.setup(**k); COIN.seed(0); L.h_init(P.chain,C.c_uint64(1)); L.set_par(C.c_uint64(11|32<<8|P.lgL<<16|2<<24),C.c_uint64(P.v0)); L.set_ledger(P.ledger); C.c_int.in_dll(L,'NOX').value=P.ledger==1; C.c_int.in_dll(L,'SP').value=8192; PT[:]=[[L.parts(t,l) for l in range(11)] for t in(0,1)]
TRUE=set()   # ledger I: ideal proof = the true tuples made so far; also the public digests of an honest second server
# a stand-in for the reader's tuple, with the product of list-proof/; the oracle G that draws chi is BLAKE3 under tag 48
def tup(roots,phi,ls,c,n): chi=H(48,roots,phi,dig(ls)); chi+=H(48,chi,N(1))[:16]; o=S(32); L.prod(c,n,chi,o); return H(49,roots,phi,chi,o.raw,N(n,bytes(memoryview(c).cast('B')[5:48*n:48]).count(1)))
L.set_hm(C.c_uint64(COIN.getrandbits(64))); MINED=set()   # ideal work: headers that some Node made
PT=[]; TM=(C.c_double*7)(); SZ=(C.c_uint32*22)()
def dig(x): o=S(32); L.pubd(x,I8(len(x)),o); return o.raw
def ixd(l,pd): o=S(32); L.ixd(l,I8(len(l)),pd,o); return o.raw
def flagst(prev,k):   # state after units k - len(prev) .. k - 1
    st=V(L.st_new())
    for i,(c,n) in enumerate(prev): L.st_add(st,k-len(prev)+i,c,n,S(n+1))
    return st
def build(st,blob,k,pub,nc,cap=None,rows=1,trees=1,rec=None):
    l=S(40*nc+64); ol=(I8*3)(); hd,rt,up=S(256),S(256),S(24000); c=(Cut*(nc+1))(); cap=cap or 5*nc+1; own=rec is None and rows; rec=S(cap*RW) if own else rec
    z=L.unit_build(st,blob,k,dig(pub),l,ol,hd if P.ledger==2 else None,rt,up,rec if rows else None,I8(cap),c,TM,SZ)
    if P.ledger==1:
        z=L.rows1(blob,c,ol[2],hd,rt,up,C.byref(ol,8),rec if rows else None,I8(cap),SZ)
        if trees: TRUE.add(tup(rt.raw,hd[:32],l[:ol[0]],c,ol[2]))
    assert z>=0; zf=I8(); L.fat_copy(c,ol[2],None,None,C.byref(zf))
    u=dict(list=l[:ol[0]],pub=pub,up=up[:ol[1]],heads=hd.raw,roots=rt.raw,c=c,n=ol[2],z=dict(A=z,F=zf.value))
    if own: u['A']=rec[:z*RW]; f=S(zf.value*RW+1); L.fat_copy(c,ol[2],rec,f,C.byref(zf)); u['F']=f[:zf.value*RW]
    return u
router_width=lambda nr:min(-(-nr//2048),RW//5)   # 40-bit entries in a row of the router; a row fits one record
def router_rows(rt,nr,m): return b''.join(rt[i:min(i+5*m,5*nr)].ljust(5*m,b'\xff').ljust(RW,b'\0') for i in range(0,5*m*max(2048,-(-nr//m)),5*m))
def mkfile(z,s,prev,f,srt=0):   # z: buffer, word 0 free, s words, 40 words of room
    nr=s//24+1; rows,rt,cap,c=S(nr*RW),S(5*nr+8),S(8192),S(32); L.file_build(z,I8(s),srt,prev,f,rows,rt,cap,c); m=router_width(nr)
    return dict(s=s,nr=nr,H=rows,rt=rt,cap=cap[:32*((s//3>>2*L.caplev(C.c_uint64(s)))+1)],c=c.raw,m=m)
pubs=lambda bl:b''.join(B(i,1)+B(o[3],8)+B(o[1],12)+o[2]+o[4] for i,b in enumerate(bl) for o in b['outs'])   # block, v, index, policy word, mu
class Node(d.Chain):
    def fork(s,n): t=d.Chain.fork(s,n); t.__class__=s.__class__; return t
    @staticmethod
    def ix(s,k):
        bl=s.bl[8*k:8*k+8]; blob=b''.join(B(len(b['bodies']),4)+b''.join(B(len(x),4)+(y.pin if y.x else Z)+x for y in b['bodies'] for x in [y.bytes()])+B(len(b['R']),4)+b''.join(b['R'])+B(len(b['R'])-bool(b['bodies']),4) for b in bl)+bytes(64)
        st=flagst([(x['c'],x['n']) for x in map(s.unit,range(max(k-15,0),k))],k); u=bl[7]['u']=build(st,blob,k,pubs(bl),sum(len(y.A) for b in bl for y in b['bodies'])); L.st_free(st); u['blob']=blob
        assert P.ledger==1 or u['heads']==b''.join(b['head'] for b in bl); return ixd(u['list'],dig(u['pub']))
    def unit(s,k): return s.bl[8*k+7]['u']
    def add(s,*a,work=1,**k):
        r=d.Chain.add(s,*a,**k); h=len(s.bl); b=s.bl[-1]; P.ledger==2 or h%8 or s.ix(s,h//8-1); assert h%8 or b['u']['roots']==b''.join(s.full[0][-8:])
        b['work']=work+(s.bl[-2]['work'] if h>1 else 0); b['hdr']=(H(62,s.bl[-2]['hdr']) if h>1 else Z)+s.anchor(h)+b['head']+N(b['work'])+dig(pubs([b])); MINED.add(b['hdr']); h%8 or TRUE.add(b['hdr']+dig(b['u']['pub'])); return r
    def file(s,f):
        b=s.bl[(f+1<<P.lgE)-1]
        if 'f' not in b: w=[p[f-y.e] for x in s.bl[f<<P.lgE:f+1<<P.lgE] for y in x['bodies'] for p in y.pairs if 0<=f-y.e<2]; b['f']=mkfile(S(Z+b''.join(w)+bytes(1400)),len(w),s.rec(f-1),f)
        return b['f']
    def rec(s,f): return s.file(f)['c'] if f>=0 else Z
    def anc(s,n): return ep(n),s.rt(n),s.rec(ep(n)-1),H(19,N(n),Z)
    def hdrs(s,a,b): return [x['hdr'] for x in s.bl[a:b]]
    def front(s,a): return [s.full[v][(a>>v)-1] if a>>v&1 else Z for v in range(32)]
    def __len__(s): return len(s.bl)
GT={}
class Server:   # true server; tip may be held back
    def __init__(s,node,tip=None): s.n=node; s.tip=len(node) if tip is None else tip; s._t={}; s.sec=0
    def headers(s,a): return s.n.hdrs(min(a,s.tip-1),s.tip)
    def parents(s,x,k): i=s.n.hdrs(0,s.tip).index(x); return s.n.hdrs(max(i-k,0),i)
    def off(s,k): return {t:sum(s.n.unit(j)['z'][t] for j in range(k>>P.lgE-3<<P.lgE-3,k)) for t in 'FA'}
    def start(s,a): return s.n.front(a),b''.join(s.n.anc(a)[2:])
    def feed(s,k): u=s.n.unit(k); return u['up'],b''.join(s.n.anc(8*k+8)[2:]),u['list'],dig(u['pub'])+u['heads'][:32]*(P.ledger==1)   # ledger I: list None = no proof
    def opening(s,k): b=s.bodies(k); o=S(len(b)*5//4+999); return o[:L.open_unit(b,o,S(256))]
    def public(s,k): return s.n.unit(k)['pub']
    def table(s,t):   # (bytes, width)
        if t not in s._t:
            if t[0] in 'FA': u=1<<P.lgE-3; s._t[t]=b''.join(s.n.unit(k)[t[0]] for k in range(t[1]*u,min(t[1]*u+u,s.tip//8))),RW
            else: f=s.n.file(t[1]); s._t[t]=(f['H'].raw,RW) if t[0]=='H' else (router_rows(f['rt'].raw,f['nr'],f['m']),RW)
        return s._t[t]
    def ask(s,t,pl): x,w=s.table(t); return [x[p*w:p*w+w].ljust(w,b'\0') for p in pl]          # Ideal box; None = deny
    def clear(s,t,lo,hi): return s.table(t)[0][lo*RW:hi*RW]
    def bodies(s,k): return s.n.unit(k)['blob']
    def finfo(s,f): x=s.n.file(f); return x['s'],x['cap'],s.n.rec(f-1)
    def router(s,f,whole): x=s.n.file(f); r=x['rt'][:5*x['nr']]; return r if whole else b''.join(r[i:i+5] for i in range(0,len(r),5*x['m']))
    def real(s,t):   # tables, built on first use
        x,w=s.table(t); k=t[0],dig(x)
        if k not in GT:
            if len(GT)>9: g=GT.pop(next(iter(GT))); rd.L.gt_free(V(g.t),len(g.salts))
            g=rd.Get(2048,'FAHR'.index(t[0])); g.put(0,x or bytes(RW),[rd.H(B(i,4)) for i in range(-(-max(len(x)//RW,1)//2048))])
            GT[k]=g
        return GT[k]
    def answer(s,t,up): t0=time.time(); r=s.real(t).answer(up); s.sec+=time.time()-t0; s.last=t,up; return r
class Ideal:
    def read(s,srv,t,pl,z): return srv.ask(t,pl),0,0
class Real:
    prev=[]
    def __init__(s,th=1): global rd; import private_read as rd; rd.L.gt_threads(th)
    def read(s,srv,t,pl,z):
        # a secret a slot; Q.share: slot i of the first A trip reuses that of the F trip before it (another matrix; 40,960 key bytes are not sent again); the coins then bind cache, pass, offsets and A's height
        R,sa,sh=srv.real(t).offer
        if R*len(sa)<s.end: raise Void('offer')
        id='FAHR'.index(t[0]); n,dn=rd.L.gt_up(R,len(sa)),rd.L.gt_down(); ra=Q.share and id==0 and srv.real(('A',t[1])).offer[0]; sd=[rd.H(z,repr((t,pl,i,R,sa,ra)).encode()) for i in range(len(pl))]; pv=[x for x in s.prev[:len(pl)] if id==1 and x[2]==R]; sd[:len(pv)]=[x[0] for x in pv]; u=[S(n) for _ in pl]
        for x,p,k in zip(u,pl,sd): rd.L.gt_query(rd.PAR,R,len(sa),id,p%(R*len(sa)),k,x)
        assert all(x[1]==y[n-40960:n] for x,y in zip(pv,u)); s.prev=[(k,x[n-40960:n],ra) for k,x in zip(sd,u)]*(id==0); a=rd.fit(srv.answer(t,b''.join(x.raw for x in u)) or b'',dn*len(pl)); o=[S(RW) for _ in pl]
        for i,(p,k) in enumerate(zip(pl,sd)): p%=R*len(sa); rd.L.gt_decode(rd.PAR,R,id,p,sa[p//R],k,sh,a[i*dn:i*dn+dn],o[i])
        return [x.raw for x in o],n*len(pl)-40960*len(pv),len(a)+len(sh)+len(sa)
class Void(Exception): pass
class Alarm(Exception): pass
cls=lambda k,p:p<<max(0,(max(k,1)-1)//p).bit_length()
capok=lambda y,p,f,c:0<=y[0]<2**28 and len(p)==len(c)==32 and L.cap_check(I8(y[0]),y[1].ljust(8192,b'\0'),p,f,c)
k40=lambda w:I(w[27:32])
def blank(birth): return dict(birth=birth//8*8,a=None,work=0,hh={},ends={},roots=[],keys={},rows={},ev={},outs={},held={},mark=None,fr={},park=set(),tip=0)
class Reader:
    def __init__(s,accts,box=None,extra=b'',off=()): s.ac,s.box,s.extra,s.off=accts,box or Ideal(),extra,off; s.want=0
    def recs(s,c,hi=None,more=()):   # Accept, replayed on kept rows
        R=[d.Rec(a) for a in s.ac]; by={}
        for (h,bi,r),y in sorted(list(c['rows'].items())+list(more)): by.setdefault(h,{}).setdefault(bi,[]).append(d.View(d.Body.parse(unz(y[0])),r))
        for h in sorted(set(by)|set(c['outs'])):
            if hi is None or h<hi:
                for x in R: x.block(h,sorted(by.get(h,{}).items()),c['outs'].get(h,()))
        return R
    def unit(s,c,srv,k,hd,fr,st,test):
        up,op,ls,pd=srv.feed(k); s.dn['feed']+=len(up)+len(op)+len(ls or b'')+len(pd); t0=time.time(); c1=P.ledger==1; pd,phi=pd[:32].ljust(32),pd[32:64]; ix=c1 or ixd(ls or b'',pd); heads=b''.join(hd(h)[64:96] for h in range(8*k,8*k+8)); rt,of=S(256),(C.c_uint32*8)()
        if not (L.up_check1(up+bytes(40),I8(len(up)),rt,of) and hd(8*k+7)+pd in TRUE if c1 else L.up_check(up+bytes(8),I8(len(up)),heads,ix,rt,of) or 'index' in s.off): raise Void('index')
        for i in range(8): L.fr_push(fr,C.c_uint64(8*k+i),rt[32*i:32*i+32])
        o=S(32); L.fr_root(fr,C.c_uint64(8*k+8),o)
        if len(op)!=64 or H(17,N(ep(8*k+8)),o.raw,op)!=hd(8*k+7)[32:64]: raise Void('anchor')
        if ls is None:   # no proof: open the unit and build the list
            y=srv.opening(k); s.dn['open']+=len(y); s.tr.append(('open',k)); cap=len(y)//32+1100; cu=(Cut*cap)(); t2=time.time(); n=L.check_unit(y+bytes(400),I8(len(y)),rt,cu,cap)
            if n<0 or not c1 or s.dn['open']>Q.openmax: raise Void('open')
            y=S(40*n+64); n=L.relist(st,k,cu,n,y); ls=y[:max(n,0)]; st=phi=None; s.t['open']+=time.time()-t2
        cap=len(ls)//3+1; cu=(Cut*cap)(); w=(C.c_int*3)(); n=L.dec(ls+bytes(16),I8(len(ls)),k,cu,cap,w)
        if n<0: raise Void('code')
        if c1 and st:
            s.proved+=1; s.dn['proof']=Q.proof*-(-s.proved//512); t2=time.time()   # a proof covers up to 512 units
            if tup(rt.raw,phi,ls,cu,n) not in TRUE and 'index' not in s.off: raise Void('index')
            s.t['product']+=time.time()-t2
        t1=time.time(); fl=S(n+1); st and L.st_add(st,k,cu,n,fl)
        if st and test and fl[:n]!=bytes(memoryview(cu).cast('B')[6:48*n:48]) and 'flags' not in s.off: raise Void('flags')
        pa,pf=(C.c_uint32*(n+1))(),(C.c_uint32*(n+1))(); L.places(cu,n,pa,pf); s.t['feed']+=t1-t0; s.t['flags']+=time.time()-t1
        return dict(k=k,up=up+bytes(8),of=of,c=cu,n=n,w=w,pl=dict(A=pa,F=pf),rt=o.raw,op=op,roots=rt.raw,ix=ix,heads=heads,pd=pd,fr=fr.raw)
    def hits(s,U,use,keys):
        t0=time.time(); o=set(); h=(C.c_uint32*200000)()
        for u in U:
            m=L.trials(use,keys,len(keys)//32,1,u['c'],u['n'],u['w'][{29:0,33:1,31:2}[use]],h,I8(100000),Q.scalar); o|={(u['k'],h[2*i],h[2*i+1]) for i in range(m)}
        s.t[use]+=time.time()-t0; return o
    def read(s,srv,t,pl,end=0):   # end = records that the table must hold, by checked counts
        s.tr.append((t,len(pl))); o=sorted(range(len(pl)),key=lambda i:s.rnd()); s.box.end=end; t0=time.time(); q0=srv.sec; r,u,w=s.box.read(srv,t,[pl[i] for i in o],B(s.rnd(),32)); s.t['box']+=time.time()-t0-srv.sec+q0; s.upb[t[0]]+=u; s.dn[t[0]]+=w
        if r is None: raise Void('deny')
        x=[bytes(RW)]*len(pl)
        for i,y in zip(o,r): x[i]=y[:RW].ljust(RW,b'\0')
        return x
    def rnd(s): s.ctr+=1; return I(H(32,s.z,N(s.ctr)))
    def good(s,u,i,y):
        nf_=(C.c_uint32*5)(); ok=(L.row_check1 if P.ledger==1 else L.row_check)(y+bytes(160),u['up'],u['of'],C.byref(u['c'][i]),u['w'],1,OUT,nf_)
        if ok: b=OUT[:nf_[4]]; q=15+4+32*(b[2]>>1&1)+32*(b[2]>>2&1)+32*nf_[2]; return (8*u['k']+nf_[0],nf_[1],nf_[2]),(zlib.compress(b,1),y,b[q:q+32],u['up'][u['of'][nf_[0]]:u['of'][nf_[0]+1] if nf_[0]<7 else None])   # with the upper levels it was tested on
    def trip(s,c,srv,T,U,needs):   # needs: {(unit, rank): priority}
        U={u['k']:u for u in U}; t=T[0]; pt=lambda x:PT[U[x[0]]['c'][x[1]].ty][U[x[0]]['c'][x[1]].lgc]; hk=lambda x:(U[x[0]]['rt'],x[1]); q={}
        for x,p in needs.items():
            if hk(x) not in c['held']: q.setdefault((x[0],bytes(U[x[0]]['c'][x[1]])[:40] if 'class' not in s.off else x[1]),[p,[]])[1].append(x)
        q=[sorted(y[1]) for y in sorted(q.values())]; tot=sum(u['pl'][t][u['n']] for u in U.values()); want=sum(pt(x) for g in q for x in g); at=lambda x:U[x[0]]['off'][t]+U[x[0]]['pl'][t][x[1]]
        if not tot: s.want=0; s.tr.append((T,0)); return
        s.want=want+s.want*(t=='A'); big=want and s.want>Q.cut and s.want*Q.clear>sum(L.listed(u['c'],u['n']) for u in U.values())   # slots of the pass against listed bytes
        if big or tot<Q.small or 'A' in U[min(U)]:   # by checked counts: few rows in clear, or all bodies
            s.tr.append((T,'bodies' if big else 'clear')); t0=time.time(); ky={**c['keys'],**{k:(u['c'],u['n']) for k,u in U.items()}}
            for u in U.values():
                z=u['pl'][t][u['n']]; k=u['k']
                if big and 'A' not in u:
                    y=srv.bodies(k) or b''; s.dn['clear']+=len(y); nc=L.blob_ok(y,I8(len(y)))
                    if nc<0: raise Void('bodies')
                    st=flagst([ky[j] for j in range(k-15,k) if j in ky],k); v=build(st,y,k,u['pub'],nc,trees=0); L.st_free(st); u['A'],u['F']=v['A'],v['F']
                if t in u: y=u[t]
                else: y=srv.clear(T,u['off'][t],u['off'][t]+z); s.dn['clear']+=len(y or b'')
                if y is None or len(y)!=z*RW or L.rows_check(y+bytes(160),u['up'],u['of'],u['c'],u['n'],u['w'],t=='F'): raise Void('clear')
                for g in q:
                    for x in g:
                        if x[0]==u['k']: p=u['pl'][t][x[1]]; c['held'][hk(x)]=s.good(u,x[1],y[p*RW:(p+pt(x))*RW])
                s.write(c)
            s.t['rows']+=time.time()-t0; return s.write(c)
        ks=sorted(U); cum=[0]
        for k in ks: cum.append(cum[-1]+U[k]['n'])
        first=1
        while q or first:
            first=0; b=[]; z=0
            while q and (not b or z+sum(map(pt,q[0]))<=Q.cut): z+=sum(map(pt,q[0])); b+=q.pop(0)
            nn=len(b); sz=cls(z,Q.pad)
            for _ in range(60*sz):
                if z>=sz-(t=='F'): break
                r=s.rnd()%cum[-1]; j=bisect.bisect(cum,r)-1; x=(ks[j],r-cum[j])
                if (t=='A' or U[x[0]]['c'][x[1]].ty) and z+pt(x)<=sz and x not in b and (x not in needs and hk(x) not in c['held'] or _>50*sz and not b): b.append(x); z+=pt(x)
            pl=[at(x)+i for x in b for i in range(pt(x))] or [U[ks[0]]['off'][t]]; rep=[s.rnd()%len(pl) for _ in range(sz-len(pl))]; y=s.read(srv,T,pl+[pl[i] for i in rep],U[ks[0]]['off'][t]+tot); t0=time.time()   # padding records repeat a slot
            ok=all(y[i]==w for i,w in zip(rep,y[len(pl):])); p=0; new={}; As={v[1][2] for x,v in c['held'].items() if v[0][0]//8 in U}
            for j,x in enumerate(b):
                g=s.good(U[x[0]],x[1],b''.join(y[p:p+pt(x)])); p+=pt(x)
                if j<nn and g and (g[1][2] not in As or 'held' in s.off): As.add(g[1][2]); new[hk(x)]=g
                elif j<nn or not g and 'pads' not in s.off: ok=False
            s.t['rows']+=time.time()-t0
            if not ok: raise Alarm(T)
            c['held'].update(new); s.write(c)
    def used(s,v,ns): dt,_,_,n,o,_=d.cut(v); return any(p[0] in ns for p in v.pairs) or any(o==d.tag(31,a.chg,dt,n[0]<<8|n[1],v.A) for a in s.ac)
    def write(s,c): s.out={k:copy.copy(v) for k,v in c.items()}; s.out['fr']={k:dict(v) for k,v in c['fr'].items()}
    def sync(s,cache,srv,z=None):   # -> (cache, trace, 'ok' | 'void ..' | 'alarm ..')
        from collections import defaultdict as DD
        s.z,s.ctr,s.tr,s.dn,s.upb,s.t=z or COIN.randbytes(32),0,[],DD(int),DD(int),DD(float); s.proved=0; s.write(cache); c=s.out; s.write(c)
        try: s.run(c,srv); r='ok'
        except Void as e: r='void %s'%e
        except Alarm as e: r='alarm %s'%(e,)
        return s.out,s.tr,r
    def run(s,c,srv):
        a0=max(c['birth']-120,0); lo=None; en=c['ends']
        def chain(x):
            if not x or any(y not in MINED for y in x) or any(x[i+1][:32]!=H(62,x[i]) for i in range(len(x)-1)) or I(x[-1][96:128])<c['work']: raise Void('headers')
            return x
        kept={v['hdr']:e for e,v in en.items() if e}; g=None; k=8; hs=chain(srv.headers(max(en)-1)) if kept else []
        while kept:   # back by links to the first kept header; no lower height is named
            m=[i for i,x in enumerate(hs) if x in kept]
            if m: g=kept[hs[m[0]]]-1; hs=hs[m[0]:]; break
            if I(hs[0][96:128])<=min(I(x[96:128]) for x in kept): break
            x=srv.parents(hs[0],k); hs=chain(x and list(x)+hs); k*=2
        if g is None: g=max(a0-1,0); hs=chain(srv.headers(g))
        tip=g+len(hs)
        for e in sorted(en,reverse=True):   # highest kept end whose header stands on it, or its root (ledger II; on ledger I public outputs lie outside the root)
            if g<e<=tip and hs[e-1-g]!=en[e]['hdr']:
                op=srv.start(e)[1]
                if P.ledger==2 and len(op)==64 and H(17,N(ep(e)),en[e]['rt'],op)==hs[e-1-g][32:64]: en[e]=dict(en[e],op=op,hdr=hs[e-1-g]); lo=e if lo is None else lo
                elif lo is not None: del en[e]
            elif e<=tip: lo=e if lo is None else lo
        h0=a0 if lo is None else lo if all(k in c['keys'] for k in range(max(lo//8-15,a0//8),lo//8)) else max(lo-120,a0)
        if h0-1<g and g:
            x=chain(srv.headers(max(h0-1,0)))
            if x[g-max(h0-1,0):]!=hs: raise Void('headers')
            g,hs=max(h0-1,0),x
        hd=lambda h:hs[h-g]; s.dn['hdr']+=HDR*sum(c['hh'].get(g+i)!=x for i,x in enumerate(hs))
        c['hi']=max(c.get('hi',0),c['a'] or 0)   # depth counts from the highest cursor since files were last reset (cuts add up); needs deep <= lag
        if lo is None or c['hi']-lo>Q.deep: c.update(mark=None,fr={},park=set(),hi=0)
        a=c['birth'] if lo is None else lo
        if lo is None: c.update(ends={},roots=[],keys={},rows={},outs={},ev={})
        for k,f in (('ends',lambda x:x<=a),('keys',lambda x:8*x<a),('rows',lambda x:x[0]<a),('outs',lambda x:x<a),('ev',lambda x:8*x<a)): c[k]={x:y for x,y in c[k].items() if f(x)}
        c['roots']=c['roots'][:a-c['birth']]; c.update(work=I(hs[-1][96:128]),tip=tip,hh={tip-1-i:x for i,x in enumerate(hs[:-25:-1])}); top=(tip-Q.depth)//8*8
        if top<a and lo is None: raise Void('short')
        if lo is None or h0<lo:   # keys of the 15 units below a
            f,op=srv.start(h0); fr=S(b''.join(f)[:1024],1056); o=S(32); L.fr_root(fr,C.c_uint64(h0),o); st=V(L.st_new()); s.dn['feed']+=1100; s.tr.append(('keys',h0)); rt=o.raw
            if len(op)!=64 or h0 and H(17,N(ep(h0)),rt,op)!=hd(h0-1)[32:64]: raise Void('start')
            for k in range(h0//8,a//8): u=s.unit(c,srv,k,hd,fr,st,0); c['keys'][k]=u['c'],u['n']; rt,op=u['rt'],u['op']
            if lo is None: c['ends'][a]=dict(rt=rt,op=op,fr=fr.raw,hdr=hd(a-1) if a else Z); c['f0']=fr.raw
            elif rt!=c['ends'][a]['rt']: raise Void('start')
        else: t0=time.time(); st=flagst([c['keys'][k] for k in range(max(a//8-15,a0//8),a//8)],a//8); s.t['flags']+=time.time()-t0
        c['a']=a; s.write(c)
        try:
            while a<top:
                b=min(top,a+8*Q.npass,(a>>P.lgE)+1<<P.lgE); y=a>>P.lgE; s.tr.append((a,b)); fr=S(c['ends'][a]['fr'],1056); s.box.prev=[]; off=srv.off(a//8); off={t:off.get(t,0)%2**32 for t in 'FA'}; s.z=H(32,s.z,s.ac[0].vr,N(off['F'],off['A'],a,b),hd(b-1),dig(repr((sorted(c['rows']),sorted(c['held']),s.extra)).encode()*('bind' not in s.off))); U=[]; outs={}
                for k in range(a//8,b//8):
                    u=s.unit(c,srv,k,hd,fr,st,1); u['off']=dict(off); U.append(u); p=u['pub']=srv.public(k); s.dn['public']+=len(p); t0=time.time()
                    for t in off: off[t]+=u['pl'][t][u['n']]
                    if dig(p)!=u['pd'] or len(p)%85: raise Void('public')
                    for i in range(0,len(p),85):
                        j=I(p[i+9:i+17]); w=p[i+21:i+53]
                        if any(x.lane(j)==w for x in s.ac): outs.setdefault(8*k+p[i],[]).append((H(216,w,N(I(p[i+1:i+9])),p[i+53:i+85]),j,w,I(p[i+1:i+9]),p[i+53:i+85]))
                    s.t['public']+=time.time()-t0
                rts={u['rt'] for u in U}; c['held']={x:v for x,v in c['held'].items() if x[0] in rts or v[0][0]>=b}; mine=lambda:[v for x,v in c['held'].items() if x[0] in rts]
                s.trip(c,srv,('F',y),U,{x[:2]:(1,x[2]) for x in s.hits(U,33,b''.join(x.ik for x in s.ac))}); t0=time.time()
                K={k for R in s.recs(c) for k in R.listed(a)}|{k for R in s.recs(c,more=mine()) for k,v in R.keys.items() if v[0]>=a and 'newkeys' not in s.off}; s.t['accept']+=time.time()-t0; nd={}; ct={}
                for x in sorted(s.hits(U,29,b''.join(sorted(K))+s.extra)): ct[x[2]]=ct.get(x[2],0)+1; nd[x[:2]]=(ct[x[2]],x[2])
                nd.update({x[:2]:(0,x[2]) for x in s.hits(U,31,b''.join(x.chg for x in s.ac))}); s.trip(c,srv,('A',y),U,nd)
                c['outs'].update(outs); ns={m for R in s.recs(c,more=mine()) for m in R.notes}; us=[v for v in mine() if s.used(d.View(d.Body.parse(unz(v[1][0])),v[0][2]),ns)]; c['rows'].update(us); ks={v[0][0]//8 for v in us}; c['held']={x:v for x,v in c['held'].items() if x[0] not in rts}
                for u in U:
                    k=u['k']; c['roots']+=[u['roots'][i:i+32] for i in range(0,256,32)]; c['keys'][k]=u['c'],u['n']; c['ends'][8*k+8]=dict(rt=u['rt'],op=u['op'],fr=u['fr'],hdr=hd(8*k+7))
                    if k in ks: c['ev'][k]=u['up'],list(u['of']),u['heads'],u['ix']
                a=c['a']=b; c['keys']={k:v for k,v in c['keys'].items() if k>=a//8-29}; c['ends']={e:v for e,v in c['ends'].items() if e>=a-104 or e%512==0 or e==c['birth']}; s.write(c)
        finally: L.st_free(st)
        s.files(c,srv)
    def files(s,c,srv):
        b=max(c['tip']-10,0)//8*8
        if b not in c['ends']: return
        x=ep(b); hist=c['ends'][b]['op'][:32]; f0=c['birth']>>P.lgE
        for _ in (0,1):
            lo=c['mark'][0]+1 if c['mark'] else f0
            if lo>x or lo==x and not c['mark']: return
            inf={f:srv.finfo(f) for f in range(lo,x)}; s.dn['H']+=sum(40+len(v[1]) for v in inf.values()); ch=[inf[f][2] for f in range(lo,x)]+[hist]
            if not all(capok(inf[f],ch[f-lo],f,ch[f-lo+1]) for f in inf): raise Void('record')
            if not c['mark'] or ch[0]==c['mark'][1]: break
            c.update(mark=None,fr={},park=set()); s.write(c)
        al=[(n['h'],-n['v'],m,n['mk']) for R in s.recs(c) for m,n in R.notes.items() if n['v']>=P.v0 and R.spent.get(m,1<<60)>c['a']-Q.deep and m not in c['park']]+list(getattr(s,'xn',[]))
        c['rec']={**c.get('rec',{}),**{lo-1+i:y for i,y in enumerate(ch)}}; s.inf=inf
        for f in range(lo,x):
            n=sorted(y for y in al if y[0]>>P.lgE<=f and y[2] not in c['park']); k=min(cls(len(n),Q.notes),Q.maxnotes); n=n[:k//2]+sorted(n[k//2:],key=lambda y:y[1:])[:k//2]
            for g in range(f0,f):   # catch-up, seen
                m=[y for y in n if y[0]>>P.lgE<=g and g not in c['fr'].get(y[2],())]
                if m: s.ftrip(c,srv,g,m,cls(len(m),Q.notes))
            s.ftrip(c,srv,f,[y for y in n if y[2] not in c['park']],k); c['mark']=f,ch[f-lo+1]; s.write(c)
    def ftrip(s,c,srv,f,n,k):
        if f not in s.inf:
            s.inf[f]=y=srv.finfo(f)
            if not capok(y,c['rec'][f-1],f,c['rec'][f]): raise Void('record')
        s.z=H(32,s.z,s.ac[0].vr,N(f,k),dig(repr((n,s.inf[f])).encode())); sz,cap,_=s.inf[f]; nr=sz//24+1; m=router_width(nr); w=[nf(y[3],f) if len(y)<5 else y[4] for y in n]; w+=[B(s.rnd()%getattr(s,'kmax',1<<256),32) for _ in range(k-len(w))]; wh=nr*(41.5-lg(nr))/8<Q.rclear
        top=srv.router(f,wh); s.dn['R']+=min(len(top),L.rice40(top+bytes(8),I8(len(top)//5))%2**40); fd=lambda r,x:max(bisect.bisect(range(len(r)//5),x,key=lambda i:I(r[5*i:5*i+5]))-1,0); j=[fd(top,k40(y)) for y in w]
        if not wh: j=[min(a,max(2048,-(-nr//m))-1) for a in j]; r=sum((s.read(srv,('R',f),j[i:i+Q.cut],-(-nr//m)) for i in range(0,k,Q.cut)),[]); j=[a*m+fd(y[:5*m],k40(z)) for a,y,z in zip(j,r,w)]
        q=[(i,min(a,nr-1)) for i,a in enumerate(j)]; got=[{} for _ in w]
        while q:
            b,q=q[:Q.cut],q[Q.cut:]; p=[a for _,a in b]; p+=[s.rnd()%getattr(s,'kmax',1<<256)*nr>>256 for _ in range(cls(len(b),Q.pad)-len(b))]; y=s.read(srv,('H',f),p,nr); t0=time.time(); ok=all(L.file_check(r,I8(a),I8(sz),cap.ljust(8192,b'\0')) for a,r in zip(p,y))
            for (i,a),r in zip(b,y):
                got[i][a]=r; x=k40(w[i]); ok&=k40(r)<=x<=k40(r[768:])
                e=[(i,e) for a,r in sorted(got[i].items()) for e,t in ((a-1,k40(r)),(a+1,k40(r[768:]))) if t==x and 0<=e<nr and e not in got[i] and (i,e) not in q+b and 'edge' not in s.off]
                q+=e if 'turns' in s.off else e[:1]   # one row a turn, so that the batches do not depend on where the router pointed
            s.t['rows']+=time.time()-t0
            if not ok: raise Alarm(('H',f))
        if not all(any(I(r[:32])<=I(z)<=I(r[768:800]) for r in g.values()) for z,g in zip(w,got)) and 'edge' not in s.off: raise Alarm(('H',f))
        for y,z,g in zip(n,w,got):
            c['fr'].setdefault(y[2],{})[f]=next((r for r in g.values() if I(r[:32])<I(z)<I(r[768:800])),None)
            if any(r[i:i+32]==z for r in g.values() for i in range(0,800,32)): c['park'].add(y[2])
        s.write(c)
def ready(c,R):   # Send's gate: None unless a >= b and files are read; else R with parked and unfollowed notes taken out of the picks
    b=max(c['tip']-10,0)//8*8; x=ep(b)
    if c['a'] is None or c['a']<b or x>c['birth']>>P.lgE and (not c['mark'] or c['mark'][0]<x-1): return
    for m,n in R.notes.items():
        if m in c['park'] or any(c['fr'].get(m,{}).get(f) is None for f in range(n['h']>>P.lgE,x)): R.spent.setdefault(m,1<<62)
    return R
OUT=S(2500000)
class Light(d.Chain):   # what Send may use, from the cache alone
    def __init__(s,c): s.c=c; s.bl=range(c['tip']); s.m={}
    def node(s,v,k,n):
        b=s.c['birth']
        if k<<v>=n: return Z
        if k+1<<v<=b: assert k==(b>>v)-1; return s.c['f0'][32*v:32*v+32]
        if v==0: return s.c['roots'][k-b]
        j=(v,k,min(n,k+1<<v))
        if j not in s.m: s.m[j]=H(18,s.node(v-1,2*k,n),s.node(v-1,2*k+1,n))
        return s.m[j]
    def base(s): b=max(len(s.bl)-10,0)//8*8; return b-(P.ledger==1 and b>0 and s.node(0,b-1,b)==Z)
    def anc(s,n): e=s.c['ends'][n+(n&1)]; return ep(n),e['rt'],e['op'][:32],e['op'][32:]
    def piece(s,h,bi,r):   # pairs, proving path, txid, wtxid path from a kept row
        bd,y,_,u=s.c['rows'][h,bi,r]; b=d.Body.parse(unz(bd)); c=len(b.A); nw=I(u[:2])+I(u[2:4]); p=[8+19+32*(b.id!=Z)+32*(b.lane!=Z)]
        def T(n): p[0]+=n; return y[p[0]-n:p[0]]
        def cl(t,v,n,lv):
            pa=[]
            for _ in range(lv):
                w={}
                for i in sorted(v):
                    if i>>1 not in w: o=v[i^1] if i^1 in v else T(32) if i^1<n else Z; pa.append(o); w[i>>1]=H(t,o,v[i]) if i&1 else H(t,v[i],o)
                v=w; n=n+1>>1
            return pa,list(v.values())[0]
        pin=T(32*bool(b.x)); T(333); k8=-(-len(b.memo)//256); ch=sorted({i for o,n in d.need(d.View(b,r)) for i in range(o>>8,(o+n-1>>8)+1)}); mr=cl(38,{i:H(22,T(len(b.memo[256*i:256*i+256]))) for i in ch},k8,lg(k8))[1]
        tx=H(21,N(b.n,b.vbal,b.branch,b.expiry),N(c,len(b.memo)//32,b.x),b.id,b.lane,mr,cl(37,{r:b.A[r]},c,lg(c))[1],pin); pv=cl(60,{r:Z},c,lg(c))[0]; dw=lg(nw); l=min(dw,10)
        if P.ledger==1: nw=I(u[34:36]); dw=lg(nw); l=min(dw,10); return b,b.grp(r,0)+B(lg(c),1)+pb(r,pv),tx,cl(60,{r:H(59,b.grp(r,1))},c,lg(c))[1]+B(dw,1)+pb(bi,cl(61,{bi:Z},nw,l)[0]+path(61,dw-l,[u[36+32*i:68+32*i] for i in range(-(-nw>>l))],bi>>l)),u[2:34]   # one proof a block
        return b,b.grp(r)+B(lg(c),1)+pb(r,pv),tx,B(dw,1)+pb(bi,cl(61,{bi:Z},nw,l)[0]+path(61,dw-l,[u[7+32*i:39+32*i] for i in range(-(-nw>>l))],bi>>l))+N(I(u[:2]),I(u[2:4]),I(u[4:7]))
    def evidence(s,t,nt,n):
        h=t['h']; r,i,_=t['in']; y,g,tx,w,*m0=s.piece(h,t['bi'],t['r'])
        if m0: return t['psi']+B(t['v'],8)+d.F(16,t['text'])+nt['J']+nt['rcm']+nt['psi']+B(y.e,4)+B(y.fee,8)+bytes([t['i'],i,r!=t['r']])+g+(s.piece(h,t['bi'],r)[1] if r!=t['r'] else b'')+y.cmchg+Z+tx+w+pb(1|h<<14,m0+[Z]*13+s.upper(h,n))
        up,of,hs,ix=s.c['ev'][h//8]; u=up[of[7]:]; nw=I(u[:2])+I(u[2:4]); j=I(u[4:7])-1; o=7+32*-(-nw>>min(lg(nw),10)); nd=[u[o+32*e:o+32*e+32] for e in range(j//4096+1)]; o+=32*len(nd); lo=[]
        for v in range(12):
            if j>>v&1: lo.append(u[o:o+32]); o+=32
            else: lo.append(Z)
        return t['psi']+B(t['v'],8)+d.F(16,t['text'])+nt['J']+nt['rcm']+nt['psi']+B(y.e,4)+B(y.fee,8)+bytes([t['i']<<1,i<<1,r!=t['r']])+g+(s.piece(h,t['bi'],r)[1] if r!=t['r'] else b'')+y.cmchg+Z+tx+w+B(h%8,1)+ix+hs[:32*(h%8)]+hs[32*(h%8)+32:]+pb(j|(h|7)<<25,lo+path(18,13,nd,j>>12)+s.upper(h|7,n))
def junk(h,mean,kind=0,room=0):   # foreign bodies for Node.add(raw=..)
    o=S(int(3000*mean+2.2*room+9000)); n=C.c_uint32(); L.gen_block(o,h,C.c_double(mean),kind,I8(room),1,C.byref(n)); p=0; r=[]
    for _ in range(n.value): l=I(o[p:p+4]); y=d.Body.parse(o[p+36:p+36+l]); y.pin=o[p+4:p+36]; y.e=ep(h); r.append(y); p+=36+l
    return r
setup()
