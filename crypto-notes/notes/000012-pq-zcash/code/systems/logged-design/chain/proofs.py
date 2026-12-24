# proofs.py: proofs. REAL = letters of the real parts: l leaf, a approval, n node, s seal (with the other three); the rest are stubs (tokens given out only for true statements).
from primitives import *
import glob,shutil
REAL=os.environ.get('REAL',''); THR=ev('THR',4); tok=lambda ok,*a,n=32:G('tok' if ok else 'junk',*a,n=n); vp=C.c_void_p; CNT={}
def tick(k,t): a=CNT.setdefault(k,[]); a.append(time.time()-t)
def tables(b):      # f0, n0 of a branch with real seals
    if 's' in REAL: import seal_files; return seal_files.files(b)[1]
class Ct:
    body=ab=head=None
    def __init__(s,P,f,g,hd,tab,stub,ap): s.P,s.f,s.g,s.hd,s.tab,s.stub,s.ap,s.key=P,f,g,hd,tab,stub,ap,(f.wid,g); s.m=hd[80:112]
    def ok(s):      # full: Check of both records, phi, Tie; sets the head
        r=s.body and s.P.check(s)
        if r and (not s.ap or not on('s.ap') or s.ab and s.P.apcheck(s.m,s.g,s.ap,r[0],s.ab)): s.head=r[1]; return True
    derive=lambda s:s.P.derive(s) and(not s.ap or s.P.apderive(s.m,s.g,s.ap))
def pwit(w,K,e):
    o=[w['Y'],w['uw'],w['k'],Z32,w['th'][:32],le(w['w'])+le(w['cap'])+le(w['lm']),*w['ow'],*map(le,w['vo']),Z32,w['th'][32:40],w['rp'],w['hv'],w['pp'],le(w['pe'])+le(w['tw']//2),w['thp'],w['Dp']]
    for i in w['in']: b=min(i['b'],K); o+=[struct.pack('<4I2Q',i['re'],i['j'],i['b'],0,i['v'],i['pos']),i['bl'],i['nk'],i['rcm'],i['s'],i['al'],Z32,i['path'],IDLE[0]*b,*i['rd'],IDLE[1]*(K-b-len(i['rd']))]
    return J(o)
def rel(hd,w,R):      # the relation in integers: (ports, pc, clauses that fail)
    _,K,e,p,l,ng,fee,vp_,vn=struct.unpack_from('<6I3Q',hd); n,g=ng&4095,ng>>12; idw,al,cm,rt,Rn=hd[144:208],hd[208:240],(hd[496:558],hd[560:622]),hd[624:688],hd[720]; bad=set(); t=lambda c,ok:not on('r.'+c) or ok or bad.add(c); kd=h('po',w['rp'],w['hv'],w['tw']); cs,y=[],[[],[]]
    for j,i in enumerate(w['in']):
        c,kx=Z,i['s']; t('b',i['b']<4096); t('dv',i['re'] or i['v']==0); t('vin',i['v']<LIM); t('vout',w['vo'][j]<LIM); t('cm%d'%j,cmf(w['ow'][j],al,j,w['vo'][j]%LIM)==cm[j])
        if i['re']:
            c=cmf(owf(i['rcm'],pkf(kd,i['bl'],i['nk'])),i['al'],i['j'],i['v']%LIM); t('path',climb('nd',wd(c,i['b']),i['pos'],i['path'])==rt); c=wd(c,0); kx=kxf(i['nk'],i['rcm'],c); t('read',len(i['rd'])>=e-i['b'])
            for f,r in zip(range(i['b'],e),i['rd']): _,a,d,x=struct.unpack_from('<4I',r); v=num(name(yf(1,kx,c,f))); t('lo',num(r[16+32*a:48+32*a])<v); t('hi',v<num(r[48+32*a:80+32*a])); t('top',climb('fn',h('fl',r[16:80],r[80:144]),d,r[144:])==R[f][136+64*x:200+64*x])
        cs.append(c); y[0].append(yf(i['re'],kx,c,e)); y[1].append(yf(i['re'],kx,c,e+1) if p else Z)
    sm,ac,rm=struct.unpack_from('<Q2H',w['thp'],32); t('v0',w['vo'][0]==w['w']-fee); t('fee',fee<=w['cap']); t('cap',w['cap']<=w['w']); t('w',w['w']<LIM); t('lm',l<=w['lm']<2**56); t('sm',(sm+sum(i['v'] for i in w['in'])-w['vo'][1]-w['w']-vp_+vn-num(w['th'][32:40]))%2**64==0)
    if g<1: t('end',rm==0); ac,rm=0,w['tw']
    pe=w['pe']; t('odd',w['tw']&1 and w['tw']<65536)
    if pe: x=pe.bit_length()-1; t('one',pe==1<<x and x<16); t('R',g<Rn); t('new',not ac&pe); t('seat',climb('pn',kleaf(w['Y'],w['uw']),x,w['pp'])==w['rp']); ac|=pe; rm>>=1
    B=Bf(w['th'][:40]+le(ac|rm<<16),D0(w['ow'][0]*(g<1),w['w'],w['cap'],w['lm'],idw,*cs),kd,n,g); return J(y[0]+y[1])+B+Bf(w['thp'],w['Dp'],kd,n,(g-1)%((n+1)//2)),Lk(w['k'],w['Y']),bad
tie=lambda hd,p:all((name(p[64*i:64*i+64]) if i<2 or hd[12] else z(p[64*i:64*i+64].rstrip(b'\0'),32))==hd[368+32*i:400+32*i] for i in range(4) if on('t.y%d'%(i//2))) and(not on('t.a') or name(p[256:320])==hd[112:144]) and(not on('t.ap') or name(p[320:384])==hd[240:272])
class jc(C.Structure): _fields_=[('hd',cp),('tab',vp),('stub',cp),('ap',cp),('body',cp),('nb',sz),('ab',cp),('na',sz),('head',cp),('nh',sz)]
JC=lambda c:jc(c.hd,C.addressof(c.tab.b),c.stub,c.ap,c.body,len(c.body or b''),c.ab,len(c.ab or b''),c.head,len(c.head or b''))
class Tab: pass
class Rec: pass
def so(n,s):      # one copy a branch and list of steps: the libraries keep their types in globals and find steps by the files beside them
    s.d=d='%s/b%d-%s'%(LD,s.br,'-'.join(map(str,s.ks))); os.makedirs(d,exist_ok=True)
    for f in [f for k in s.ks for f in glob.glob('%s/*%s_%d.*'%(LD,'MQ'[s.Q],k))]+glob.glob(LD+'/libap*')+glob.glob(LD+'/libseal*'):
        g=d+'/'+os.path.basename(f)
        if f[-2:]!='.o' and(not os.path.exists(g) or os.path.getmtime(g)!=os.path.getmtime(f)): shutil.copy2(f,g+str(os.getpid())); os.rename(g+str(os.getpid()),g)
    return C.CDLL(d+'/'+n,os.RTLD_LOCAL|os.RTLD_NOW)
class Lib:
    sd,ns,no,wfull,cap=3,0,16,300,256; nt={2:(4,[10,20,14,14,14,9,18,17]),3:(1,[10,19,14,14,17,20])}; bid=b'stub build'
    def __init__(s,br,pr,K,ks,bd,pw,ru):
        s.bd,s.pw,s.ru=bd,pw,ru; s.br,s.Q,s.K,s.T,s.ks=br,pr=='Q',K,{},ks; s.st=4*ks.index(K); s.nt={t+4*i:v for t,v in s.nt.items() for i in range(len(ks))}; q=G('pm',pr); HM[0]=HM[0] or GO(3,'hm',P0,144)
        if 'l' in REAL:
            s.l=l=so('libpaytest_%s_%d.so'%(pr,K),s); l.pay_init(P0); s.r=so('libpay_%s_%d.so'%(pr,K),s); s.r.pay_init(P0); s.r.rel_sheaf.argtypes=[C.c_int,cp,vp,cp,cp,cp,sz,cp,cp,cp,vp]; a=(u64*8)(); l.test_par(a); s.hds,s.nstm,s.nwit,s.bsz,s.sd=a[:5]; assert list(a[5:])==[s.Q,D,K] and s.nstm==784+RL*K; b=buf(144); l.pay_params(b); q=b.raw[:32]; l.pay_hm(b); assert HM[0]==b.raw; s.w=buf(8*s.bsz); s.o=buf(4096),buf(4096),(u64*8)(); l.test_check.argtypes=[cp,vp,cp,cp,sz,cp,cp,vp]; l.test_open.argtypes=[cp,vp,cp,cp,sz]
        s.ty=Gl('id',P0+bd+struct.pack('<5I',2,K,E,LAG,LA)+q); s.tya=G('ta',PID,bd)
        if set(REAL)-{'l'}: import real_proofs as rl; rl.join(s,pr)
    def tab(s,nr,recs):      # a table is folded only if its bytes hash to the header's word
        if nr not in s.T:
            R=recs(); need('ftab',nrc(R)==nr); t=Tab(); t.R=R; t.nt=sum(len(r)//64-2 for r in R); s.T[nr]=t; t.b=buf(bytes(784)+J(map(row,R))+ROW0*(s.K-len(R))) if REAL else None
            if len(s.T)>6: del s.T[next(iter(s.T))]
        return s.T[nr]
    def sheaf(s,hd,tab,W,ck,any_=0,core=None):      # (stub, wires) or None
        r=[rel(x,w,tab.R) for x,w in zip(hd,W)]; ok=all(not q[2] and tie(x,q[0]) for x,q in zip(hd,r))
        if 'l' in REAL:
            w=J(pwit(w,s.K,len(tab.R)) for w in W); assert len(w)==len(W)*s.nwit; t=time.time(); e=s.l.test_sheaf(len(W),J(hd),tab.b,w,ck,any_,s.o[0],s.w,s.o[2]) if any_ or not core else s.r.rel_sheaf(len(W),J(hd),tab.b,w,ck,core,len(core),struct.pack('<3I',E,LAG,LA),s.o[0],s.w,s.o[2]); tick('leaf%d'%len(W),t); assert any_ or ok==(e==0),('rows and relation differ',e,[q[2] for q in r])
            return None if e else(s.o[0].raw[:7*D],[C.string_at(C.addressof(s.w)+j*s.bsz,s.o[2][j]) for j in range(len(W))])
        if ok or any_: d=G('d',ck,hd,[q[:2] for q in r],n=6*D); d+=s.d7(hd[0],d); return d,[q[0]+tok(1,'o',x,d,q[0])+q[1]+tok(not q[2],x,d,q[:2]) for x,q in zip(hd,r)]
    d7=lambda s,x,d:G('d7',x[272:368],num(x[20:24])>>12+s.sd,d,n=D)
    def derive(s,c): return not s.l.test_derive(c.hd,c.tab.b,c.stub) if 'l' in REAL else c.stub[-D:]==s.d7(c.hd,c.stub[:-D])
    def check(s,c):
        if 'l' in REAL:
            t=time.time(); e=s.l.test_check(c.hd,c.tab.b,c.stub,c.body,len(c.body),*s.o); tick('check',t); return None if e else(s.o[0].raw[:112],s.o[1].raw[:s.o[2][0]])
        b=c.body
        if s.derive(c) and b[528:]==tok(1,c.hd,c.stub,(b[:384],b[416:528])) and s.open(c,b[:416]): return b[416:528],b[:416]
    def open(s,c,x=None):
        x=x or c.head or b''
        return not s.l.test_open(c.hd,c.tab.b,c.stub,x,len(x)) if 'l' in REAL else x[384:]==tok(1,'o',c.hd,c.stub,x[:384]) and tie(c.hd,x)
    # approval
    gen=lambda s,sd,nm:(G('zn',sd,PID,nm),G('tn',sd,PID,nm))      # z and the tape's key
    def approve(s,tk,z_,k,m,g,rq=Z,bid=None): pc=Lk(k,Fz(z_)); d=G('ad',tk,rq,s.tya,bid or s.bid,z_,k,m,g,n=2*D); d+=G('a3',s.tya,m,g,d,n=D); return d,tok(1,d,m,g,pc)
    apderive=lambda s,m,g,d:d[-D:]==G('a3',s.tya,m,g,d[:-D],n=D); apcheck=lambda s,m,g,d,pc,w:s.apderive(m,g,d) and w==tok(1,d,m,g,pc)
    # node
    def leafrec(s,c):
        if c.derive(): r=Rec(); r.ty,r.name=c.P.st+1+3*bool(c.ap),G('nm',c.hd,c.stub,c.ap); return r
    def noderec(s,x,ch,mk=0):
        sl=[(q.ty,w,q.name) if q else y and y[1:4] for (q,w),y in zip(ch,x.s)]; om=G('om',s.ty,x.ty,sl,x.r,n=16); x.om=om if mk else x.om
        if om==x.om and all(a[0]<=(x.ty|3)+1 and(a[0] in s.nt or a[0]>(x.ty|3)-7) for a,(q,w) in zip(sl,ch) if q): x.inf=[a+(G('nv',om,a,n=16),) if q else a and y[1:] for a,(q,w),y in zip(sl,ch,x.s)]; r=Rec(); r.ty=x.ty; r.name=G('nn',om,x.inf); return r
    thin=lambda s,l,c:len(l)-sum(f*(f>2) for f in(sum(type(x) is tuple and c[x].P.st+bool(c[x].ap)==a for x in l) for a in range(4*len(s.ks))))      # tops and unbatched items of a list
    free=lambda s,q:0; ncheck=lambda s,q,b:b==tok(1,q.name)
    def merge(s,jobs,any_=0):      # jobs: (Nd with ty and slots, [(record, pi, Ct or body)]); one batch
        dp=(len(jobs)-1).bit_length(); rt=[G('rt',i,[[q and q.name for q,*_ in c] for x,c in jobs],n=64) for i in range(8)]
        for j,(x,c) in enumerate(jobs):
            ok=all(not q or(b.ok() if type(b) is Ct else s.ncheck(q,b)) for q,w,b in c)
            if not(ok or any_): return
            x.r=[(dp,r,j,num(G('no',r,j))%2**(b+1)) for r,b in zip(rt,s.nt[x.ty][1])]; q=s.noderec(x,[y[:2] for y in c],1); must(q,'merge'); x.body=tok(ok,q.name)
        return 1
    # seal; items (0 full | 1 head, Ct) or (2, record, body)
    sst=lambda s,I,x:(s.ty,x,[(i[0],s.rname(i[1])) if i[0]>1 else(i[0],i[1].hd,i[1].stub,i[1].ap) for i in I]); rname=lambda s,q:q.name
    def close(s,I,x,any_=0):
        ok=all(s.ncheck(*i[1:]) if i[0]>1 else i[1].P.open(i[1]) if i[0] else i[1].ok() for i in I)
        if ok or any_: return tok(ok,s.sst(I,x))
    verify=lambda s,I,x,b,same=0:all(i[0] or i[1].derive() for i in I) and b==tok(1,s.sst(I,x))
class Steps:      # K steps inside a branch: leaves by their own library, nodes and seals by the first step's
    def __init__(s,L): s.L=L
    __getattr__=lambda s,k:getattr(s.L[0],k); open=lambda s,c,x=None:c.P.open(c,x); sheaf=lambda s,hd,*a:[P for P in s.L if P.K==num(hd[0][4:8])][0].sheaf(hd,*a)
