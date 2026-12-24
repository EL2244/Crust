# real_proofs.py: the real approval, node and seal behind pf.Lib.
from proofs import *
import proofs as pf
from blake3 import blake3      # bid: one whole plain hash of the image
ub=C.c_ubyte; mv=lambda a,b:C.memmove(a,b,len(b))
class jr(C.Structure): _fields_=[('root',ub*64),('dep',ub),('pl',C.c_ushort),('nonce',C.c_uint)]
class js(C.Structure): _fields_=[('ty',ub),('sz',C.c_ushort),('name',ub*32),('nv',ub*16)]
class jn(C.Structure): _fields_=[('ty',ub),('h',ub),('mark',ub*4),('r',jr*8),('om',ub*64),('s',js*4),('name',ub*32),('sz',C.c_ushort)]
def flag(l,k,v=None):
    x=C.c_int.in_dll(l,k)
    if v is not None: x.value=v
    return x.value
class si(C.Structure): _fields_=[('kind',C.c_int),('step',C.c_int),('c',C.POINTER(jc)),('rec',vp),('body',cp),('nb',sz)]
def seals(s,pr):      # the block proofs of the branch; the library is loaded at first use, when the libraries of all steps stand
    lib=[]; s.last=[]; out=buf(1<<18); last=buf(40); tm=(C.c_double*8)()
    def S():
        if not lib:
            import ledger,seal_files; b=NET['BR'][s.br-1]; l=so('libseal.so',s); f0,fd=buf(32),buf(32); nty=s.ids[2:]; l.seal_close.restype=l.seal_sites.restype=C.c_long; l.seal_close.argtypes=[C.c_int,vp,C.c_int,C.c_int,cp,sz]; l.seal_verify.argtypes=[C.c_int,vp,cp,sz,C.c_int,cp]
            s.files=seal_files.files(b)[0]; e=l.seal_init(s.files.encode(),s.d.encode(),P0,2-s.Q,(C.c_uint*len(s.ks))(*s.ks),len(s.ks),s.bd,z(J(ledger.libk(s.br,k).ty for k in s.ks),128),s.tya,J(nty),len(nty),f0,fd); assert not e and f0.raw==s.pw[0],('circuit files differ from the branch',e); s.fd=fd.raw; lib.append(l)
        return lib[0]
    def arr(I): return (si*len(I))(*[si(2,i[1].ty//4,None,i[1].h,i[2],len(i[2] or b'')) if i[0]>1 else si(i[0],i[1].P.st//4,C.pointer(JC(i[1])),None,None,0) for i in I])
    def phases(k): S().seal_times(tm); [CNT.setdefault(k+'.'+n,[]).append(v) for n,v in zip('records sid calls front back'.split(),tm)]
    alien=lambda I:s.Q and any(i[0] for i in I)      # the first stage has no type for heads or tops
    def close(I,x,any_=0):
        if alien(I): return b'x'*any_
        l=S(); C.memmove((ub*33).in_dll(l,'seal_pay'),z(x,33),33); t=time.time(); n=l.seal_close(len(I),arr(I),pf.THR,any_,out,len(out)); tick('close',t); phases('close')
        if n>0: return out.raw[:n]
    def verify(I,x,b,same=0):
        if alien(I): return False
        l=S(); C.memmove((ub*33).in_dll(l,'seal_pay'),z(x,33),33); t=time.time(); e=l.seal_verify(len(I),arr(I),b,len(b),pf.THR,last); tick('verify',t); phases('verify'); s.last[same:]=[last.raw]*(not e); return not e      # same: the seal's number in its block; last: the last states of the last block's seals
    s.close,s.verify,s.sites=close,verify,lambda I:S().seal_sites(len(I),arr(I))
def join(s,pr):
    if 's' in REAL and not s.st: seals(s,pr)
    n_='%s_%d.so'%(pr,s.K); s.ids=[s.ty]; n0=b''
    if 'a' in REAL:
        an=('libap.so','libap22.so')[AP==22]; assert AP==30 or s.Q; a=so(an,s); a.ap_init(P0+s.bd,HM[0]); b=buf(32); a.ap_ty(b); s.tya=b.raw; s.ids+=[b.raw]; s.bid=blake3(os.environb.get(b'BID') or open(LD+'/'+an,'rb').read()).digest(); a.ap_check.argtypes=[cp,C.c_uint,cp,cp,cp,sz]; st,w=buf(180),buf(1<<16)
        def gen(sd,nm): a.ap_gen(sd,P0,nm,st,w); return st.raw[:32],w.raw[:32]
        def approve(tk,z_,k,m,g,rq=Z,bid=None): t=time.time(); n=a.ap_prove(tk,(bid or s.bid)+rq,z_,k,m,g,st,w); tick('approve',t); assert n; return st.raw,w.raw[:n]
        def apcheck(m,g,d,pc,x): t=time.time(); e=a.ap_check(m,g,d,pc,x,len(x)); tick('apcheck',t); return not e
        s.gen,s.approve,s.apcheck,s.apderive=gen,approve,apcheck,lambda m,g,d:not a.ap_derive(m,g,d)
    if 'n' in REAL and not s.Q and not s.st:
        N=so('libnd_'+n_,s); N.nd_timing(E,LAG,LA); N.nd_steps((C.c_uint*4)(*s.ks),len(s.ks)); flag(N,'j_pool',ev('POOL')); u=(C.c_uint*13)(); c=(C.c_uint*3)(); N.nd_init(P0+s.bd,u,buf(8),c); assert list(c)==[s.ru.SCAP,s.ru.HCAP,s.ru.RCAP]; s.no=u[0]; s.nt={}; N.nd_leaf.restype=N.nd_node.restype=vp; N.nd_check.argtypes=[vp,cp,sz]; N.nd_free.argtypes=[vp]; s.ns=flag(N,'j_ns'); bm=0
        for t in range(16):
            b=buf(32); e=N.nd_type(t,u,b); s.ids+=[b.raw]
            if not e and u[0]: s.nt[t]=u[0],list(u[5:5+u[1]]); bm=max(bm,u[4]); N.nd_type0(t,b); n0+=b.raw
        s.n0=n0=Gr('n0',n0); assert not s.pw or n0==s.pw[1],'node tables differ from the branch'
        def leafrec(c):
            t=time.time(); q=N.nd_leaf(C.byref(JC(c))); tick('nd_leaf',t)
            if q: r=Rec(); r.h,r.c,r.m=q,c,1; return r
        def noderec(x,ch,mk=0):
            o=jn(ty=x.ty); mv(o.om,x.om)
            for y,(d,r,p,k) in zip(o.r,x.r): mv(y.root,r); y.dep,y.pl,y.nonce=d,p,k; must(k<2**32)
            for c,((q,w),y) in enumerate(zip(ch,x.s)):
                o.mark[c]=q.m if q else 3*bool(y)
                if y and not q: v=o.s[c]; v.ty,v.sz=y[1:3]; mv(v.name,y[3]); mv(v.nv,y[4])
            t=time.time(); q=N.nd_node(C.byref(o),(vp*4)(*[q and q.h for q,_ in ch])); tick('nd_node',t)
            if q:
                x.inf=[y and(v.ty,v.sz,bytes(v.name),bytes(v.nv)) for v,y in zip(o.s,x.s)]; assert OFF or all(v.sz==w for v,(_,w) in zip(o.s,ch)); r=Rec(); r.h,r.m,r.name,r.ty=q,2,bytes(o.name),x.ty
                if s.ns: x.r=[a[:3]+(y.nonce,) for a,y in zip(x.r,o.r)]
                return r
        def ncheck(q,b): t=time.time(); e=not b or N.nd_check(q.h,b,len(b)); tick('nd_check',t); return not e
        def merge(jobs,any_=0):
            n=len(jobs); ch,c,b,nb,o,ln,B=(vp*4*n)(),(C.POINTER(jc)*4*n)(),(cp*4*n)(),(sz*4*n)(),(jn*n)(),(sz*n)(),buf(bm*n); flag(N,'j_any',any_)
            for i,(x,l) in enumerate(jobs):
                o[i].ty=x.ty
                for k,(q,w,y) in enumerate(l):
                    ch[i][k]=q and q.h
                    if type(y) is Ct: c[i][k]=C.pointer(JC(y))
                    elif q: b[i][k]=y; nb[i][k]=len(y)
            t=time.time(); e=N.nd_merge(n,ch,c,b,nb,o,(vp*n)(*[C.addressof(B)+bm*i for i in range(n)]),ln,pf.THR); tick('merge%d.%d'%(x.ty,n),t); flag(N,'j_any',0)
            for i,(x,l) in enumerate(jobs*(not e)): x.om=bytes(o[i].om)[:s.no]; x.r=[(y.dep,bytes(y.root),y.pl,y.nonce) for y,_ in zip(o[i].r,s.nt[x.ty][1])]; x.body=C.string_at(C.addressof(B)+bm*i,ln[i])
            return not e
        s.leafrec,s.noderec,s.ncheck,s.merge,s.free=leafrec,noderec,ncheck,merge,lambda q:N.nd_free(q.h)
