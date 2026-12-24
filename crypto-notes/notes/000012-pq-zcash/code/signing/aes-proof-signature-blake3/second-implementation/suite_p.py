# suite_p.py DIR: suite P on the blake3 package, against the vectors of shared/aes-signer/build.sh p
import sys,os
import suite_c as p; from suite_c import *; from blake3 import blake3
by=lambda *x:np.concatenate([np.atleast_1d(A(v)).ravel() for v in x]).tobytes(); wd=lambda b:np.frombuffer(b,U)
tg=lambda f,r:('LS-AES P %d %s'%(f,r)).encode().ljust(32,b'\0'); Z=bytes(32)
K=lambda f,r,key,i,a,n:wd(blake3(tg(f,r)+by(key)+i).digest(8*n,seek=64*a))
class SW(S):
  def __init__(s,*a):
    S.__init__(s,*a); s.gid=s.W('gid',Z+by(s.net,6,p.RID,s.N+(s.k<<16)+(s.l<<32)+(s.eta<<48),s.g1+(s.g<<16)+(s.cap<<32)+(s.nz<<48),s.ht,s.plain),0)
  def h(s,role,i): assert len(i)<=992; return blake3(tg(s.fmt,role)+i) # i = head || in
  def W(s,role,i,a,n=4): return wd(s.h(role,i).digest(8*n,seek=64*a))
  def gen(s,seed,idx): b=K(0,'key',seed,by(s.net,6,idx),0,8); v,q=trace(b[:4].view(np.uint8)); return b[:4],b[4:],v,pack(q)
  def rd(s,M,n,nb,gb,nc,test=None):
    if s.plain: nb=gb=0; test=None
    if s.e: M=wd(s.io(M.tobytes() if s.w else 0,8*n))
    M=M.ravel(); st,r=s.st,M
    if len(r)>116: st=s.W('abs',Z+by(st,r[:116]),s.e); r=r[116:]
    h=s.h('round',Z+by(st,r)); x=0 if s.w else int.from_bytes(s.io(0,nb),'little')
    while x<256**nb:
        a=(s.e<<26)+4*x; o=wd(h.digest(64,seek=64*a))
        if not int(o[3])&(1<<gb)-1:
            c=np.concatenate([o[[0,1,4,5,6,7]],wd(h.digest(192,seek=64*a+64))])
            if test is None or test(c):
                if s.w: s.o+=x.to_bytes(nb,'little')
                s.st=o[:4]; s.e+=1; return M,c[:nc]
        if not s.w: break
        x+=1
    raise Bad
  hd=lambda s:by(s.dbg)
  lf=lambda s,sid,c,q:s.W('leaf',s.hd()+by(c),q)
  nd=lambda s,h,q,a,b:s.W('node',s.hd()+by(a,b),(h<<24)+q)
  def sign(s,seed,idx,bid,m,req,noise,keys=None):
    z,zp,v,pub=keys or s.gen(seed,idx); sid=s.W('sid',by(s.gid,pub,p.MU,m),0); t=by(bid,s.gid,pub,p.MU,m,req,noise,z); P=np.stack([K(s.fmt,'tape',zp,t,8*r,s.d+1) for r in range(s.nr)]); s.dbg=sid
    for (r,j),x in zip(s.wc,pack(v)): P[r,s.l+j]=x
    C=s.ev(P); tr=[[s.lf(sid,C[q],q) for q in range(s.N)]]
    for h in range(1,s.ht+1): tr.append([s.nd(h,q,tr[-1][2*q],tr[-1][2*q+1]) for q in range(s.N>>h)])
    root=s.W('root',s.hd()+by(*tr[-1]),0); s.w=1; s.o=root.tobytes(); J=s.run(pub,m,root,P,v)[-1]
    s.o+=C[J,:s.rows].tobytes()+b''.join(tr[h][q].tobytes() for h,q in s.sib(J)); return pub,s.o+bytes(s.len-len(s.o))
  def verify(s,pub,m,sig):
    if len(sig)!=s.len: return False
    s.w=0; s.sig=sig; s.p=0; sid=s.dbg=s.W('sid',by(s.gid,pub,p.MU,m),0); root=wd(s.io(0,32))
    try: R,GM,V,a,Y,e,J=s.run(pub,m,root)
    except Bad: return False
    V=np.concatenate([V,lm(Y^X(lm(e[:-1],V[s.l:])),linv(e[-1]))[None]])
    C=wd(s.io(0,8*s.rows*s.l)).reshape(s.l,-1); C=np.concatenate([C,s.ev(V.T,J)^X(lk(a[None],C),axis=1)],1); C=np.concatenate([C,s.ev(R,J)^X(km(GM[None],C[:,None]),axis=2)],1)
    n={(0,q):s.lf(sid,c,q) for q,c in zip(J,C)}
    for q in s.sib(J): n[q]=wd(s.io(0,32))
    for h in range(1,s.ht+1): n.update({(h,q):s.nd(h,q,n[h-1,2*q],n[h-1,2*q+1]) for q in {j>>h for j in J}})
    return bool((s.W('root',s.hd()+by(*[n[s.ht,q] for q in range(s.N>>s.ht)]),0)==root).all() and not any(sig[s.p:]))
if __name__=='__main__':
    import glob; w=lambda h:wd(bytes.fromhex(h))
    fns=glob.glob(glob.escape(sys.argv[1])+'/vec*.json') or sys.exit('no vectors in '+sys.argv[1])
    for fn in sorted(fns,key=lambda f:('p5' in f,f)):
        if 'outer' in fn: continue
        vs=json.load(open(fn))
        for n,v in enumerate(vs if isinstance(vs,list) else [vs]):
            par=v.get('par') or [v[k] for k in 'fmt N ht k l eta g1 g cap nz'.split()]; Ks=None
            if v['rel']==2: p.p5(w(v['mu']).reshape(-1,2),2); wv,pub=p.wires5(w(v['sec']).view(np.uint8)); Ks=(w(v['sec']),w(v['zc']),wv,pub)
            elif 'seed' not in v: wv,q=trace(w(v['sec']).view(np.uint8)); Ks=(w(v['sec']),w(v['zc']),wv,pack(q))
            s=SW(w(v['net']),*par[:11]); pub,sg=s.sign(w(v['seed']) if 'seed' in v else 0,v.get('index',0),w(v['bid']),w(v['m']),w(v['req']),w(v['noise']),Ks); ref=bytes.fromhex(v['sig']); b=bytearray(ref); b[1500]^=1
            print(os.path.basename(fn),'vector',n,'format',par[0],'gid',by(s.gid).hex()==v['gid'],'pub',by(pub).hex()==v.get('pk',v.get('pub')),'sid',by(s.dbg).hex()==v['sid'],'root',sg[:32]==ref[:32],len(sg),'bytes equal',sg==ref,'verify ref',s.verify(pub,w(v['m']),ref),'flip rejected',not s.verify(pub,w(v['m']),bytes(b)),flush=True)
