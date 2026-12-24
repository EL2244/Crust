# orders.py : press and proof in either order; re-proof over an era, a K step and a bump with no press. Full-size eras; presses on the emulated M4 image in their own process
import os,sys; os.environ.update(BR='0:%s:64+256'%os.environ.get('PF','M'),T0=str(64*32768-4300)); sys.argv.append('era')
exec(open(os.path.dirname(os.path.abspath(__file__))+'/blocks.py').read().split("if 'blocks'")[0])
from emulated import *
ev_=lambda *a:print('  ',*a,flush=True); hx=lambda b:G('x',b).hex()[:8]
M4=Emu; Emu.say=lambda s,*a:ev_(*a)
def prove(x,p,i,**k): ev_('proof starts'); r=x.prove(p,W.F,fr(i),**k); ev_('proof',hx(r[0].stubs)); return r
N=fund(64)[0]; d=M4(D_[0].seed); x=Host(d,4); A=D_[1].addr(0,1); B=Host(D_[1],0); o=[]
for w in 'press, then prove','prove, then press','both at once':      # one plan, one fr: the release is the same string
    print('order:',w); p=x.plan(W.F,[(A,5,b'')],fr(0),ins=N[:2]); j=[lambda:x.ask(p).ap,lambda:prove(x,p,1)]
    if w[2]=='o': r,p.ap=j[1](),j[0]()
    else: p.ap,r=pmap(lambda f:f(),j,1+(w[0]=='b'))      # both at once
    o.append(x.release(p,r,W.F)); ev_('release',hx(o[-1].wire()))
print('equal releases',len({r.wire() for r in o})==1,'; the request holds no proof, anchor or fee:',sorted(dec(x.req(p,0))[0])); W.mine([join(o[:1])]); print('mined; payee',B.bal(W.F),'with',len(D_[1].log),'presses')
R0,ds,tau=found('f',2,[M4(G('m',i)) for i in range(3)]); W.mine([join([H[2].pay(W.F,[(ds[0].addr([R0,0],1,tau[0]),10**6,b'')],fr(2))[0]])]); W.mine(n=BACK); q=Host(0,R0,ds); print('2-of-3: proof between the presses'); p=q.plan(W.F,[(A,6,b'')],fr(3),sg=(1,2)); q.ask(p,[1]); r=prove(q,p,4); q.ask(p,[0]); W.mine([join([q.release(p,r,W.F)])]); print('mined; payee',B.bal(W.F))
print('re-proofs'); n=len(d.log); p=x.ask(x.plan(W.F,[(A,7,b'')],fr(5),ins=N[2:4],far=W.F.t+40000)); d.press=None; x.devs=None; old=[]      # the device is gone
for i,(k,fee) in enumerate(((1,0),(1000,0),(3400,0),(600,0),(1,2),(28500,0),(4000,0),(300,0),(1,3))):
    W.mine(n=k); r=x.release(p,prove(x,p,9+i,fee=fee*p.q['cap']//3),W.F); f=r.f; print(' t',W.F.t,'era',era(W.F.t),'e',ix(f.l),'p',pb(f.l),'K',lib(1,ix(f.l)).K,'fee',f.fee,'m',f.m.hex()[:8],'approval',hx([f.aps,r.ab]),'names',hx(f.nf),'upload',len(r.wire()),'valid now',fits(W.F,f),'older proofs valid',sum(fits(W.F,y) for y in old)); old.append(f)
raw=mine(W.F,[join([r])]); show('last re-proof',raw,1); assert not W.add(raw); print('mined; presses for this plan',len(d.log)-n,'older proofs valid',sum(fits(W.F,y) for y in old),'payee',B.bal(W.F),'blocks',W.n,'pruned peak (anchors, files, mint lists)',W.P.peak)
try: x.prove(p,W.F.upto(W.F.t-1),fr(99),fee=p.q['cap']+1); print('fee over cap RELEASED')
except Bad as e: print('control: fee over cap refused by the host,',e)
