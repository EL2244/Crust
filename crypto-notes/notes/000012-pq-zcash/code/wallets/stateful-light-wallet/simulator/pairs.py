# two-world comparison: canonical views (shapes, times, equality pattern, what the coalition's keys open)
import sys,collections
from scenes import *
def words(f): q=W.parse(f); return [w for p in f.pairs for w in p]+[f.cmchg]+f.D+[e[:6] for e in q[0]]+[e[6:] for e in q[0]]+[o[:16] for o in q[2]]+[o[19:52] for o in q[2]]+[o[52:] for o in q[2]]+q[1]
def pub(fs):
    seen={}; out=[]
    for j,(t,f) in enumerate(fs):
        if not f: out.append((t,None)); continue
        ws=words(f); out.append((t,len(f.pairs),len(f.memo),f.memo[1],f.fee,f.e,f.anc.l,tuple(sorted(collections.Counter(seen[w] for w in ws if w in seen).items()))))
        for w in ws: seen.setdefault(w,j)
    return out
chain=lambda s,l0=2:pub([(b.l,f) for b in s.tip.path[l0:] for f in sorted(b.forms,key=lambda f:(len(f.memo),len(f.pairs))) if W.parse(f)])
mempool=lambda s:pub(s.rel)
server=lambda s,n:[z[1:] for z in s.srv.log if z[0]==n]
holder=lambda s,a:[(t,) for t,f in s.rel if f for o in W.parse(f)[2] if o[:16] in a[0]]
payee=lambda s,B:sorted((c['a'],c['b'].l,tuple(sorted((m,b.l) for m,b in c['seen'].items()))) for c in B.ch.values())
def base(sd,n=3): s=S(sd,n=n,mints=4); A,B,C=s.w[:3]; b,c=B.issue(),C.issue(); s.paid(A,b); s.paid(A,c,gap=P.fin+1+sd%4); return s,A,B,C,b,c
def who(w,sd): s,A,B,C,b,c=base(sd); s.paid(A,[b,c][w],2); return dict(chain=chain(s),mempool=mempool(s),serverB=server(s,'w1'),holder=holder(s,b))
def void_or_pay(w,sd): s,A,B,C,b,c=base(sd); s.paid(A,[b,None][w],v=20*(1-w)); return dict(chain=chain(s),serverA=server(s,'w0'))
def drop_next(w,sd): s,A,B,C,b,c=base(sd); s.pay(A,b); s.go(); s.paid(A,[b,c][w]); return dict(chain=chain(s),mempool=mempool(s))
def third(w,sd): s,A,B,C,b,c=base(sd); s.pay(A,b); s.pay(A,b); s.pay(A,[b,c][w]); return dict(mempool=mempool(s))
def after_open(w,sd): s,A,B,C,b,c=base(sd); d=B.issue(); s.pay(A,d); s.pay(A,[d,c][w]); return dict(mempool=mempool(s))
def cancel_next(w,sd): s,A,B,C,b,c=base(sd); p,f=s.pay(A,b); s.paid(A,c); p['stop']=True; s.paid(A,[b,c][w]); return dict(mempool=mempool(s),chain=chain(s))
def two_voids(w,sd):
    s,A,B,C,b,c=base(sd)
    for d in (91,92): s.pay(A,b,debt=d); r,fr=s.pay(A,None,0,debt=d); s.mine([fr]); s.go(3)
    s.paid(A,[b,c][w]); return dict(chain=chain(s),mempool=mempool(s),holder=holder(s,b))
def retry_late(w,sd): s,A,B,C,b,c=base(sd); p,f=s.pay(A,b,debt=91); s.go(2*P.E); p['stop']=True; s.paid(A,[b,c][w],debt=91); return dict(chain=chain(s),mempool=mempool(s))
def lent(w,sd): s,A,B,C,b,c=base(sd); s.paid(A,b,2,lent=bool(w)); s.go(3); return dict(chain=chain(s),payee=payee(s,B))
def lent_busy(w,sd): s,A,B,C,b,c=base(sd); s.pay(A,c); p,f=s.pay(A,b,lent=bool(w)); s.mine([f]); s.go(3); return dict(chain=chain(s),payee=payee(s,B))
def hits(k):
    def g(w,sd):
        s,A,B,C,b,c=base(sd); x,y=B.issue(),C.issue(); s.mine([W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=20,off=False,ad=[x,y][w])[0] for m in range(k)]); s.go(2*P.E); return dict(serverB=server(s,'w1'))
    return g
def copied(w,sd):
    s,A,B,C,b,c=base(sd); p,f=s.pay(A,[b,c][w]); e=W.parse(f)[0][[t[0] for t in f.plan.sl].index('out')]
    for _ in range(3): s.mine([W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk([e]*4+[bytes(16)],[],b''),4)]); s.sync()
    s.mine([f]); s.go(2*P.E); return dict(serverB=server(s,'w1'))
def copied_long(w,sd):
    s,A,B,C,b,c=base(sd); es=[]
    for _ in range(2): p,f=s.pay(A,[b,c][w]); es.append(W.parse(f)[0][[t[0] for t in f.plan.sl].index('out')])
    for _ in range(3*P.E): s.mine([W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk(es+[bytes(16)],[],b''),2)]); s.sync()
    return dict(serverB=server(s,'w1'))
def spoil(k):
    def g(w,sd): s,A,B,C,b,c=base(sd); p,f=s.pay(A,[b,c][w]); s.mine([f]); s.srv.spoil={f.txid}; s.go(k,B); s.srv.clear(); s.go(2*P.E,B); return dict(serverB=server(s,'w1'))
    return g
def ack(k,na):
    def g(w,sd):
        s,A,B,C,b,c=base(sd); xs=[[B.issue() for _ in range(na)],[C.issue() for _ in range(na)]][w]
        s.mine([W.hostile(None,[0],s.tip,s.g,m=0,i=0,z=0,v=20,off=False,ad=x)[0] for x in xs]); s.go(na+1)
        p,f=s.pay(A,b); s.mine([f]+[W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=20,off=False,ad=x)[0] for x in xs for m in range(1,k+1)]); s.go(8); return dict(ack=B.credit[s.cm(p)][0])
    return g
def ack_first(w,sd):
    s,A,B,C,b,c=base(sd); x=[B,C][w].issue(); y=B.issue(); p,f=s.pay(A,y); s.mine([f]+[W.hostile(None,[0],s.tip,s.g,m=0,i=i,z=0,v=20,off=False,ad=x)[0] for i in range(4)]); s.go(8); return dict(ack=B.credit[s.cm(p)][0])
def own_send(w,sd):
    s,A,B,C,b,c=base(sd); a=A.issue(); p,f=s.pay(A,b); fs=[s.pay([B,C][w],a)[1],s.pay([B,C][w],A.issue())[1]]; s.mine([f]+fs); s.go(4); return dict(ack=B.credit[s.cm(p)][0])
def mixed_pk(w,sd): # a payer pays one address's channel to another address's pk
    s,A,B,C,b,c=base(sd); x=B.issue(); y=[B,C][w].issue(); s.mine([W.hostile(None,[0],s.tip,s.g,m=0,i=0,z=0,v=20,off=False,ad=x)[0],W.hostile(None,[0],s.tip,s.g,m=1,i=0,z=0,v=20,off=False,ad=(x[0],y[1],x[2],x[3]))[0]]); s.go(3); return dict(ack=len(B.credit))
def post_len(w,sd):
    s,A,B,C,b,c=base(sd); x=[B,C][w].issue(); s.mine([W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=1,off=False,ad=x)[0] for m in range(90)]); s.go(2*P.E); B.aud=s.tip; return dict(chain=len(s.pay(B,None,0,post=True)[1].memo))
def fork_(w,sd): s,A,B,C,b,c=base(sd); p,f=s.paid(A,[b,c][w]); s.fork(4); s.mine([f]); s.go(2*P.E); return dict(serverB=server(s,'w1'),chain=chain(s))
def bump_turn(w,sd): # inputs shallow or deep; re-proof after the epoch turns
    s,A,B,C,b,c=base(sd)
    while xl(s.tip.l+4)==xl(s.tip.l-2): s.go()
    s.paid([A,B][w],C.issue()); p,f=s.pay(A,b); s.go(4); return dict(mempool=A.form(p,5) is not None)
def wipe(w,sd):
    s,A,B,C,b,c=base(sd)
    if w: A=s.wipe(0)
    else: s.go(W.R.b+1+P.fin*W.R.Wphi,A)
    s.paid(A,b,2,maybe=False); s.go(3); v=chain(s); return dict(chain=v,chain_words=[z[-1] for z in v],payee=payee(s,B),holder=holder(s,b))
def wipe_pend(w,sd):
    s,A,B,C,b,c=base(sd); s.pay(A,b); s.go(2*P.E); A=s.wipe(0); s.paid(A,[b,c][w]); return dict(chain=chain(s),mempool=mempool(s))
def clone(w,sd):
    s,A,B,C,b,c=base(sd); X=copy.deepcopy(A); s.pay(X,c); s.rel.pop(); f=s.pay(A,b)[1]; s.mine([f,s.pay(X,[b,c][w])[1]]); fs=s.tip.forms; return dict(chain=chain(s),contents=W.padreuse(fs))
def hot(w,sd): # a payer files four numbers at once; has another channel been hit since its last one?
    s,A,B,C,b,c=base(sd); x=B.issue(); hs=lambda ms:[W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=20,off=False,ad=x)[0] for m in ms]; s.mine(hs([0])); s.go(3); s.paid(A,[b,c][w]); W.R.rows=4; fs=hs([1,2,3,4]); s.mine(fs); s.go(6); return dict(ack=[B.credit[f.pairs[0][0]][0] for f in fs])
def copy_ack(w,sd): # a payer alone copies bundle Y's tags and times its own credits
    s,A,B,C,b,c=base(sd); x=B.issue(); hs=lambda ms:[W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=20,off=False,ad=x)[0] for m in ms]; s.mine(hs([0])); s.go(3); p,f=s.pay(A,[b,c][w]); es=W.parse(f)[0]
    fs=hs([1,2]); s.mine(fs+[W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk(es+[bytes(16)],[],b''),len(es))]); s.go(6); return dict(ack=sorted(B.credit[f.pairs[0][0]][0] for f in fs),serverB=server(s,'w1'))
def retry_named(w,sd): s,A,B,C,b,c=base(sd); s.pay(A,[b,c][w]); s.pay(A,b,debt=91); s.pay(A,b,debt=91); return dict(mempool=mempool(s))
def rep_addr(w,sd): # a payer forces repeats on address x; does a burst on y get in sooner iff one wallet?
    s,A,B,C,b,c=base(sd); x=[B,C][w].issue(); y=B.issue(); hs=lambda a,ms:[W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=20,off=False,ad=a)[0] for m in ms]; s.mine(hs(x,range(9))+hs(y,[0])); s.sync(); fs=hs(y,[1,2,3,4]); s.mine(fs); s.sync(); s.go(3); return dict(ack=[B.credit[f.pairs[0][0]][0] for f in fs])
PA=dict(retry_named=retry_named,rep_addr=rep_addr,hot=hot,copy_ack=copy_ack,hit2=hits(2),hit3=hits(3),hit4=hits(4),hit5=hits(5),hit6=hits(6),who=who,void_or_pay=void_or_pay,drop_next=drop_next,third=third,after_open=after_open,cancel_next=cancel_next,two_voids=two_voids,retry_late=retry_late,lent=lent,lent_busy=lent_busy,hit1=hits(1),hit8=hits(8),hit40=hits(40),copied=copied,copied_long=copied_long,
 spoil2=spoil(2),spoil_all=spoil(40),ack_1addr=ack(6,1),ack_2addr=ack(2,4),ack_first=ack_first,own_send=own_send,mixed_pk=mixed_pk,post_len=post_len,fork=fork_,bump_turn=bump_turn,wipe=wipe,wipe_pend=wipe_pend,clone=clone)
CT=dict(retry_named='keepm',rep_addr='byaddr',lent_busy='home',copy_ack='dbl hitraise',fork='prevcut',void_or_pay='ownout',retry_late='keepm',hit8='dbl',copied='pageh hitraise',spoil2='dbl',mixed_pk='ownpk',ack_2addr='dbl',ack_first='dbl',clone='psi',two_voids='deadm',cancel_next='Maddr',bump_turn='keepe')
if __name__=='__main__':
    if len(sys.argv)>2 and not set(sys.argv[2].split(','))<=set(PA): sys.exit('pairs: '+' '.join(PA))
    for n,g in PA.items():
        if len(sys.argv)>2 and n not in sys.argv[2].split(','): continue
        for fl in ['']+CT.get(n,'').split():
            d=collections.Counter()
            for sd in range(1,9):
                v=[]
                for w in (0,1): W.setR(**({fl:int(not W.DEF[fl])} if fl else {})); v.append(g(w,sd))
                for k in v[0]: d[k]+=v[0][k]!=v[1][k]
            print(n,('[flip %s]'%fl if fl else ''),' '.join('%s:%s'%(k,'same' if not c else 'DIFF%d/8'%c) for k,c in d.items()),flush=True)
