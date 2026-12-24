# two-world comparison on a chain where every block also holds a stranger's bundle: shapes, shared words, waits, credit times
import collections
from pairs import *
_blk=S.blk
S.blk=lambda s,par,fs=():_blk(s,par,list(fs)+([W.advb(random.Random(par.id+bytes([len(fs)])),par,lambda p:[],lambda p:b'')] if par.l>0 else []))
HO=lambda s,ad,m,i=0,v=20,z=0:W.hostile(None,[0],s.tip,s.g,m=m,i=i,z=z,v=v,off=False,ad=ad)[0]
shape=lambda f:None if not f else (len(f.pairs),len(f.memo),f.memo[1])
def share(f,g): return None if not(f and g) else len(set(words(f))&set(words(g)))
def retry_thin_fat(w,sd): # X held, Y refused once, retry
    s,A,B,C,b,c=base(sd); s.pay(A,[b,c][w]); p,f=s.pay(A,b,debt=91); p['stop']=True; q,g=s.pay(A,b,debt=91); return dict(mempool=(shape(g),share(f,g)))
def retry_fat_thin(w,sd): # Y first, held; X on the user's word; retry of Y
    s,A,B,C,b,c=base(sd); d,e=B.issue(),C.issue(); p,f=s.pay(A,d,debt=91); W.R.word=-1; s.paid(A,[d,e][w]); W.R.word=0; q,g=s.pay(A,d,debt=91); return dict(mempool=(shape(g),share(f,g)))
def m_addr(w,sd): s,A,B,C,b,c=base(sd); p,f=s.pay(A,b); s.paid(A,c); p['stop']=True; q,g=s.pay(A,[b,c][w]); return dict(chain=shape(g),nf=len({x for y in f.pairs for x in y}&{x for y in g.pairs for x in y}),mempool=share(f,g))
def m_orphan(w,sd): # Z's note spent in Y, forked out and held
    s,A,B,C,b,c=base(sd); a=A.issue(); s.mine([HO(s,a,0,v=900)]); s.go(2)
    hide=[x[0].cm for x in A.live() if x[0].v!=900]
    for h in hide: A.gone[h]=(s.tip,b'x')
    p,f=s.pay(A,b)
    for h in hide: del A.gone[h]
    s.fork(3); s.go(3); p['stop']=True; n=0
    while n<60 and not s.pay(A,[b,c][w])[1]: s.go(); n+=1
    return dict(wait=n)
def age(w,sd): # only X mined in the window; Y held till its epoch dies
    s,A,B,C,b,c=base(sd); a=A.issue(); s.paid(C,a,gap=P.fin+1); s.paid([A,C][w],[c,a][w]); p,f=s.pay(A,b)
    while s.tip.l<=end(f.e): s.go()
    return dict(reproof=A.form(p,3) is not None)
def loan_hold(w,sd): # payee + miner: hold X, ask a lender for a repeat
    s,A,B,C,b,c=base(sd); a=A.issue(); s.paid(C,a,gap=P.fin+1); s.pay([A,C][w],[c,a][w]); p,f=s.pay(A,b,lent=True); return dict(payee=shape(f))
def home_hold(w,sd):
    s,A,B,C,b,c=base(sd); a=A.issue(); s.paid(C,a,gap=P.fin+1); s.pay([A,C][w],[c,a][w]); p,f=s.pay(A,b); return dict(payee=shape(f))
def loan_n(w,sd): # two lines of change; lent or not
    s,A,B,C,b,c=base(sd); f1=s.pay(A,b)[1]; f2=s.pay(A,C.issue())[1]; s.mine([f1]); s.go(); s.mine([f2]); s.go(3); p,f=s.pay(A,b,lent=bool(w)); return dict(chain=shape(f))
def zack(s,B,x,extra,k=2):
    fs=[HO(s,x,m) for m in range(1,k+1)]; s.mine(fs+extra); l=s.tip.l; s.sync(); s.go(6); return tuple(B.credit.get(f.pairs[0][0],(0,))[0]-l for f in fs)
def ack_mine(w,sd): s,A,B,C,b,c=base(sd); x=B.issue(); s.mine([HO(s,x,0)]); s.go(3); f=s.pay(A,[b,c][w])[1]; return dict(ack=sorted(zack(s,B,x,[f])),serverB=server(s,'w1'))
def ack_copy(w,sd): # Y never mined; a keyless copy of its entries
    s,A,B,C,b,c=base(sd); x=B.issue(); s.mine([HO(s,x,0)]); s.go(3); f=s.pay(A,[b,c][w])[1]; es=W.parse(f)[0]
    return dict(ack=sorted(zack(s,B,x,[W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk(es+[bytes(16)],[],b''),len(es))])),serverB=server(s,'w1'))
def ack_own(w,sd): s,A,B,C,b,c=base(sd); x=B.issue(); s.mine([HO(s,x,0)]); s.go(3); f=s.pay([B,C][w],None,0)[1]; return dict(ack=sorted(zack(s,B,x,[f])),serverB=server(s,'w1'))
def ack_link(w,sd): s,A,B,C,b,c=base(sd); x=B.issue(); y=[B,C][w].issue(); s.mine([HO(s,x,0)]); s.go(2); s.mine([HO(s,y,0)]); s.go(3); return dict(ack=sorted(zack(s,B,x,[HO(s,y,1)])),serverB=server(s,'w1'))
def lead_fork(w,sd): s,A,B,C,b,c=base(sd); a=A.issue(); s.paid(C,a,gap=P.fin+1); s.paid([A,C][w],[c,a][w]); p,f=s.pay(A,b); s.fork(3); s.go(3); return dict(reproof=A.form(p,2) is not None)
def fee_swap(w,sd):
    s,A,B,C,b,c=base(sd); a=A.issue(); s.paid(C,a,gap=P.fin+1); X=[A,C][w]; r,f1=s.pay(X,[c,a][w]); f2=X.form(r,4); s.mine([f1]); s.go(2); p,f=s.pay(A,b); s.fork(3,[f2]); s.go(3); return dict(reproof=A.form(p,2) is not None)
def persona(w,sd): s,A,B,C,b,c=base(sd); p,f=s.pay([A,C][w],b); return dict(payee=shape(f))
def copy_told(w,sd): # k, v, entry and opening of a told note under Z's own bundle
    s,A,B,C,b,c=base(sd); p,f=s.paid(A,b); t=[x for x in f.plan.sl if x[0]=='out'][0]; e=W.parse(f)[0][f.plan.sl.index(t)]; n=len(B.credit)
    if w: s.mine([W.advb(s.g,s.tip,lambda pl:[(t[1],t[2],1)],lambda pl:W.mk([e,bytes(16)],[],b''.join(W.parse(f)[1])))])
    else: s.mine()
    s.go(2*P.E); s.aud(B,True); return dict(credit=len(B.credit)-n,rec=len(s.rec(B)),serverB=server(s,'w1'))
def eight(w,sd):
    s,A,B,C,b,c=base(sd); s.pay(A,[b,c][w]); W.R.b=0; o=[]
    for _ in range(9): p,f=s.pay(A,b); o.append(shape(f)); s.mine([f]); s.sync()
    return dict(mempool=o)
def again(w,sd): # one number twice on x; Audit by clock is wallet-wide
    s,A,B,C,b,c=base(sd); x=B.issue(); s.mine([HO(s,x,0)]); s.go(2); s.mine([HO(s,x,1)]); s.go(2); f=HO(s,x,1,v=21); s.mine([f]); s.go(2*P.E); r=f.pairs[0][0] in B.credit; s.aud([B,C][w]); return dict(before=r,after=f.pairs[0][0] in B.credit)
def m_rival(w,sd): s,A,B,C,b,c=base(sd); p,f=s.pay(A,b); p['stop']=True; s.pay(A,c); q=s.pay(A,[b,c][w]); return dict(mempool=shape(q[1]) or q[0])
def post_hold(w,sd): s,A,B,C,b,c=base(sd); a=A.issue(); s.paid(C,a,gap=P.fin+1); s.pay([A,C][w],None,0,post=True); return dict(payee=shape(s.pay(A,b,lent=True)[1]))
def flip_back(w,sd): # q rested on a void; the fork drops the void
    s,A,B,C,b,c=base(sd); p,f=s.pay(A,b,debt=91); r,fr=s.pay(A,None,0,debt=91); s.mine([fr]); s.go(2); A.gone[fr.cmchg]=(s.tip,b'x'); q,g=s.pay(A,[b,c][w]); s.fork(3); s.go(3); return dict(reproof=A.form(q,3) is not None)
def fork_parent(w,sd): s,A,B,C,b,c=base(sd); d=B.issue(); s.paid(A,d); q,g=s.pay(A,[d,c][w]); s.fork(3); s.go(3); return dict(reproof=A.form(q,3) is not None)
def label(w,sd):
    s,A,B,C,b,c=base(sd); n=0
    for k in range(6):
        x=B.issue(); f=s.paid(A,x)[1]; X=[A,C][w]; W.R.g=0; W.R.word=-1; g=s.paid(X,x)[1]; W.R.g=2; W.R.word=0; n+=W.parse(f)[2][0][:16]==W.parse(g)[2][0][:16]
    return dict(collide=n)
def hot(w,sd): s,A,B,C,b,c=base(sd); x=B.issue(); y=[B,C][w].issue(); s.mine([HO(s,y,0)]); s.go(2); s.mine([HO(s,x,0)]); s.go(2); s.mine([HO(s,y,1)]); s.go(1); W.R.rows=8; return dict(ack=sorted(zack(s,B,x,[],5)),serverB=server(s,'w1'))
def depth(w,sd): s,A,B,C,b,c=base(sd); x=[B,C][w].issue(); s.mine([HO(s,x,0)]); s.go(2); s.paid(A,b); W.R.rows=8; s.mine([HO(s,x,2),HO(s,x,4)]); s.go(3); return dict(serverB=server(s,'w1'))
def one_hit(w,sd): s,A,B,C,b,c=base(sd); W.R.rows=8; s.paid(A,[b,c][w]); return dict(serverB=server(s,'w1'))
def repeat(w,sd): # a burst on y one session earlier forces a repeat round; x's burst rides it
    s,A,B,C,b,c=base(sd); x=B.issue(); y=[B,C][w].issue(); s.mine([HO(s,y,0),HO(s,x,0)]); s.go(3); s.mine([HO(s,y,m) for m in range(1,6)]); s.mine(); s.sync(); return dict(ack=sorted(zack(s,B,x,[],4)),serverB=server(s,'w1'))
def two_paid(w,sd): s,A,B,C,b,c=base(sd); s.paid(A,[b,c][w],2); s.go(3); return dict(serverB=server(s,'w1'))
def open_asleep(w,sd): s,A,B,C,b,c=base(sd); d=[B,C][w].issue(); s.paid(A,d,2,who=(A,)); s.go(3); return dict(serverB=server(s,'w1'))
def refork(w,sd): s,A,B,C,b,c=base(sd); p,f=s.paid(A,[b,c][w],gap=4); s.fork(4,[f]); s.sync(); s.go(3); return dict(serverB=server(s,'w1'))
def two_fee(w,sd): # hold X while Y goes; later form's n
    s=S(sd,n=3,mints=2); A,B,C=s.w; b,c,d=B.issue(),C.issue(),B.issue()
    for X,ad in((A,b),(A,c),(A,b),(C,d),(C,d)): s.paid(X,ad,gap=P.fin+1)
    s.go(sd); f=s.pay([A,C][w],[c,d][w])[1]; s.go(1); s.paid(A,b); s.mine([f]); assert f.cmchg in s.tip.leaf; s.go(P.fin+2); return dict(chain=shape(s.pay(A,b)[1]))
def refuse_next(w,sd): # Z refuses its own receipt p; next form is the account's or a stranger's
    s,A,B,C,b,c=base(sd); d=B.issue(); s.paid(C,d,gap=P.fin+1); p,f=s.pay(A,b); p['stop']=True; g=s.pay([A,C][w],[c,d][w])[1]; return dict(mempool=share(f,g))
def keep_addr(w,sd): s,A,B,C,b,c=base(sd); p,f=s.pay(A,b); p['stop']=True; g=s.pay(A,[b,c][w])[1]; return dict(mempool=share(f,g))
def two_in(w,sd): # hold two-input Y, mine X, wait fin, refuse Y
    s,A,B,C,b,c=base(sd); d=B.issue(); s.paid(C,d,gap=P.fin+1); p,f=s.pay(A,b,1500,debt=91); s.paid([A,C][w],[c,d][w],gap=P.fin+1); g=s.pay(A,b,1500,debt=91)[1]; return dict(mempool=(shape(g),share(f,g)))
def retry_fork(w,sd): s,A,B,C,b,c=base(sd); x=s.pay(A,[b,c][w])[0]; p,f=s.pay(A,b,debt=91); p['stop']=True; s.fork(3); s.go(3); g=s.pay(A,b,debt=91); return dict(mempool=(shape(g[1]) or g[0],share(f,g[1])))
def retry_fork_fat(w,sd): s,A,B,C,b,c=base(sd); d,e=B.issue(),C.issue(); p,f=s.pay(A,d,debt=91); p['stop']=True; s.fork(3); s.go(3); W.R.word=-1; s.paid(A,[d,e][w]); W.R.word=0; g=s.pay(A,d,debt=91); return dict(mempool=(shape(g[1]) or g[0],share(f,g[1])))
def wipe_next(w,sd):
    s,A,B,C,b,c=base(sd)
    if w: A=s.wipe(0)
    s.go(2); return dict(mempool=shape(s.pay(A,b,maybe=False)[1]))
def pure(w,sd): W.R.home=0; W.R.merge=0; return loan_hold(w,sd)
def pure_fin(w,sd): W.R.home=0; W.R.merge=0; W.R.Bloan=0; W.R.Pa=0; return loan_hold(w,sd)
def sweep(w,sd): s,A,B,C,b,c=base(sd); x=[A,C][w].issue(); s.mine([HO(s,x,0)]); s.go(2); s.mine([HO(s,x,1),HO(s,x,2)]); s.go(P.fin+2); A=s.wipe(0); s.go(2*P.fin+4); q=s.pay(A,b); return dict(payee=shape(q[1]) or q[0])
def smallfee(w,sd):
    s,A,B,C,b,c=base(sd); d=B.issue(); s.paid(C,d); big=max(x[0].v for x in A.live()); s.paid(A,c,v=big-60,gap=P.fin+2); s.pay([A,C][w],[c,d][w],10); return dict(chain=shape(s.pay(A,b,300)[1]))
def plant_wipe(w,sd): s,A,B,C,b,c=base(sd); x=B.issue(); s.mine([HO(s,x,0)]); s.go(2); s.mine([HO(s,x,1)]); s.go(2); f=HO(s,x,1,v=21); s.mine([f]); s.go(4); r=f.pairs[0][0] in B.credit; s.wipe(1+w); s.go(2); return dict(before=r,after=f.pairs[0][0] in s.w[1].credit)
def small_lead(w,sd): # a lapsed stopped plan's small note leads
    s,A,B,C,b,c=base(sd); a=A.issue(); d=B.issue(); s.paid(C,d); X=[A,C][w]; y=X.issue(); s.mine([HO(s,y,0,v=40)]); s.go(P.fin+2)
    hide=[x[0].cm for x in X.live() if x[0].v!=40]
    for h in hide: X.gone[h]=(s.tip,b'x')
    p,f=s.pay(X,[c,d][w]); p['stop']=True
    for h in hide: del X.gone[h]
    s.go(3*P.E); return dict(chain=shape(s.pay(A,b,300)[1]))
def unsent(w,sd):
    s,A,B,C,b,c=base(sd)
    for k in range(2*w): A.pay(70+k,b,20,s.g,text=W.mktext(k))['stop']=True
    p,f=s.paid(A,b); return dict(mempool=shape(f),m=p['m'])
for g in (retry_thin_fat,retry_fat_thin,m_addr,m_orphan,age,loan_hold,home_hold,loan_n,ack_mine,ack_copy,ack_own,ack_link,lead_fork,fee_swap,persona,copy_told,eight,again,m_rival,post_hold,flip_back,fork_parent,label,hot,depth,one_hit,repeat,two_paid,open_asleep,refork,two_fee,refuse_next,keep_addr,two_in,retry_fork,retry_fork_fat,wipe_next,pure,pure_fin,sweep,smallfee,plant_wipe,small_lead,unsent):
    d=collections.Counter(); ex=None
    for sd in range(1,9):
        v=[]
        for w in (0,1): W.setR(); v.append(g(w,sd))
        for k in v[0]: d[k]+=v[0][k]!=v[1][k]
        ex=ex or {k:(v[0][k],v[1][k]) for k in v[0] if len(str(v[0][k]))<90}
    print(g.__name__,' '.join('%s:%s'%(k,'same' if not c else 'DIFF%d/8'%c) for k,c in d.items()),ex,flush=True)
