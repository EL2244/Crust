# random hold / refuse / cancel / bump / fork scripts, two worlds differing in one secret of one request; first difference in the mempool + chain view
import sys,os,random,collections
from multiprocessing import Pool
from pairs import *
CF=dict(g=7,Plow=0,names=400,rows=8)   # wide name window, no wait on low numbers
_blk=S.blk
S.blk=lambda s,par,fs=():_blk(s,par,list(fs)+([W.advb(random.Random(par.id+bytes([len(fs)])),par,lambda p:[],lambda p:b'')] if par.l>0 else []))
def world(sec,w,sd,N=46):
    s=S(sd,n=3,mints=6); A,B,C=s.w; b,c,d=B.issue(),C.issue(),B.issue(); s.paid(A,b); s.paid(A,c); s.paid(C,d,gap=P.fin+1+sd%9)
    R=lambda *k:random.Random(repr((sd,)+k)); star=R('s').randrange(4); Q={}; V=[]; seen={}; pend=[]; na=0
    def show(i,f,why=''):
        if not f: V.append((s.tip.l,i,None,why)); return
        ws=words(f); V.append((s.tip.l,i,(len(f.pairs),len(f.memo),f.memo[1],f.fee,f.e,f.anc.l,tuple(sorted(collections.Counter(seen[x] for x in ws if x in seen).items()))),why))
        for x in ws: seen.setdefault(x,len(V))
    def ask(i):
        q=Q[i]; p=q['w'].pay(i,q['ad'],q.setdefault('v',R('v',i).choice([20,300,700]))*bool(q['ad']),s.g,lent=q['lent'],text=W.mktext(i) if q['ad'] else None)
        if isinstance(p,str):
            if p!='paid': pend.append(i); show(i,None,p)
            return
        q['p']=p; q['f']=q['w'].form(p,2); q['fee']=2; show(i,q['f'],'new')
    out=lambda:[i for i,q in Q.items() if q.get('f') and q['f'].txid not in {f.txid for x in s.tip.path for f in x.forms} and not q.get('x') and i not in pend]
    for t in range(N):
        r=R(t); op=r.choices(['ask','mine','retry','cancel','void','bump','fork','tick','long'],[5,4,2,1,1,1,1.5,2,.4])[0]; o=out()
        if op=='ask':
            i=100+na; u=r.random(); q=dict(w=A,ad=b if u<.5 else c if u<.7 else B.issue() if u<.8 else d,lent=r.random()<.3)
            if q['ad'] is d: q['w']=C
            if na==star:
                q.update(w=A,ad=b)
                if w: q.update(dict(payee=dict(ad=c),acct=dict(w=C,ad=d),lent=dict(lent=not q['lent']),void=dict(ad=None))[sec])
            Q[i]=q; na+=1; ask(i); continue
        if op in('retry','cancel','void','bump') and o:
            i=r.choice(o); q=Q[i]
            if op=='bump': q['fee']+=1; f=q['w'].form(q['p'],min(q['fee'],9)); show(i,f,'bump'); q['f']=f or q['f']
            else:
                q['p']['stop']=True
                if op=='retry': ask(i)
                elif op=='void': q['ad']=None; ask(i)
                else: q['x']=1
            continue
        if op=='fork':
            k=r.randrange(1,P.fin+1); old=[f for x in s.tip.path[s.tip.l-k+1:] for f in x.forms if hasattr(f.plan,'debt')]; s.fork(k,[f for f in old if R(t,f.plan.debt).random()<.5]); s.sync()
        elif op=='mine': s.mine([Q[i]['f'] for i in o if R(t,i).random()<.6]); s.sync()
        else: s.go(1 if op=='tick' else P.E)
        V.append(('blk',s.tip.l,sum(len(x.forms) for x in s.tip.path),''))
        for i in out():
            q=Q[i]
            if not Block(s.tip,0).ok(q['f']):
                f=q['w'].form(q['p'],min(q['fee'],9)); show(i,f,'reproof')
                if f: q['f']=f
                else: q['p']['stop']=True; pend.append(i)
        pp=list(pend); pend.clear()
        for i in pp: ask(i)
    return V,star
def cause(a,b):
    if a[0]=='blk' or b[0]=='blk' or a[:2]!=b[:2]: return 'order %s|%s'%(a[3],b[3])
    if not a[2] or not b[2]: return '%s|%s'%((a[3],b[3]) if a[3]!=b[3] else (a[3]+' refused','ok'))
    n=['n','len','first','fee','e','anc','share']; return a[3]+':'+','.join(x for x,u,v in zip(n,a[2],b[2]) if u!=v)
def job(z):
    sec,sd=z; v=[]
    try:
        for w in(0,1): W.setR(**CF); v.append(world(sec,w,sd)[0])
    except Exception as e: return 'ERR '+repr(e)[:60]
    d=next((k for k,(x,y) in enumerate(zip(*v)) if x[:3]!=y[:3]),None)
    return 'same' if d is None else cause(v[0][d],v[1][d])
if __name__=='__main__':
    with Pool(int(os.environ.get('JOBS','1'))) as pl:
        for sec in ('payee','acct','lent','void'): print(sec,dict(collections.Counter(pl.map(job,[(sec,sd) for sd in range(1,41)])).most_common()),flush=True)
