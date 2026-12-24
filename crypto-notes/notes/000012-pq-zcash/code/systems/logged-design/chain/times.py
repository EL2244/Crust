# times.py proofs|merging|cache STAGE K : sizes and one-core times on real proofs, in a late epoch of full size with 38 subroots an epoch. times.sh runs it
#   proofs   48 fresh reference payments: group proof, approval proof, their checks and a relay's whole admission; uploads of shared accounts
#   merging  merge proofs made alone, and the tree over 16, 75 and 910 payments (second stage)
#   cache    makes the 910 releases that merging reads, on THR processes
import os,sys
part,stage,K=sys.argv[1:4]; os.environ.update(BR='0:%s:%s'%(stage,K),REAL=os.environ.get('REAL','lan')); sys.argv[1:]=[]
exec(open(os.path.dirname(os.path.abspath(__file__))+'/blocks.py').read().split("say('REAL'")[0])
span=lambda v,u=1e3:'%.3g / %.3g / %.3g'%(u*min(v),u*md(v),u*max(v))
few=os.environ.get('FEW')      # FEW=1: 12 payments, and no tree of 910
n=(13 if few else 49) if part=='proofs' else 910
notes=fund(2*n+32); payee=[d.addr(0,5) for d in D_]
pay=lambda i:H[i%8].pay(W.F,[(payee[(i+1)%8],1000+i,b'x')],fr(i),ins=notes[i%8][i//8*2:i//8*2+2])[0].wire()
tag='stage %d, K %s:'%(2-P.Q,K)
if part=='proofs':
    pay(n-1); pf.CNT.clear()      # the first call builds tables
    R=[pay(i) for i in range(n-1)]; c=dict(pf.CNT); r=rrel(R[0])
    say(tag,'bytes: group proof',len(r.b[0]),'approval proof with rk',len(r.ab[0])+112,'upload less memos',len(R[0])-len(r.f.cols[4])+7)
    say(tag,'least / median / most: group proof s',span(c['leaf1'],1),'(mean %.3g)'%(sum(c['leaf1'])/len(c['leaf1'])),'| approval proof ms',span(c['approve']))
    t=[]; pf.CNT.clear()
    for b in R: a=time.time(); r=rrel(b); native(W.P,[r.f]); bare(r).check(W.P); t.append(time.time()-a)
    say(tag,'ms: Check of the group proof',span(pf.CNT['check']),'| of the approval proof',span(pf.CNT['apcheck']),"| a relay's whole admission (parse, rules 1-3, both Checks, Tie)",span(t))
    for t_,m in((2,3),(3,5))*(int(K)==256):      # shared accounts
        roster,ds,tau=found('s%d'%t_,t_,[Device(G('member',t_,i)) for i in range(m)]); W.mine([join([H[0].pay(W.F,[(ds[0].addr([roster,0],1,tau[0]),10**6,b'')],fr('to',t_))[0]])]); W.mine(n=BACK)
        r=Host(0,roster,ds).pay(W.F,[(payee[1],7,b'')],fr('from',t_),sg=tuple(range(t_)))[0]; say(tag,'%d of %d: actions'%(t_,m),r.f.n,'upload less memos',len(r.wire())-len(r.f.cols[4])+7)
else:
    R=list(map(rrel,pmap(lambda i:cached(i,lambda:pay(i)),range(n))))
if part=='merging':
    merge(W.F,join(R[:4])); pf.CNT.clear(); size={}
    for i in range(0,48,4):      # a four-slot proof over four payments, then a one-slot proof over it, each on roots of its own
        o=merge(W.F,join(R[i:i+4])); q=merge(W.F,o,ty=3)
        for k,x in('four',o),('one',q): size.setdefault(k,[]).append(len(x.tops[0].body)); robj(x.wire()).check(W.F); size.setdefault(k+' check',[]).append(pf.CNT['nd_check'][-1])
    for k,ty in('four',2),('one',3): say(tag,k+'-slot merge proof: mean bytes',sum(size[k])//len(size[k]),'| least / median / most: proving s',span(pf.CNT['merge%d.1'%ty],1),'| Check ms',span(size[k+' check']))
    for m in(16,75,910)[:3-bool(few)]:
        pf.CNT.clear(); a=sum(cpu()); o=merge(W.F,join(R[:m])); t=sum(cpu())-a; q=merge(W.F,o,ty=3); u=sum(cpu())-a-t; memo=sum(len(r.f.cols[4])-7 for r in R[:m])
        say(tag,m,'payments:',sum(len(x.nodes()) for x in o.tops),'merge proofs, core-seconds %.2f (%.3f a payment), one-slot top %.2f more'%(t,t/m,u),'| MB less memos: releases %.2f, merged %.3f, with the one-slot top %.3f'%((sum(len(r.wire()) for r in R[:m])-memo)/1e6,(len(o.wire())-memo)/1e6,(len(q.wire())-memo)/1e6))
