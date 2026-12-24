# Events on public words in random plays. view FROM TO: no word repeats, a named note shows once, a due form is not blocked;
# solvency FROM TO: no deficit with the uniqueness rules for words, ids and nonces removed.
import sys, collections
import monitor as M, search as S
from model import ncm,pmap,total
if len(sys.argv)!=4 or sys.argv[1] not in('view','solvency'): sys.exit('usage: views.py view|solvency FROM TO')
mode,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); cn=collections.Counter()
def mon(P,ch,notes=(),pending=(),forms=()):
    al=M.monitor(P,ch,notes,pending,forms); cn['states']+=1
    if mode=='solvency':
        cn['twice']+='supply.twin' in al; cn['respend']+='supply.respend' in al
        return ({'supply.cover'}&al)|({'neg'} if ch.pool<0 else set())
    ws=[x for h,f in ch.forms() for x in [y for p in f.pairs for y in p]+[f.cmx]]
    if M.dup(ws): al.add('view.repeat')
    top=len(ch)//P.E
    for N in notes:
        n=M.nfs(P,N,top)
        if sum(bool(set(p)&n) for h,f in ch.forms() for p in f.pairs)>1: al.add('view.note')
    lv={ncm(P,N):N.psi for N in notes if ch.leaf(ncm(P,N))}
    if M.dup(list(lv.values())): al.add('view.note')
    for Y in pending:
        s0,_,_=M.effects(P,Y)
        if all(ch.leaf(x.cm) and not ch.shown0(x.mk) for x in s0) and (Y.id==0 or Y.id not in ch.ids):
            cn['block owed']+=1
            if {x for p in Y.pairs for x in p}&{y for h,f in ch.forms() for p in f.pairs for y in p}: al.add('view.block')
    return al
S.monitor=mon
off=('N3','N6','V4a','V4b','V4c','V4d_rho','V4d_g','V4d_id') if mode=='solvency' else ()
def one(s):
    cn.clear(); al,_=S.walk(s,off=off,steps=60); return [x for x in al if mode!='solvency' or x in('supply.cover','neg')],dict(cn)
r=pmap(one,range(a,b)); print(mode,'walks',b-a,'alarms',dict(total(x[0] for x in r)),sorted(total(x[1] for x in r).items()))
