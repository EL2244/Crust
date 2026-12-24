# two-world comparison: does the lock time of a cancelled plan's inputs show whether it was lent
from pairs import *
def one(w,sd,vals):
    s,A,B,C,b,c=base(sd); p,f=s.pay(A,b,lent=bool(w)); assert p['lent']==w; p['stop']=True
    for k in range(14): s.paid(A,[c,b][k%2],v=vals[k%len(vals)],gap=4)
    return chain(s),mempool(s)
def two(w,sd):
    s,A,B,C,b,c=base(sd)
    for _ in range(2): s.pay(A,b,lent=bool(w))[0]['stop']=True
    n=0
    while n<99 and not s.pay(A,b)[1]: s.go(); n+=1
    return n
for la in (0,1):
    for nm,g in (('one cancel, small sends',lambda w,sd:one(w,sd,[20])),('one cancel, mixed sends',lambda w,sd:one(w,sd,[20,700,300,900])),('two cancels, wait',two)):
        d=0
        for sd in range(1,9):
            v=[]
            for w in (0,1): W.setR(lockall=la); v.append(g(w,sd))
            d+=v[0]!=v[1]
        print('3E for all' if la else '2E / 3E',nm,'differ',d,'of 8',v if nm[:3]=='two' else '')
