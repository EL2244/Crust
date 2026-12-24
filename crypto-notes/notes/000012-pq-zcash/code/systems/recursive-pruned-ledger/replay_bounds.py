# One z is replayed under two sets of signers, with and without hashing the signers into z (switch i_z_Q). Prints what the two forms share.
# The last case has different bounds. Without the hash its pairs repeat and only part of its memo changes, which shows the fillers.
from rule_attacks import *
CASES=(('e',(2,3,0),([0,1],[0,2])),('e',(3,4,0),([0,2,3],[1,2,3])),('sp',(3,4,0),([0,2,3],[1,2,3])),('sp',(3,4,0),([0,1,2],[0,2,3])))
for off in((),('i_z_Q',)):
    print('z does not read the signers' if off else 'z reads the signers')
    for r,ac,Qs in CASES:
        w=mk(r,off,acct=ac,memo_on=True); N=w.give(w.al,20); ad=w.bo.adr()
        a,b=[w.al.pay([(0,N)],[(ad,9,(7,))],1,z=5,Q=q) for q in Qs]; f,g=a.form(w.ch,1),b.form(w.ch,1)
        bounds=[[c.bd for c in p.cells] for p in(a,b)] if a.cells[0].wide else None
        print(' ',r,'%d of %d'%ac[:2],'signers',*Qs,'| bounds',bounds,'| cells equal',f.As==g.As,'| pairs equal',f.pairs==g.pairs,
              '| memo words shared %d of %d'%(sum(x in g.memo for x in f.memo),len(f.memo)),'| same tx',w.P.tx(f)==w.P.tx(g))
        w.mine(g)
