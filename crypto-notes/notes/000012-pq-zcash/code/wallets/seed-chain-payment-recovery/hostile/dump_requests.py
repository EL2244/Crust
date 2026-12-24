# writes request files rqLEDGER_K.bin for fuzz.c into the working directory
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../writer')
from wallet import *
for ledger in(2,1):
    setup(ledger=ledger); a,b=Acct(b'payer'),Acct(b'payee'); C=Chain(); ha=Host(a); o=pubout(a,0,10**9,b's'); C.add(outs=[o]); k=0
    def go(p):
        global k
        press(p); C.add([form(p,p.b+(p.b&1))]); open('rq%d_%d.bin'%(ledger,k),'wb').write(a.avk+a.vr+p.rq); k+=1; [C.add() for _ in range(18)]
    [C.add() for _ in range(20)]; s=[b.addr(i)[0] for i in range(70)]
    go(ha.send(C,[],b'1',pub=o[0])); go(ha.send(C,[(s[0],50000,b'hi')],b'2')); go(ha.send(C,[(s[0],60000,b'a')],b'3')); go(ha.send(C,[(s[0],80000,b'x'),(s[1],90000,b'y')],b'4',outs=[(0,7000,Z)]))
    go(ha.send(C,[(y,50000,b'w') for y in s[2:66]],b'5')); go(ha.send(C,[(y,50000,b'w') for y in s[2:66]],b'6'))
