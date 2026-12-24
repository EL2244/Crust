# five payments on each ledger: the device and the host agree byte for byte; sizes and hash calls
from wallet import *
for ledger in(2,1):
    setup(ledger=ledger); a,b=Acct(b'payer'),Acct(b'payee'); C=Chain(); ha=Host(a)
    s,fp=b.show(12345678901234567); assert (s,fp)==b.addr(12345678901234567)[:2] and len(s)==2385
    o=pubout(a,0,10**8,b's'); C.add(outs=[o],mints=[H(1,Z)])
    def run(n):
        for _ in range(n): C.add()
    def go(p):
        r=press(p); assert isinstance(r,dict),r; f=form(p,p.b+(p.b&1)); assert r['memo']==f[0].memo and r['txid']==f[0].txid(); x=C.add([f]); assert x==[None],x
        print(' ledger',ledger,'body',len(f[0].bytes()),'request',len(p.rq),'calls, comp, cached, kem',r['cnt']); run(18)
    run(20); go(ha.send(C,[],b'1',pub=o[0])); go(ha.send(C,[(s,50000,b'hi')],b'2')); go(ha.send(C,[(s,60000,b'again')],b'3')); go(Host(a).send(C,[(s[1:33]+hrof(s),70000,b'restored')],b'4'))
    s2=b.addr(7)[0]; go(ha.send(C,[(s,80000,b'x'),(s2,90000,b'y')],b'5'))
    R=Rec(b).scan(C,0,len(C.bl)); print(' payee',sorted((n['v'],n['text'].rstrip(b'\0')) for n in R.notes.values())); R=Rec(a).scan(C,0,len(C.bl)); print(' payer',[n['v'] for c,n in R.notes.items() if c not in R.spent],[(x[0],x[2],len(x[3])) for x in R.hist])
