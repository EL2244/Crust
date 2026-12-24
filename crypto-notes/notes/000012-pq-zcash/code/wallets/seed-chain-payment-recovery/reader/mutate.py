# row-level negatives on real bytes, both ledgers: every byte flipped and spans spliced in up to three rows of each shape, other rows; feeds and file rows mutated
from sync import *
import random
for ledger in (1,2):
    setup(lgE=6,lag=15,lgL=8,ledger=ledger); r=random.Random(1); L.seed(C.c_uint64(5)); C.c_int.in_dll(L,'JF').value=6; n=Node()
    for h in range(48): n.add(raw=junk(h+10,6,r.choice((0,2,3,3,4,7,9,20,40,100)),r.choice((4000,50000))) if h>12 else [],mints=[H(1,N(h))]*(h%3==0))
    R=Reader([d.Acct(b'x')]); Q.openmax=1e9; R.sync(blank(16),Server(n)); sv=Server(n); fr=S(b''.join(n.front(24)),1056); st=flagst([(n.unit(k)['c'],n.unit(k)['n']) for k in range(3)],3); U=[R.unit(0,sv,k,lambda h:n.bl[h]['hdr'],fr,st,1) for k in (3,4)]; u=U[0]; row=lambda u,i:n.unit(u['k'])['A'][u['pl']['A'][i]*RW:u['pl']['A'][i+1]*RW]
    ok=sum(bool(R.good(u,i,row(u,i))) for i in range(u['n'])); fl=ot=0; t=t2=0; seen={}
    for i in range(u['n']):
        g=(u['c'][i].ty,u['c'][i].lgc); seen[g]=seen.get(g,0)+1; y=row(u,i)
        if seen[g]<4:
            for p in range(len(y)): t+=1; fl+=bool(R.good(u,i,y[:p]+bytes([y[p]^1<<r.randrange(8)])+y[p+1:]))
            for _ in range(3000): a,b,w=r.randrange(len(y)),r.randrange(len(y)),r.choice((32,64,256)); z=bytearray(y); o=row(u,r.randrange(u['n'])) if r.random()<.5 else y; z[a:a+w]=o[b:b+w].ljust(w,b'\0'); z=bytes(z[:len(y)]); t+=1; fl+=z!=y and bool(R.good(u,i,z))
        for v in U:
            for j in r.sample(range(v['n']),20): t2+=1; ot+=(v['k'],j)!=(u['k'],i) and bool(R.good(u,i,row(v,j).ljust(len(y),b'\0')[:len(y)]))
    lp=0; F=sv.feed(3); op=sv.opening(3) if ledger==1 else b''
    for _ in range(20000):
        j=r.choice((0,1,2,2,2,3,4) if ledger==1 else (0,1,2,2,2,3)); x=list(F)+[op]; y=bytearray(x[j]); p=r.randrange(len(y)); m=r.random()
        if m<.7: y[p]^=1<<r.randrange(8)
        elif m<.85: del y[p:p+r.choice((1,32))]
        else: y[p:p]=bytes(r.choice((1,32)))
        x[j]=bytes(y); sv.feed=lambda k:(x[0],x[1],None if j==4 else x[2],x[3]); sv.opening=lambda k:x[4]; R.dn['open']=0; st=V(L.st_new())
        try: v=R.unit(0,sv,3,lambda h:n.bl[h]['hdr'],S(b''.join(n.front(24)),1056),st,0); lp+=1; bad=bytes(v['c'])[:48*v['n']]!=bytes(u['c'])[:48*u['n']] and j!=4 or v['roots']!=u['roots'] or v['n']!=u['n']; seen['pass',j,bad]=seen.get(('pass',j,bad),0)+1
        except Void: pass
        L.st_free(st)
    f=mkfile(S(Z+r.randbytes(32*5000)+bytes(1400)),5000,Z,0); cap=f['cap'].ljust(8192,b'\0'); fo=sum(L.file_check(f['H'][i*RW:i*RW+RW],I8(i),I8(5000),cap) for i in range(f['nr'])); fb=sum(L.file_check((lambda y:y[:p]+bytes([y[p]^4])+y[p+1:])(f['H'][i*RW:i*RW+RW]),I8(i),I8(5000),cap) for i in (0,7,f['nr']-1) for p in range(RW))+sum(L.file_check(f['H'][:RW],I8(i),I8(5000),cap) for i in range(1,f['nr']))
    print('ledger',ledger,'true rows good',ok,'of',u['n'],'; changed rows good',fl,'of',t,'; other rows good',ot,'of',t2,'; changed feeds pass',lp,'of 20000',seen,'; file rows',fo,'of',f['nr'],'changed',fb,flush=True)
