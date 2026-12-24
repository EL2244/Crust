# Megabytes read by the stateful light wallet for the recursive design, with the table sizes of the flat design's wallet beside it. No headers.
# A 'name' is a tag or nullifier that is looked up, an 'opening' is a first contact's label and ciphertext, and a 'gap' is a path that shows absence from an epoch tree.
# Quotas and rounds follow Sections 6 and 7 of the recursive wallet. A send is one 'short session'. A long sleep and a restore count the fewest rounds that those rules allow. README.md lists them.
# Payments on the recursive design have four actions and 444 bytes. One account, 30 channels, twelve notes, three sessions a day, 20% first contacts.
from lookup_cost import *
from math import factorial
RATES=(1,6.7,10,30,100)       # payments a second
GAP=1.5                       # bits a key above log2(1/false rate) in a Rice-coded filter
# per payment: tags, indexed words, row bytes; junk: block proof, body and junk-entry bytes; history file: words a payment, node bytes, epochs a file; clear bytes a day
ASKS=15672+48+8308+24         # clear history asks an epoch, down and up: a main ask of 16 prefixes and an echo of 8 (../stateful-light-wallet/history/ask_bytes.out)
D=dict(recursive=dict(t=4,w=4,b=444,junk=(107e3,444,88),file=(4,128,1),day=3*1024*64+EP*ASKS+3e3),
       flat=dict(t=1,w=2,b=311,junk=(311e3,623,141),file=(16,256,8),day=.202e6))
PRINT=7; OPEN=1650; PAIR=64   # index entry, opening row, digest pair a block
LABELS=4096; WIDE=2**20       # labels asked by a session; after a wipe (2^18 addresses, four labels each)
def row(s,r,n,q,jb=1,tx=0): return ('get',jb*n/8,8*(D[s]['b']+tx)+64*max(ceil(log2(300*r*jb))-5,0),q)   # eight bodies with paths
def lookups(s,r,n,q,ja=0,jf=0,words=1,lp=0):
    "q = (names, openings, rows) on a table of n payments; ja, jf: junk entries and junk openings a second; lp: labels asked privately"
    p=D[s]; N=(p['t']+p['w']*words+ja/r*2)*n; jb=1+ja/r*p['junk'][2]/p['b']; f=(.2+jf/r)*n
    return reads_frac([('look',f,7,lp),('get' if lp else 'kv',f,OPEN,q[1]),('look',N,PRINT,q[0]),row(s,r,n,q[2],jb)])[0]
bits=lambda r,jf,Q,mu,T:(.2*r+jf)*T*(log2(Q/mu)+GAP)/8   # clear label filter over T seconds, mu false hits for Q labels
def session(s,r,n,q,Q,**o):
    T=n/r; jf=o.get('jf',0)
    return min([lookups(s,r,n,q,**o)+bits(r,jf,Q,.1,T)]+[lookups(s,r,n,q,lp=4+tail(u,10),**o)+bits(r,jf,Q,u,T) for u in(8,32,128,256)]+([lookups(s,r,n,q,lp=Q,**o)] if Q<5000 else []))
def epoch(s,r,k,Q=LABELS):
    "k rounds on a closed epoch's table at one server; label bits, hints and digests are read once"
    p=D[s]; n=r*E; q=(128,2,8); rs=[('kv',.2*n,OPEN,q[1]),('look',(p['t']+p['w'])*n,PRINT,q[0]),row(s,r,n,q[2])]
    return session(s,r,n,q,Q)+(k-1)*(reads(rs,True)[0]-reads(rs)[0])+4096*PAIR
def gaps(s,r,q=4): w,L,m=D[s]['file']; return reads([('file',w*r*E,L,q)])[0]/m   # private history reads an epoch
junk=lambda s,r:max(2**21-D[s]['junk'][0]-75*r*(D[s]['junk'][1]+326+40),0)/75/D[s]['junk'][2]   # entries a second that fill 2 MiB blocks
three=lambda s,r,q=(128,2,4),**o:3*session(s,r,r*76800,q,LABELS,**o)
day=lambda s,r:three(s,r)+EP*gaps(s,r)+D[s]['day']          # three sessions, with history
short=lambda s,r:lookups(s,r,r*76800,(64,0,2))+1024*PAIR
if __name__=='__main__':
    L=lambda f:' / '.join(mb(f(r)) for r in RATES); M=lambda *x:' / '.join(map(mb,x)); P=lambda t,v:print('  %-58s'%t,v,flush=True)
    pr=4096*PAIR
    for s in('recursive',):   # systems/flat-ledger-memos/prices.py prices the flat wallet with these functions
        print(s,'design, MB at',RATES,'payments a second')
        P('three sessions on 1,024 blocks',L(lambda r:three(s,r))); P('a day, witnesses in',L(lambda r:day(s,r)))
        P('a short session (64 names, 2 rows)',L(lambda r:short(s,r))); P('a day with one short session',L(lambda r:day(s,r)+short(s,r))); P('a day with two',L(lambda r:day(s,r)+2*short(s,r))); P('a day with headers',L(lambda r:day(s,r)+HEADERS)); P('a day with headers and one short session',L(lambda r:day(s,r)+HEADERS+short(s,r)))
        P("a round on an epoch's table",L(lambda r:epoch(s,r,1))); P('  each further round',L(lambda r:epoch(s,r,2)-epoch(s,r,1)))
        P('a year asleep, each table read twice',L(lambda r:Y*2*epoch(s,r,1)))
        for g in(4,8): P('private history reads a year, %d gaps'%g,L(lambda r:Y*gaps(s,r,g)))
        r=10; n=r*E; j=junk(s,r); e=D[s]['junk'][2]
        print(s,'design, MB at ten payments a second')
        P('three sessions at 256 / 512 names',M(three(s,r,(256,2,4)),three(s,r,(512,2,4))))
        P('three sessions, blocks full of junk entries / openings',M(three(s,r,ja=j),three(s,r,jf=j*e/(e+1619))))
        P('rows 4 / 8 / 16 / 64 / 256 / 1,000',M(*[lookups(s,r,768000,(0,0,x)) for x in(4,8,16,64,256,1000)]))
        P('openings 2 / 16 / 64 / 1,000',M(*[lookups(s,r,768000,(0,x,0)) for x in(2,16,64,1000)]))
        w=epoch(s,r,2,WIDE)+epoch(s,r,2)   # two servers, two rounds each, one of them with the wide search for labels
        post=reads([('get',n/30,2300,1)])[0]; own=12*(reads([row(s,r,n,1)])[0]+pr+640)
        P('restore: an epoch / the post / rows of twelve notes',M(w,post,own))
        P('restore, post 16 / 40 days old',M(*[post+own+d*EP*w for d in(16,40)]))
        P('restore with no post, a year',M(Y*w))
        audit = epoch(s, r, 2, WIDE)  # two rounds at one server, with the wide search for labels
        P('audit: an epoch / a year of chain', M(audit, Y * audit))
        P('  a day: each epoch once / a chain-year at each epoch', M(EP * audit, EP * Y * audit))
        four=lookups(s,r,n,(0,0,4))+pr; P('hiding note dates (4 rows an epoch): an epoch / a year',M(four,Y*four))
    n=365*864000/1e9
    print('history of the recursive wallet, MB a year at ten a second: clear asks %.1f, private reads %.1f, both %.0f'%(Y*ASKS/1e6,Y*gaps('recursive',10)/1e6,Y*(ASKS+gaps('recursive',10))/1e6))
    print('clear scan, GB a chain-year at ten a second: stateful wallet %.1f; scanning wallet %.0f (%.0f MB a day)'%(n*(3.2+36+8),n*2272,.864*2272))
    # a payment's id, opened down to the first 256-byte chunk of its memo: 160 bytes and a repeat's memo,
    # or that chunk and three siblings (../seed-chain-payment-recovery/reader/opening.out)
    opened = 0.8 * (160 + 96) + 0.2 * (160 + 256 + 3 * 32)
    print('the same scan checked against the headers, GB a chain-year: %.0f' % (n * opened))
    pt=lambda m,k:1-sum(exp(-m)*m**j/factorial(j) for j in range(k+1))
    print('chance that a session needs over 4 rows, by rows a day:',[(d,round(pt(d/3,4),5)) for d in(2,4,6,11)])
