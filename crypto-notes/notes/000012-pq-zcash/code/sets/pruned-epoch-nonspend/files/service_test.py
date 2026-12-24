# service_test.py SERVICE : files of the service against a plain recomputation (Keccak-p from FIPS 202), rows and checks, then child proofs on real files.
# Needs the environment LR, CS (format of the child).
import subprocess as S,struct,sys,random,os
sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.abspath(__file__))+'/../../../shared/keccakf.py'))
from keccakf import keccak_rounds
kp=lambda a:keccak_rounds(a,12,12)
def H(k,d,kind,a=0,D=0x2b):
    m=k+d.ljust(128,b'\0')+(a+(kind<<48)).to_bytes(7,'little')+bytes([D|128])+bytes(32); return b''.join(v.to_bytes(8,'little') for v in kp([int.from_bytes(m[8*i:8*i+8],'little') for i in range(25)]))
def record(P,tags,prev,w,lo):
    z=[bytes(32)]+sorted(tags,key=lambda x:x[::-1])+[b'\xff'*32]*4; l=[b''.join(z[3*a:3*a+4]) for a in range(len(tags)//3+1)]
    D=next(d for d in range(1,30) if 4**d>=len(l))
    for h in range(D):
        if h: l=[b''.join(l[i:i+4]) for i in range(0,len(l),4)]
        l=[H(P,x,5 if h else 4)[:32] for x in l]
    return H(prev,b''.join(l),0,a=w+(lo<<24),D=0x2c)[:32]
if sys.argv[1]=='vectors':   # records that Lean's record_vectors checks
    w=lambda n:n.to_bytes(32,'little')
    for n in 0,5,12,13: print(n,hex(int.from_bytes(record(w(7),[w((i+1)*0x9E3779B97F4A7C15**4%2**256) for i in range(n)],w(99),7,6),'little')))
    sys.exit()
rb=random.Random(1).randbytes; P=rb(32); p=S.Popen([sys.argv[1],P.hex()],stdin=S.PIPE,stdout=S.PIPE)
def q(op,*a):
    p.stdin.write(op+struct.pack('<I',len(a))+b''.join(struct.pack('<I',len(x))+x for x in a)); p.stdin.flush()
    s,_,n=struct.unpack('<BII',p.stdout.read(9)); return s,[p.stdout.read(struct.unpack('<I',p.stdout.read(4))[0]) for _ in range(n)]
print('words, record equal, absent, listed, damaged row refused, drop, open after drop')
for n in (0,1,11,12,47,48,200,1000):
    tags=[rb(32) for _ in range(n)]; gs=[rb(32) for _ in range(8)]; prev=rb(32)
    r=q(b'f',struct.pack('<II',7,6)+prev,b''.join(tags))[1][0]; c=lambda g,d=0:(lambda y:q(b'c',r,g,y[:20]+bytes([y[20]^d])+y[21:]))(q(b'r',r[:32],g)[1][0])
    print(n,r[:32]==record(P,tags,prev,7,6),all(c(g)[1][0][0]>0 for g in gs),all(c(g)[1][0][0]==0 for g in tags),all(c(g,1)[0]==1 for g in gs),q(b'd',r[:32])[0],q(b'o',r[:32])[0])
# op h: a one-word chain of 20 files, two runs; the last case reads a listed word
def cf(k,w):
    M=2**32-1; m=[w]+[0]*15; v=list(struct.unpack('<8I',k))+[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0,0,32,10]; ro=lambda x,n:(x>>n|x<<32-n)&M
    for r in range(7):
        for i,(a,b,c,d) in enumerate([(0,4,8,12),(1,5,9,13),(2,6,10,14),(3,7,11,15),(0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14)]):
            for j,(s,t) in enumerate(((16,12),(8,7))): v[a]=v[a]+v[b]+m[2*i+j]&M; v[d]=ro(v[d]^v[a],s); v[c]=v[c]+v[d]&M; v[b]=ro(v[b]^v[c],t)
        m=[m[i] for i in (2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)]
    return struct.pack('<8I',*[v[i]^v[i+8] for i in range(8)])
K=[rb(32) for _ in range(3)]; R=[]; c=bytes(32)
for w in range(20): R.insert(0,q(b'f',struct.pack('<II',w,w)+c,rb(32*w*w)+(cf(K[2],w) if w==9 else b''))[1][0]); c=R[0][:32]
def run(k,n):
    o=k
    for i,r in enumerate(R[:n]): g=cf(k,19-i); y=q(b'r',r[:32],g)[1][0]; o+=r+bytes([max(q(b'c',r,g,y)[1][0][0]-1,0)])+y
    return o
print('child proofs of two runs: (key, files, key, files), status, bytes; key 2 is listed in its eleventh file')
for a in ((0,20,1,3),(2,10,0,1),(2,11,0,1)): s,o=q(b'h',c,run(K[a[0]],a[1]),run(K[a[2]],a[3])); print(a,s,[len(x) for x in o])
