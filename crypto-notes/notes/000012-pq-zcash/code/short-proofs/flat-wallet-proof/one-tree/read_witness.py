# read_witness.py circuit xdump defs slots records : Lemma 6 on extracted slots. Rebuilds the words of the circuit file from the hints and the layout, and tests the file's own constraints and the statement
import sys,struct,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared/flat-proof'))
from sample_circuit import compress,mul,mul3
a=sys.argv[1:]; Q=lambda p:(lambda b:struct.unpack('%dQ'%(len(b)//8),b))(open(p,'rb').read())
v=Q(a[0]); NB,kb,tb=v[2],v[4],v[5]; o=8; M={}
for t in range(64):
    n,e=v[o:o+2]; p=(0,)+v[o+2:o+2+n]; x=v[o+2+n:]; M[t]=[[(x[4*i],x[4*i+1:4*i+4]) for i in range(p[r],p[r+1])] for r in range(n)]; o+=2+n+4*e
S={int(l.split()[0]):int(l.split()[1]) for l in open(a[3])}; w=Q(a[1]); nrf,ncn=w[5:7]; W={}
for x in w[7:7+nrf]: k=x&0xffff,x>>16&255; W[k]=W.get(k,0)^S[(x>>24&0xffff)<<10|x>>40]
o=7+nrf+2800
for i in range(ncn): k=w[o+2*i]&0xffff,w[o+2*i]>>16; W[k]=W.get(k,0)^w[o+2*i+1]
D={}
for l in open(a[2]).read().split('\n')[1:]:
    if l: x=list(map(int,l.split())); D[x[0]>>7,(x[0]&127)+122]=dict(zip(x[1::2],x[2::2]))   # (block, word of the file)
copies=lambda t:range(1<<kb if t<32 else 1); at=lambda x,t,y:((x>>8)+(y if t<32 and x>>8>=tb else 0),x&255)
named={at(x,t,y) for t in M for r in M[t] for x,_ in r for y in copies(t)}|{(0,168+i) for i in range(8)}
VW=[56,57,*range(44,56),*range(64,68),None,None,None,None,58,59,60,61,62]; free={}
def hint(k):
    r=0
    for s,c in D[k].items(): r^=mul(c,free.get(s,0) if s<0 else S[s])
    return r
word=lambda b,i:hint((b,166+i)) if (b,166+i) in named else W.get((b,VW[i]),0)
bad=0; real=[b for b in range(NB) if any((b,166+i) in named for i in(1,18,19,20,21))]; out={}
for b in real:   # outputs first: a free symbol takes the value of its output
    f=word(b,1); bad+=word(b,0)!=0 or not f>>56&1 or f>>63   # the sample files fix the counter and these two flags
    out[b]=compress([word(b,i) for i in range(10,14)],[word(b,i) for i in range(2,10)],f)
    for t in range(4):
        for s in D.get((b,184+t),{}):
            if s<0: free[s]=out[b][t]
for b in real:
    bad+=sum((b,184+t) in named and hint((b,184+t))!=out[b][t] for t in range(4)); f=word(b,1)
    bad+=sum(f>>57+2*j+t//2&1 and word(b,14+t)!=word(b,(10,2,6)[j]+t) for j in range(3) for t in range(4))
for b in range(NB):
    if any((b,x) in named for x in(190,191,192)):
        X,Y,c,d,n=[word(b,i) for i in range(22,27)]; s=X+Y+(d>>1&1); bad+=(s^X^Y)&(2**64-1)!=c or s>>64!=d&1 or d>3 or n!=X&Y
def form(row,t,y):
    r=[0]*3
    for x,c in row:
        z=hint(at(x,t,y))
        for j in range(3): r[j]^=mul(c[j],z)
    return r
for t in 0,32:
    g=lambda s,r,y:form(M[t+s][r],t,y) if r<len(M[t+s]) else [0]*3
    for y in copies(t):
        bad+=sum(mul3(g(0,r,y),g(1,r,y))!=g(2,r,y) for r in range(len(M[t])))+sum(any(g(3,r,y)) for r in range(len(M[t+3])))
        for r in range(len(M[t+8])):
            c=g(8,r,y)
            for i in range(8): c=[p^q for p,q in zip(c,mul3(g(16+i,r,y),g(24+i,r,y)))]
            bad+=any(c)
x=list(struct.unpack_from('4Q',open(a[4],'rb').read(),48)); bad+=[hint((0,168+i)) for i in range(8)]!=[1,*x,v[0],0,0]
print('a witness for the file' if not bad else f'no witness: {bad} constraints fail')
