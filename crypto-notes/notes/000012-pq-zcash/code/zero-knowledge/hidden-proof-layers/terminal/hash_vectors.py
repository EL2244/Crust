# hash_vectors.py R input < lines of 'terminal h' : h against hashlib (24 rounds) and a plain Keccak-p[1600, R] sponge (rate 136, D = 0x1F); that code is tied to hashlib at 24 rounds and to RFC 9861's TurboSHAKE256 vector of the empty message
import sys,hashlib
ro=lambda v,n:(v<<n|v>>64-n)%2**64;L=[(i%5,i//5) for i in range(25)]
def rc(t,r=1):
    for _ in range(t):r=r<<1^r//128*0x171
    return r&1
RC=[sum(rc(j+7*i)<<2**j-1 for j in range(7)) for i in range(24)];O=[0]*25;x,y=1,0
for t in range(24):O[x+5*y]=(t+1)*(t+2)//2%64;x,y=y,(2*x+3*y)%5
def kp(a,R):
    for k in RC[24-R:]:
        c=[a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20] for x in range(5)]
        a=[ro(a[x+5*y]^c[x-1]^ro(c[x-4],1),O[x+5*y]) for x,y in L];a=[a[(x+3*y)%5+5*x] for x,y in L]
        a=[a[x+5*y]^~a[(x+1)%5+5*y]&a[(x+2)%5+5*y] for x,y in L];a[0]^=k
    return a
def sp(m,R):
    m=bytearray(m+b'\x1f'+bytes(-(len(m)+1)%136)); m[-1]^=128; a=[0]*25
    for o in range(0,len(m),136): a=kp([x^int.from_bytes(m[o+8*i:o+8*i+8],'little') if i<17 else x for i,x in enumerate(a)],R)
    return b''.join(x.to_bytes(8,'little') for x in a[:8]).hex()
print('plain = hashlib at 24 rounds',all(sp(bytes(range(n%256))*3,24)==hashlib.shake_256(bytes(range(n%256))*3).hexdigest(64) for n in (0,1,45,46,200)),'| 12 rounds, empty message:',sp(b'',12)[:32],'= RFC 9861 prefix',sp(b'',12).startswith('367a329dafea871c7802ec67f905ae13'))
R=int(sys.argv[1]); d=open(sys.argv[2],'rb').read()
for l in sys.stdin:
    n,t,h=l.split(); n=int(n); t=int(t,16).to_bytes(8,'little'); m=d[:n]+t[:7] if t[4]%16==3 else t+d[:n]; print('h',R,n,sp(m,R)==h,hashlib.shake_256(m).hexdigest(64)==h if R==24 else '(hashlib has no TurboSHAKE256)')
