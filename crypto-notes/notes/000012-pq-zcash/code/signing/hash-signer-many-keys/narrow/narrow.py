# narrow.py: the narrow set of Section 4 on the package blake3. Test keys only.
# It is the signer of recursive-hash-signer.md, Section 2, with these changes: chain ends, leaves and nodes have 16 bytes; a digest gives 64 digits from 128 bits and a slack digit,
# of sum 70; a leaf hashes 59 ends, then the other 6; there are 28 FORS trees, hashed as 13 and 15; the message digest has the index in bytes 0-7, the test bits in byte 8
# and the leaves in bytes 9-36; a value that is a chain end is sent in 16 bytes.
import struct; from blake3 import blake3
V,D,K,HS=65,70,28,[5,5,6]*4; BASE=[min(max(V*(2*j+1)//(2*D)-7,0),V-15) for j in range(D)]
ID=blake3(b'pq-sig-narrow'.ljust(16,b'\0')+b'test chain'.ljust(32)+bytes([V,15,D,8,K,12]+HS).ljust(22,b'\0')+bytes([8,24,59,13,4,1,16]).ljust(10,b'\0')+bytes(BASE)).digest()
ad=lambda s,l=0,r=0:s+16*l+(r<<14); calls=tries=0
def H(P,a,w,m,n=16): global calls; calls+=-(-(16+len(m))//64); return blake3(P+ID+struct.pack('<QQ',a,w)+m).digest(n)
La=lambda k,a,w,m,n,o=0:blake3(struct.pack('<QQ',a,w).ljust(32,b'\0')+m.ljust(32,b'\0')+struct.pack('<Q',1),key=k).digest(n,seek=o)
def walk(P,a,l,i,x,p,q):   # from position p down to q
    for p in range(p-1,q-1,-1): x=H(P,a,ad(1,l,p),x+(1<<i).to_bytes(16,'little'),24 if p else 16)
    return x
leaf=lambda P,a,l,e:H(P,a,ad(2,l,1),H(P,a,ad(2,l),b''.join(e[:59]))+b''.join(e[59:]))
def digits(P,a,l,M,c): y0,y1=struct.unpack('<QQ',H(P,a,ad(4,l)+(c<<32),M)); d=[(y0>>i&1)+2*(y1>>i&1) for i in range(64)]; return d+[D-sum(d)]
def windowed(d):
    s=0
    for i,x in enumerate(d):
        s+=x
        if x and not 0<=i-BASE[s-1]<15: return False
    return True
def delta(P,R,c,m): global calls; calls+=1; return blake3(P+ID+R[:8]+struct.pack('<II',8,c)+R[8:]+m).digest(64)
def fold(L,pos,node):   # path and the pair below the root
    p=b''; j=0
    while 1:
        p+=L[pos>>j^1]
        if len(L)==2: return p,L[0]+L[1]
        j+=1; L=[node(j,q,L[2*q]+L[2*q+1]) for q in range(len(L)//2)]
def starts(k,a,l): s=La(k,a,ad(9,l),b'',24*V); return [s[24*i:24*i+24] for i in range(V)]
def tree(k,P,a,l): h=HS[l]; b=a>>h<<h; return fold([leaf(P,b+j,l,[walk(P,b+j,l,i,x,3,0) for i,x in enumerate(starts(k,b+j,l))]) for j in range(1<<h)],a-b,lambda j,q,m:H(P,(b>>j)+q,ad(3,l,j),m))
def keys(seed): k=La(seed,0,ad(11),ID,64); return k[:32],k[32:],La(seed,0,ad(11,0,1),ID,32)
def public(seed): k,_,P=keys(seed); return H(P,0,ad(3,0,HS[0]),tree(k,P,0,0)[1],32)
half=lambda P,I,t:H(P,I,ad(7),b''.join(t[:13]))+H(P,I,ad(7,0,1),b''.join(t[13:]))
def sign(seed,m):
    global tries; k,k2,P=keys(seed)
    for t in range(1<<24):
        R=La(k2,0,12,m,24,64*(t>>8)); d=delta(P,R,t&255,m)
        if not d[8]: break
    g=P+R+struct.pack('<I',t&255); I=int.from_bytes(d[:8],'little'); T=[]; tries=[t+1,0]
    for i in range(K):
        s=La(k,I,ad(10,0,1024*i),b'',24*256); J=d[9+i]; p,x=fold([H(P,I,ad(5,0,1024*i+j),s[24*j:24*j+24]) for j in range(256)],J,lambda j,q,m:H(P,I,ad(6,j,1024*i+q),m)); g+=s[24*J:24*J+24]+p; T.append(x)
    M=half(P,I,T)
    for l in range(11,-1,-1):
        c=next(c for c in range(1<<24) if 0<=(a:=digits(P,I,l,M,c))[-1]<4 and windowed(a)); tries[1]+=c+1; p,M=tree(k,P,I,l)
        g+=struct.pack('<I',c)+b''.join(walk(P,I,l,i,x,3,a[i]) for i,x in enumerate(starts(k,I,l)))+p; I>>=HS[l]
    return g
def verify(vk,m,g):
    global calls; calls=1; P=g[:32]; d=delta(P,g[32:56],int.from_bytes(g[56:60],'little'),m); I=int.from_bytes(d[:8],'little'); q=[60]; T=[]
    def nx(n): q[0]+=n; return g[q[0]-n:q[0]]
    def up(x,j,h,node):
        for z in range(h):
            s=nx(16); M=s+x if j>>z&1 else x+s
            if z+1<h: x=node(z+1,j>>z+1,M)
        return M
    if d[8]: return False
    for i in range(K): T.append(up(H(P,I,ad(5,0,1024*i+d[9+i]),nx(24)),d[9+i],8,lambda j,u,M:H(P,I,ad(6,j,1024*i+u),M)))
    M=half(P,I,T)
    for l in range(11,-1,-1):
        a=digits(P,I,l,M,int.from_bytes(nx(4),'little'))
        if not 0<=a[-1]<4: return False
        M=up(leaf(P,I,l,[walk(P,I,l,i,nx(24 if a[i] else 16),a[i],0) for i in range(V)]),I,HS[l],lambda j,u,M:H(P,u,ad(3,l,j),M)); I>>=HS[l]
    return q[0]==len(g) and H(P,0,ad(3,0,HS[0]),M,32)==vk
