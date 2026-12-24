"""Two-hint equations, sizes, step errors and the rank of the row opening."""
from math import comb,log2
import random
random.seed(1)
bad=0;sol=0
for v in range(4096):
    a=[v>>i&1 for i in range(5)];b=[v>>(5+i)&1 for i in range(5)];h=v>>10&1;g=v>>11
    b0,b1,b2,b3,b4=b
    E=[a[0]+b0+b2+b4+g+b1*(b2+b3)+b4*(b1+b3+g),a[1]+b0+b1+b3+h+b4*(b0+h)+b3*(b1+g),a[1]+a[2]+b0+b2+b3+b4+h+b0*(b4+b1+g)+b3*(b1+b4),a[3]+b0+b2+b3+g+b0*b4+b1*(b2+g),a[4]+b1+b3+b4+h+b0*(b1+b3+h),h+b0*b2+b3*b2,g+b1*b3+b4*b2]
    z=all(e%2==0 for e in E);ok=h==b2*(b0+b3)%2 and g==(b1*b3+b2*b4)%2 and all(b[i]==(a[i]+(a[(i+1)%5]+1)*a[(i+2)%5])%2 for i in range(5))
    bad+=z!=ok;sol+=z
print('two-hint equations: mismatches',bad,'solutions',sol)
bad=0
for v in range(32):
    a=[v>>i&1 for i in range(5)];b=[(a[i]+(a[(i+1)%5]+1)*a[(i+2)%5])%2 for i in range(5)]
    bad+=any(a[i]!=(b[i]+(b[(i+1)%5]+1)*(b[(i+2)%5]+(b[(i+3)%5]+1)*b[(i+4)%5]))%2 for i in range(5))
print('inverse formula mismatches',bad)
print('cells',27*(5*18+7)+217+16+128+163+1,'padded elements',9+24+4+2+14+30+46+4+30,'stub bytes',14*32+32+16+4)
for nm,n,ts,k,g,paths in(('main',640,19,84,7,168),('faster',576,13,80,5,232)):
    tp=64-ts
    e=max(comb(64-x,ts)*comb(111+x,tp)/(comb(64,ts)*comb(n-64,tp)) for x in range(65))
    print(nm,'bytes',16*(163+129)+132+112*k+16*20+16*112+32*ts+(528+k)*tp+32*paths,
          'first step %.1f bits, last step %.1f, with grinding %.1f'%(8*k-log2(comb(n,177)),-log2(e),g-log2(e)))
# the last query: share of point sets whose paths fit, in the trees of columns/params.h (eight trees for the plain points and eight for the seeded ones)
W=400   # entry j of a table counts the j-subsets of leaves, with those that need s path digests in digit s
def join(a,b,t):return [sum(a[i]*b[j-i] for i in range(max(0,j-len(b)+1),min(j,len(a)-1)+1)) for j in range(min(t,len(a)+len(b)-2)+1)]
def forest(arities,t):
    f=[1<<W,1]   # a node with no opened leaf is one digest
    for a in arities+'8':
        h=[1]
        for _ in range(int(a)):h=join(h,f,t)
        f=[1<<W]+h[1:]
    return f[t]
for nm,n,ts,g,paths,plain,seeded in(('main',640,19,7,168,'22233','24'),('faster',576,13,5,232,'444','42')):
    tp=64-ts;c=forest(plain,tp)*forest(seeded,ts);share=sum(c>>W*s&(1<<W)-1 for s in range(paths+1))/(comb(n-64,tp)*comb(64,ts))
    new=[(64-i)/64 for i in range(ts)]+[(n-64-i)/(1<<(n-65).bit_length()) for i in range(tp)];d=[1]+[0]*64   # 240 words draw the points by rejection
    for _ in range(240):d=[d[i]*(1-new[i] if i<64 else 1)+(d[i-1]*new[i-1] if i else 0) for i in range(65)]
    p=share*d[64]/2**g
    print(nm,'share of point sets that fit %.3f, words run out 2^%.0f, mean tries %.0f, all 2^32 nonces fail 2^-%.2g'%(share,log2(sum(d[:64])),1/p,-2**32*log2(1-p)))
print('largest step %.1f bits, steps 2-15 summed %.1f, simulation event %.1f'%(128-log2(46),128-log2(7+6+8+4+8+14+30+46+1+4+30+1+6+14),128-log2(42)))
blocks=2+2*64+3*112+112*84//16+128+163+1+576   # salt, column seeds, three mask tops, top of the mask row, masks, pads, last mask, leaf salts
print('counter mode on',blocks,'blocks %.1f bits, unopened leaves %.1f per query'%(129-2*log2(blocks),128-log2(576)))
first=32+384+32+32   # code id, statement, parameters, root; then 13 digests and the two kept messages, and the nonce
fields=[32]*4+[32]+[32]*3+[16]+[32]*5+[36]
print('BLAKE3 blocks if each query holds the whole stub so far:',sum(-(-(first+sum(fields[:i]))//64) for i in range(16)),'absorbed from scratch,',-(-(first+sum(fields))//64)+16,'at most with the common prefix kept')
J=4*(640+2)
print('collision term of the batching bound reaches 1/2 at: ordered %.1f bits, unordered %.1f'%((126-log2(J+9))/2,(126-log2(16*J+9*256))/2))
print('96-byte mask row adds',12*(112+45),'bytes; log2 notes per era %.2f'%log2(32*128*5**7*2))
for calls,stub,x in((328,1412,256),(508,500,384),(608,500,384)):   # the light proof's places, and the largest counts in run.out
    print('block proof of 2^18 calls and 1.50 MB:',2**18//calls,'proofs of',calls,'calls keep %.0f bytes each, %.0f with the statement'%(stub+1.5e6/(2**18//calls),x+stub+1.5e6/(2**18//calls)))
# row-opening rank over GF(2^16), independent weight rows
EX=[0]*131070;LG=[0]*65536;x=1
for i in range(65535):
    EX[i]=EX[i+65535]=x;LG[x]=i;x<<=1
    if x>>16:x^=0x1100b
m=lambda a,b:EX[LG[a]+LG[b]] if a and b else 0
pw=lambda a,k:EX[LG[a]*k%65535]
def rank(M):
    r=0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None:continue
        M[r],M[p]=M[p],M[r];iv=EX[65535-LG[M[r][c]]]
        for i in range(r+1,len(M)):
            if M[i][c]:
                f=m(M[i][c],iv);M[i]=[u^m(f,w) for u,w in zip(M[i],M[r])]
        r+=1
    return r
for t in range(5):
    k=32;r,s=random.randrange(1,65536),random.randrange(1,65536)
    B=[[0]*k if i in(0,1,31) else [random.randrange(65536) for _ in range(k)] for i in range(32)];M=[]
    for i in(0,1,31):
        j,p=divmod(i,8)
        for c in range(k):
            h1=[0]*7;h2=[0]*15
            for j2 in range(4):
                h1[j-j2+3]^=B[8*j2+p][c]
                for p2 in range(8):h2[p-p2+7]^=m(pw(r,j+3-j2),B[8*j2+p2][c])
            y=[0]*k;y[c]=m(pw(r,j),pw(s,p));M.append(h1[:3]+h1[4:]+h2[:7]+h2[8:]+y)
    print('trial',t+1,'row rank',rank(M),'of',20+k)
