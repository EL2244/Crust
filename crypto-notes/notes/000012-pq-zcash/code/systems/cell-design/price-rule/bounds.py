# The price rule of the cell design (A.9), in exact integers.
# e is the load counter, bm the minimum price, Bc the cap on cells per block, and W = 64*Bc.
import random
BLOCK_S=75  # assumed seconds a block
def b(e,bm,W):
    q,r=divmod(e,W); return (bm<<q)*(W+r)//W
def emax(bm,W):
    q=0
    while (bm<<(q+1))<2**36:q+=1
    return q*W
def seam(x,bm,W):  # the load counter that starts a new branch, after price x
    if x<=bm: return 0
    q=(x//bm).bit_length()-1
    return min(emax(bm,W), q*W + -(-x*W//(bm<<q)) - W)
# bad counts states that violate a bound; w counts counterexamples to four tighter bounds, which are not claimed
cnt=0; bad=0; w={'56':0,'64':0,'d8':0,'u8':0}
def chk(bm,Bc,es):
    global cnt,bad
    W=64*Bc; M=emax(bm,W)
    for e in es:
        if e>M or e<0: continue
        cnt+=1
        x=b(e,bm,W); up=lambda k:b(min(M,e+k*Bc),bm,W); dn=lambda k:b(max(0,e-k*Bc),bm,W)
        u8,d8,u48,u64=up(8),dn(8),up(48),up(64)
        bad+=not (bm<=x<2**36 and b(e+1,bm,W)>=x
            and up(1)-x<=x//64+1
            and u8-x<=x//8+1 and x-d8<=x//8+1
            and u48<=2*x and 4*u48<7*(x+1)
            and u64<=2*x+1 and dn(64)==max(bm,x//2))
        if u8-x>x//8: w['u8']+=1
        if x-d8>x//8: w['d8']+=1
        if up(56)>2*x: w['56']+=1
        if u64>2*x: w['64']+=1
for bm in list(range(8,40))+[4000,4001,2**35-1,2**35,2**36-1,2**34,2**34+1]:
    for Bc in [1,2,3,5,7]:
        chk(bm,Bc,range(0,emax(bm,64*Bc)+1))
random.seed(1)
for _ in range(4000):
    bm=random.randrange(8,2**random.randrange(4,37)); Bc=random.choice([9833,29516,15000,7174445,21523352,random.randrange(1,2**32)]); W=64*Bc;M=emax(bm,W)
    chk(bm,Bc,[random.randrange(M+1) for _ in range(100)]+[random.randrange(M//W+1)*W+d for d in range(-20,20)])
print('states searched:',cnt)
print('states that violate a bound of A.9:',bad)
print('counterexamples to tighter bounds, which A.9 does not claim:')
print('  rises by at most floor(b/8) in 8 blocks:',w['u8'])
print('  falls by at most floor(b/8) in 8 blocks:',w['d8'])
print('  stays at most 2b for 56 blocks:',w['56'])
print('  stays at most 2b for 64 blocks:',w['64'])
# branch changes: the closed form gives the least counter, and the price stays within its bounds
n=0; bad=0
for _ in range(300000):
    bm=random.randrange(8,2**random.randrange(4,37)); Bc=random.choice([1,2,3,9833,7174445,random.randrange(1,2**32)]); W=64*Bc;M=emax(bm,W)
    x=random.choice([random.randrange(8,2**random.randrange(4,37)), min(2**36-1,max(8,(bm<<random.randrange(0,33))+random.randrange(-2,3)))])
    lo,hi=0,40*W
    while lo<hi:
        m=(lo+hi)//2
        if b(m,bm,W)>=x: hi=m
        else: lo=m+1
    e=seam(x,bm,W); y=b(e,bm,W)
    bad+=not (e==min(M,lo) and y>=bm and 2*y>x and y<=max(bm,x+x//W+1))
    n+=1
print('branch changes searched:',n)
print('branch changes that violate a bound:',bad)
print('ternary block trees (keyed-data mode): depth, cap on cells, transactions per second at half the cap, bits of price*W, bits of the load counter')
for d in (9,10,13,14,15,16):
    Bc=(3**d-16)//2; W=64*Bc
    print(' ',d,Bc,round(Bc/2/BLOCK_S,1),((2**36-1)*W).bit_length(), (32*W).bit_length())
# What it costs to drive the price up: fill every block, paying at the oldest or the newest anchor,
# until the fees reach 21e14 base units or the price its maximum. The miner's share is not deducted.
print('cost of filling every block; the braces give the fees paid after 64, 256 and 512 blocks')
for bm,Bc in ((4000,9833),(8,9833),(2000,15000),(8,1),(4000,100)):
  for lag in ('oldest','newest'):
    W=64*Bc;M=emax(bm,W);E=[0]*64;c=0;t=64;rep={}
    while c<21e14 and E[-1]<M:
        h=-(-(t-64)//8)*8 if lag=='oldest' else (t-11)//8*8
        c+=Bc*2*b(E[h],bm,W); E.append(min(M,E[-1]+Bc)); t+=1
        if t-64 in(64,256,512): rep[t-64]=c
    print('  b_min',bm,'cap',Bc,lag,'anchor: blocks',t-64,'price',b(E[-1],bm,W),'at top',E[-1]==M,'fees',c,rep)
