# Constants over GF(2^64) and size inequalities at the four full-size shapes.
def m(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a>>64:a^=(1<<64)|0x1b
    return r
def fr(a,n):
    for _ in range(n):a=m(a,a)
    return a
ph=[0xa181e7d66f5ff795,0xb973d466f5c9d0ca,0x5eed70a1716ac784,0x461f4311ebfce0da];ps=[0xb78381df676d4d1b,0xfd6b7ae67ee16d1b,0xb91a0f2e9713ec10,0xb91a0f2e9713ec11]
def tr(a):
    r=0
    for i in range(8):r^=fr(a,i)
    return r
print('GF256',all(fr(t,8)==t for t in ph+ps),'sum',ph[0]^ph[1]^ph[2]^ph[3],'Tr',all(tr(m(ps[a],m(ph[b],ph[c])))==int(a==b==c) for a in range(4) for b in range(4) for c in range(4)))
piv={}
for i in range(1,64):
    v,t=m(1<<i,1<<i)^(1<<i),1<<i
    while v:
        h=v.bit_length()
        if h in piv:v^=piv[h][0];t^=piv[h][1]
        else:piv[h]=(v,t);break
B=[1]
for i in range(63):
    v,t=B[-1],0
    while v:h=v.bit_length();t^=piv[h][1];v^=piv[h][0]
    B.append(t)
print('beta<32 in GF(2^32)',all(fr(t,32)==t for t in B[:32]),'s32(b32)',fr(B[32],32)^B[32],'x^(2^e)!=0,1',all(fr(2,e)>1 for e in range(6)))
for n,b,R,L,k,r,mu,mp in(('Pool',12,52,[(6,13,48),(5,13,16)],496,101,16,10),('Seal',11,52,[(6,14,36),(4,14,14)],496,112,16,10),('Big',17,106,[(7,11,237),(4,10,91),(4,9,32)],960,97,32,11),('Mid',14,106,[(7,12,63),(5,11,21)],640,98,32,10)):
    mJ=b+8-sum(l[0] for l in L);lm=mu.bit_length()-1;w=3<<L[-1][0];z=sum(l[0] for l in L[1:])+lm+(w-1).bit_length()+mp-lm
    print(n,k%mu==0,k<=2**mJ,2**mp>=max(k+r,k+3*mu-1,2**mJ),'words<',R<<(8-L[0][0]),'barred',(64 if R==52 else 256)+z+lm,'g,g2',k+r,k+3*mu-1,'m0<=coins',b+8-L[0][0]<=sum(l[0] for l in L[1:])+mp)
