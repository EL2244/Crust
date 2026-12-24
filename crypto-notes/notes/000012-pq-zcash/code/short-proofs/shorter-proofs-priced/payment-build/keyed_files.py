# keyed_files.py: a late-keyed file by stock TurboSHAKE256 calls on two blocks; only the nine public lanes come from a plain permutation
import struct,os
FL=int(os.environ.get("FL_",12))
from Crypto.Hash import TurboSHAKE256 as TS
le=lambda v,n=8:v.to_bytes(n,'little'); M=2**64-1; MX=2**256-1
def kp(a):
    s=1
    for r in range(24):
        x=0
        for j in range(7): x^=(s&1)<<(1<<j)-1; s=(s<<1^(s>>7)*113)&255
        if r<12: continue
        c=[a[i]^a[i+5]^a[i+10]^a[i+15]^a[i+20] for i in range(5)]; b=[0]*25
        for i in range(25): z=a[i]^c[(i+4)%5]^(c[(i+1)%5]<<1&M)^c[(i+1)%5]>>63; k=b"\0\1>\34\33$,\6\67\24\3\n+\31')-\17\25\b\22\2=8\16"[i]; b[i//5+(2*(i%5)+i//5*3)%5*5]=(z<<k|z>>64-k)&M
        a=[b[i]^~b[i//5*5+(i+1)%5]&b[i//5*5+(i+2)%5] for i in range(25)]; a[0]^=x
    return a
def File(ns,a,nw,xt,key,x0=0):      # x0: made-up data only, the leaves lie under entry x0 and lower entries are filler
    B=(key or b'').ljust(128,b'\0')+le(31<<51|0x9f<<56); A=struct.pack('<25Q',*kp(list(struct.unpack('<17Q',B))+[0]*8)); m=TS.new(data=B[:135],domain=0x1f).read(136); assert m==A[:136]; m=int.from_bytes(m[:128],'little'); cl=nw//8*8; el=-(-nw//8)*8
    def pl(l,j):
        r=0
        for t in range(FL+5-l,-1,-1): r=r<<2|j//a**t%a
        return r
    xw=21 if nw>42 else 16; nd=lambda *z:le(int.from_bytes(n0(*z),"little")%2**(320+xw),nw); n0=lambda d,l,j,dead=0:TS.new(data=B+le(int.from_bytes(d,'little')^m,128)+le(pl(l,j)|l<<40|dead<<48|(25 if l else 24)<<51,7),domain=0x1f).read(nw)
    k=[0]+sorted(ns)+[MX]*3; o=x0*a**FL; lf=lambda j:b''.join(le(v,32) for v in k[3*j:3*j+4]); L={o+j:nd(lf(j),0,o+j) for j in range(len(ns)//3+1)}; D=[]
    for l in range(1,FL+1):
        d={}
        for p in {j//a for j in L}: c=[L.get(a*p+i) or nd(b'',l-1,a*p+i,1) for i in range(a)]; d[p]=(b''.join(y[:cl] for y in c)+le(sum(int.from_bytes(y[cl:],'little')<<xw*i for i,y in enumerate(c)),128-a*cl)).ljust(128,b'\0')
        D.append(d); L={p:nd(v,l,p) for p,v in d.items()}
    n=max(L)+1; assert n<=xt; R=(A[128:]+le(n)+b''.join((L.get(x) or nd(b'\1',FL,x)).ljust(el,b'\0') for x in range(n))).ljust(80+el*xt,b'\0')+B[:64]
    def rd(y,lv,g=None):
        if g is None: g=max(i for i in range(len(k)) if k[i]<y)
        j=o+g//3; p=pl(0,j); return struct.pack('<4I',lv,g%3,p%4**FL,j//a**FL)+lf(g//3)+b''.join(D[l][j//a**(l+1)] for l in range(FL))
    return R,rd
