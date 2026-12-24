# product.py A.c B.c id out.c [A.w B.w out.w] : product of two circuit files. One 'one'; x of A in M_1..4, x of B in K_0..3 of block 0 (words 176..179); all other words disjoint
import sys,struct,array
def rd(p):
    v=array.array('Q',p); o=8; S=[]
    for s in range(64):
        n,e=v[o:o+2]; pt=v[o+2:o+2+n]; o+=2+n; S.append([[tuple(v[o+4*j:o+4*j+4]) for j in range(a,b)] for a,b in zip([0,*pt],pt)]); o+=4*e
    assert o==len(v) and v[6]==1 and v[1]==0; return v[:8],S
def prod(a,b,id):
    F=rd(a),rd(b); (h,_),(g,_)=F; kb=min(h[4],g[4]); N=h[2],g[2]; t=h[5],g[5]; o=array.array('Q',[id,0,sum(N),max(h[3],g[3]),kb,sum(t),1,sum(N)]); cl=lambda c:(c>>5,min(c%32//3,1)+(c%32>3)+(3<c%32<16 and c%32!=8))
    for x,S in F: assert x[5]>0 and not {e[0] for s in S for r in s for e in r}&{167,173,174,175,184,185,186,187},'block 0 real or id named'
    for x,S in F: assert all((e[0]>>8)+((1<<x[4])-1)*(k<32 and e[0]>>8>=x[5])<x[2] for k,s in enumerate(S) for r in s for e in r),'a constraint leaves its file'
    def ren(i,e,d):
        b,w=e[0]>>8,e[0]&255
        if b==0 and (168<=w<173 if i else 176<=w<180): return (w+7*(w>168) if i else t[0]<<8|w-7,*e[1:])   # B's one and x; A's K words take the freed M_1..4
        return ((t[0]*i+b if b<t[i] else t[1-i]+(N[0]-t[0])*i+b+d)<<8|w,*e[1:])
    for s in range(64):
        R=[]
        for i,(x,S) in enumerate(F):
            n=max(len(S[k]) for k in range(64) if cl(k)==cl(s)); assert (s>31 or len(S[s])==n) and (cl(s)[1]<3 or n==0)   # sides of one row share an index
            R+=[[ren(i,e,d<<kb) for e in r] for r in S[s]+[[]]*(n-len(S[s])) for d in range(1<<x[4]-kb if s<32 else 1)]
        o.extend([len(R),sum(map(len,R))]); c=0
        for r in R: c+=len(r); o.append(c)
        for r in R:
            for e in r: o.extend(e)
    return o.tobytes()
def wit(a,b,id,x,y):  # headers of the two files, one witness of each
    h=struct.unpack_from('<8Q',a),struct.unpack_from('<8Q',b); z=x[:56]+struct.pack('<Q',id)+x[64:80]+y[24:56]+x[112:],y[:24]+x[80:112]+y[56:]
    return b''.join(z[i][8*g[3]*k:8*g[3]*(k+1)].ljust(8*max(h[0][3],h[1][3]),b'\0') for u in(0,1) for i,g in enumerate(h) for k in range(g[5]*u,g[5-3*u]))
if __name__=='__main__':
    a=sys.argv; A,B=[open(x,'rb').read() for x in a[1:3]]; open(a[4],'wb').write(prod(A,B,int(a[3])))
    if a[5:]:
        f,k,u=open(a[5],'rb'),open(a[6],'rb'),open(a[7],'wb'); L=[8*x[2]*x[3] for x in(array.array('Q',A[:64]),array.array('Q',B[:64]))]
        while len(x:=f.read(L[0]))and len(y:=k.read(L[1])): u.write(wit(A,B,int(a[3]),x,y))
