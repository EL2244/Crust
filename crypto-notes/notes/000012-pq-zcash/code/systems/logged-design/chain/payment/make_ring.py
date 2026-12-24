# make_ring.py K out seed n e p t real births.. : a made-up ring of n actions, written apart from the C code
import sys,os,random,struct
from Crypto.Hash import TurboSHAKE256 as TS
from Crypto.Cipher import AES
from chain_id import Gr
out=sys.argv[2]; K,seed,N,e,p,t,re,*bs=map(int,sys.argv[1:2]+sys.argv[3:]); R=random.Random(seed); rb=R.randbytes; ev=lambda k,d=0:int(os.environ.get(k) or d)
C6,FL,TN=ev('C6'),ev('FL_'),ev('TN_'); C=(N+1)//2; t=min(t,C); RR=min(C,max(t,2)+seed%2)
z=lambda s,n=64:s.ljust(n,b'\0'); le=lambda v,n=8:v.to_bytes(n,'little'); xo=lambda a,c:bytes(u^v for u,v in zip(a,c)); num=lambda s:int.from_bytes(s,'little'); J=b''.join
hl=lambda t,d,w,n=64:TS.new(data=d+bytes(-(len(d)+8)%136)+le(w|t<<51,7),domain=0x1F).read(n); h=lambda t,a,c=b'',w=0,n=64:hl(t,z(a)+z(c),w,n); sub=lambda k,w=0:k<<40|w
def name(y): v=num(h(12,y)[:32]); return le(v&-2|~v>>1&1,32)
def tree(lv,d,tag,pad,w=0):
    L=[dict(lv)];P=[pad]
    for j in range(d): L.append({i>>1:h(tag,L[j].get(i&~1,P[j]),L[j].get(i|1,P[j]),w+j+1) for i in L[j]});P.append(h(tag,P[j],P[j],w+j+1))
    return L[d].get(0),lambda i:J(L[j].get(i>>j^1,P[j]) for j in range(d)),P[d]
MX=2**256-1;fl=lambda k:h(24,le(k[0],32)+le(k[1],32),le(k[2],32)+le(k[3],32))
def file(ns,f=None):      # one true top at place x among random ones
    k=[0]+sorted(ns)+[MX]*3;r,pa,pd=tree({j:fl(k[3*j:3*j+4]) for j in range(len(ns)//3+1)},FL,25,fl([MX]*4)); x=((ev('LIVE') or R.randrange(TN)+1)-1)*(f is not None)
    def rd(y,lv): g=max(i for i in range(len(k)) if k[i]<y);j=g//3;return struct.pack('<4I',lv,g%3,j,x)+J(le(v,32) for v in k[3*j:3*j+4])+pa(j)
    return pd+bytes(8)+le(x+1)+z(rb(64*x)+r,64*TN)+(bytes(136) if f is None else le(f|1<<32|FL<<40|x+1<<48)+bytes(64)+rb(64)),rd
def mul(a,b,n=128):
    if n==8:
        r=0
        for i in range(8): r^=a*(b>>i&1)<<i
        for i in range(14,7,-1): r^=(r>>i&1)*0x11b<<i-8
        return r
    n//=2;a1,a0=divmod(a,1<<n);b1,b0=divmod(b,1<<n);lo,hi=mul(a0,b0,n),mul(a1,b1,n);return lo^hi|(mul(a0^a1,b0^b1,n)^lo^hi^mul(hi,0x21 if n==8 else 1<<n//2,n))<<n
hk=lambda M,v,n:J(le(__import__('functools').reduce(int.__xor__,(mul(num(M[16*j+i:][:16]),num(v[i:i+16])) for i in range(0,len(v),16))),16) for j in range(n))
Fk=lambda k,n:AES.new(k,AES.MODE_ECB).encrypt(J(struct.pack('<4I',j&1,j>>1&1,j>>2,0) for j in range(n)))
pid=open('pid.bin','rb').read(31); hm=open('mu.bin','rb').read()
pl=sorted(R.sample(range(16),t)); S=[(rb(32),rb(64)) for g in range(C)]; lv={x:h(31,b'',w=sub(3,x)) for x in range(16)}      # seats: (key, upgrade word); the first t are members
for x,(a,r) in zip(pl,S): lv[x]=h(2,h(1,le(1)+Fk(a,3)[:47],w=56),r)
rp,pp,_=tree(lv,4,31,b'',sub(2)); hv=rb(64); kd=h(31,rp,hv,sub(1,2**t-1)); I=[]; lv={R.getrandbits(40):rb(62)+le(8197,2) for _ in range(5)}
for i in range(2*C):
    r=re>>i&(i<N); b=bs[i%len(bs)]; o=dict(re=r,bl=rb(32),nk=rb(32),rcm=rb(32),a0=rb(32),j=R.randrange(256),v=r*R.getrandbits(49),s=rb(32) if i<N else bytes(32),b=b if r else e,pos=r*(b<<30|R.getrandbits(30)))
    cm=h(7,h(6,o['rcm'],h(5,h(3,o['bl'],kd),h(4,o['nk'],pid))),o['a0']+le(o['j'],1)+pid,o['v'])[:62]; c=cm+le(4096,2); o['z'],o['c']=(xo(h(8,o['nk'],c),h(9,o['rcm'],c))[:32],c) if r else (o['s'],bytes(64))
    if r: lv[o['pos']]=cm+le(b+4096,2)
    o['y']=[h(11-r,o['z']+pid,o['c'],e+d) if d<=p else bytes(64) for d in(0,1)]; o['ow'],o['vo']=(rb(64),R.getrandbits(45)) if i<N else (bytes(64),0); I.append(o)
rt,pa,_=tree(lv,40,23,bytes(64)); E=file([]); F=[file([R.getrandbits(254)*4+1 for _ in range(R.randrange(40))],f) if f<e else E for f in range(K)]
fee=R.randrange(1,9999); I[1]['vo']+=max(0,sum(o['v'] for o in I)-2**50)//2; I[0]['vo']+=max(0,sum(o['v'] for o in I)-2**50)//2; vb=sum(o['v']-o['vo'] for o in I)-fee; l=e*32768+512+R.randrange(999)+30000*p; lm=l+R.randrange(99); tp=b'\1\1'+rb(38)+b'\0' if vb<0 else b'\0\0\1'+rb(52); idw=z(tp[2:40],63)+b'\1' if vb<0 else bytes(64)
G=[]; sm=ac=0; cn=2**t-1
for g in range(C):
    a,b=I[2*g:2*g+2]; w=a['vo']+fee*(g<1); cap=(fee+R.randrange(99))*(g<1); os_=b'' if g else a['ow']; sm=(sm+a['v']+b['v']-b['vo']-w-vb*(g<1))%2**64; pe=1<<pl[g] if g<t else 0; ac|=pe; cn>>=pe>0
    D=h(14,h(14,h(15,h(15,os_,le(w)+le(cap)+le(lm)),idw,1),a['c'],1),b['c'],2); th=rb(32)+le(sm)+le(ac|cn<<16); G.append(dict(nu=le(w)+le(cap)+le(lm),os=os_,D=D,th=th,pe=pe,B=h(13,th,h(14,D,kd,3),N|g<<12)))
assert sm==0; A=[name(x['B']) for x in G]; al=[h(31,hl(31,J(A),sub(4,C)),w=sub(4,1<<39|g))[:32] for g in range(C)]; cm=[h(7,o['ow'],al[i//2]+le(i%2,1)+pid,o['vo'])[:62] for i,o in enumerate(I)]
pt=[rb(R.randrange(300)) for i in range(N)]; fm=lambda d,k,n:hl(31,d,sub(0,k<<38|n),32); ex,br=l+50,b'a toy branch, 32 bytes of a name'; la=[fm(x,0,len(x)) for x in pt]; d=z(pid,32)+br+le(N|RR<<16,4)+le(vb%2**64)+fm(le(ex)+tp,1,len(tp))+J(A)+J(cm[1:N])+J(la); m=hl(16,d,len(d),32)
core=struct.pack('<3I32sqQH',N|RR<<16,l,ex,br,vb,fee,len(tp))+tp+J(A)+J(cm[1:N])+J(le(len(x),4)+y for x,y in zip(pt,la))+cm[0]+J(name(o['y'][d]) for d in range(p+1) for o in I[:N]); zid=rb(32)*C6; nr=Gr('nr',z(pid,32))
for f in range(e): r=F[f][0]; nr=Gr('nr',le(f,4)+nr+Gr('rec',r[-136:]+r[80:80+64*num(r[72:80])]))
W=lambda x,d:open(out+x,'wb').write(d); W('.core',core); W('.rt',rt+z(zid,32)); W('.tab',J(f[0] for f in F[:e])); W('.seat',J(x[0] for x in S)); ty=rb(32)
for g,x in enumerate(G):
    q=I[2*g:2*g+2]; y=G[g-1]; k,nu,ke=rb(32),rb(32),rb(32); vk=z(Fk(S[g][0],3)[:47],48) if g<RR else bytes(48); f0=g<1; rx=y['th']+y['D']
    st=struct.pack('<6I3Q',2,K,e,p,l,N|g<<12,fee*f0,max(vb,0)*f0,max(-vb,0)*f0)+z(pid,32)+m+A[g]+idw+al[g]+A[g-1]+ty+Gr('nx',core+rt+zid)+nr+J(name(o['y'][d]) if d<=p else bytes(32) for d in(0,1) for o in q)+z(cm[2*g])+z(cm[2*g+1])+rt+z(zid,32)+z(le(RR))
    w=vk+S[g][1]+k+nu+x['th'][:32]+x['nu']+J(o['ow'] for o in q)+J(le(o['vo']) for o in q)+ke+x['th'][32:40]+rp+hv+(ps:=pp(pl[g]) if g<t else rb(256))+le(x['pe'])+le(2**t//2-1)+rx
    for o in q: w+=struct.pack('<4I2Q',o['re'],o['j'],o['b'],0,o['v'],o['pos'])+o['bl']+o['nk']+o['rcm']+o['s']+o['a0']+bytes(32)+(pa(o['pos']) if o['re'] else bytes(2560))+J((F[f] if f>=o['b'] else E)[1](num(name(h(10,o['z']+pid,o['c'],f))),int(f>=o['b'])) for f in range(K))
    sw=rp+x['th'][:32]+x['nu']+J(o['bl']+o['nk']+o['rcm']+o['z']+o['a0']+le(o['v']|o['b']<<51|o['re']<<63)+o['ow']+le(o['vo']|o['j']<<51) for o in q)+x['th'][32:]+rx+hv+vk+S[g][1]+ps+k+le(x['pe']|2**t-1<<16,16)
    pr=J(o['y'][d] for d in(0,1) for o in q)+x['B']+y['B']+nu*C6+C6*(xo(bytes(64)+sw,h(22,ke,nu,1,1600))+bytes(8))+xo(Fk(k,7),hk(hm,vk,7))
    W('.%d.hd'%g,st); W('.%d.wit'%g,w)
    if g==ev('G'): W('.stm',st+J(f[0] for f in F)); W('.wit',w); W('.prt',pr)
