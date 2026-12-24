# instance.py K out seed [e p re0 re1 b0 b1] : made-up statement and witness; out.stm, out.wit, out.prt (ports, computed apart). FORM=1 also writes out.form, a transaction on a chain that all seeds share (eras of 16 blocks, lag 2, life 4)
import sys,os,random,struct,subprocess,tempfile,shutil
from Crypto.Hash import TurboSHAKE256 as TS
K,out,seed=int(sys.argv[1]),sys.argv[2],int(sys.argv[3]); R=random.Random(seed); rb=R.randbytes; FORM=os.environ.get('FORM'); RF=random.Random(K) if FORM else R
e,p,*x=map(int,sys.argv[4:10]) if len(sys.argv)>4 else (K,1,1,1,0,K//3); re,b=x[:2],x[2:]
z=lambda s,n=64:s.ljust(n,b'\0'); le=lambda v,n=8:v.to_bytes(n,'little'); xo=lambda a,c:bytes(u^v for u,v in zip(a,c))
def h(t,a,c=b'',w=0,n=64): return TS.new(data=z(a)+z(c)+le(w|t<<51,7),domain=0x1F).read(n)
def name(y): return int.from_bytes(h(12,y)[:32],'little')&(2**255-1)|1
def tree(lv,d,tag,pad):
    L=[dict(lv)];P=[pad]
    for j in range(d):
        n={}
        for i in L[j]: n[i>>1]=h(tag,L[j].get(i&~1,P[j]),L[j].get(i|1,P[j]),j+1)
        L.append(n);P.append(h(tag,P[j],P[j],j+1))
    return L[d][0],lambda i:b''.join(L[j].get(i>>j^1,P[j]) for j in range(d))
MX=2**256-1;fl=lambda k:h(24,le(k[0],32)+le(k[1],32),le(k[2],32)+le(k[3],32))
def file(ns):
    k=[0]+sorted(ns)+[MX]*3;r,pa=tree({j:fl(k[3*j:3*j+4]) for j in range(len(ns)//3+1)},28,25,fl([MX]*4))
    def rd(y,lv):
        g=max(i for i in range(len(k)) if k[i]<y);j=g//3;return struct.pack('<4I',lv,g%3,j,0)+b''.join(le(v,32) for v in k[3*j:3*j+4])+pa(j)
    return r,rd
O=os.environ.get('OPENSSL','openssl');RT,OM,LK=[int(os.environ[k]) for k in('RT','OM','LK')];pid=open('pid.bin','rb').read(31);m=rb(32);d=tempfile.mkdtemp()
ssl=lambda c:subprocess.run([O]+c.split(),cwd=d,check=True)
ssl(f'genpkey -algorithm SLH-DSA-SHAKE-128f -pkeyopt hexseed:{rb(48).hex()} -out k');ssl('pkey -in k -pubout -outform DER -out p')
vk=open(d+'/p','rb').read()[-32:];uw,k,nu,th=rb(64),rb(32),rb(32),rb(32);kd=h(2,h(1,vk,w=32),uw)
MU=struct.unpack('<16Q',open('mu.bin','rb').read());num=lambda s:int.from_bytes(s,'little')
def mul(a,b,n=64):
    if n==8:
        r=0
        for i in range(8): r^=a*(b>>i&1)<<i
        for i in range(14,7,-1): r^=(r>>i&1)*0x11b<<i-8
        return r
    n//=2;a1,a0=divmod(a,1<<n);b1,b0=divmod(b,1<<n);lo,hi=mul(a0,b0,n),mul(a1,b1,n);return lo^hi|(mul(a0^a1,b0^b1,n)^lo^hi^mul(hi,0x21 if n==8 else 1<<n//2,n))<<n
def pin(t,r):
    o=h(t,r+pid,n=136);L=list(struct.unpack('<17Q',o))
    for i in range(72): L[i//8]^=mul(MU[i//8-i%8+7],L[9+i%8])
    return struct.pack('<9Q',*L[:9]),o[72:104],o[104:]
hl=lambda t,d,w:TS.new(data=d+bytes(-(len(d)+8)%136)+le(w|t<<51,7),domain=0x1F).read(64)
def val(rv,v): t,ky,_=pin(5,rv);return t,(v+num(ky))%2**51
cm2=lambda ow,tv,vx,a,j:hl(7,ow+tv+a+le(j,1)+pid,vx)[:OM]
I=[];lv={R.getrandbits(39):rb(OM)+le(5,63-OM)+b'\1' for _ in range(5)}
for i in range(2):
    o=dict(bl=rb(32),nk=rb(32),rcm=rb(32),a0=rb(32),j=R.randrange(2),v=R.getrandbits(49),s=bytes(32),b=b[i],pos=b[i]<<29|R.getrandbits(29)) if re[i] else dict(bl=rb(32),nk=rb(32),rcm=bytes(32),a0=bytes(32),j=7,v=0,s=rb(32),b=e,pos=0)
    cm=h(7,h(6,o['rcm'],h(5,h(3,o['bl'],kd),h(4,o['nk'],pid))),o['a0']+le(o['j'],1)+pid,o['v'])[:OM];k1,k2=o['nk'],o['rcm']
    if RT==2: N,k1,_=pin(4,k1);P,k2,rv=pin(6,k2);cm=cm2(P+xo(h(3,o['bl'],kd)+N,h(6,k2,w=1,n=136)),*val(rv,o['v']),o['a0'],o['j'])
    c=cm+bytes(63-OM)+b'\1';kx=xo(h(8,k1,c),h(9,k2,c))[:32]
    o['wr']=xo(k,xo(h(20,kx,nu,i+1),h(21,o['bl'],nu,i+1))) if re[i] else rb(32);o['z'],o['c']=(kx,c) if re[i] else (o['s'],bytes(64))
    if re[i]: lv[o['pos']]=cm+le(o['b'],63-OM)+b'\1'
    I.append(o)
rt,pa=tree(lv,39,23,bytes(64));E=file([]);F=[file([RF.getrandbits(255)|1 for _ in range(RF.randrange(12))]) if f<e else E for f in range(K)]
fee=R.randrange(1,9999);cap=fee+R.randrange(99);w=cap+R.getrandbits(40);v1=R.getrandbits(48);l=R.getrandbits(24)
if FORM: v1=I[0]['v']+I[1]['v']-w;l=16*e+2+11*p
vb=I[0]['v']+I[1]['v']-v1-w;lm=l+R.randrange(99);ow=[rb(64),rb(64)];idw=b'\1'+rb(31) if vb<0 else bytes(32)
D=h(15,h(15,ow[0],le(w)+le(cap)+le(lm)),idw,1)
for i in range(2):D=h(14,D,I[i]['c'],i+1)
B=h(13,th,D,2);a=le(name(B),32);vo=[w-fee,v1];cm=[z(h(7,ow[j],a+le(j,1)+pid,vo[j])[:OM]) for j in range(2)]
ke=rb(32);sw=(vk+uw+k,kd)[LK]+th+le(w)+le(cap)+le(lm)+b''.join(o['bl']+o['nk']+o['rcm']+o['z']+o['a0']+le(o['v']|o['b']<<51|re[i]<<63)+ow[i]+le(vo[i]|o['j']<<51) for i,o in enumerate(I));mid=ow[0]+ow[1]+le(vo[0])+le(vo[1])+ke;end=xo(bytes(64)+sw,h(22,ke,nu,1,800))+bytes(8)
if RT==2:
    ow=[rb(208),rb(208)];rv=[rb(32),rb(32)];tx=[val(rv[j],vo[j]) for j in range(2)];P,ky,sp=pin(13,th);B=P+xo(le(w)+le(cap)+le(lm),sp)+xo(I[0]['c']+I[1]['c'],h(14,ky,w=1,n=128))
    a=le(num(hl(15,B+ow[0]+tx[0][0]+z(idw),2)[:32])&(2**255-1)|1,32);cm=[z(cm2(ow[j],*tx[j],a,j)) for j in range(2)];B+=b''.join(ow[j]+tx[j][0]+le(tx[j][1]) for j in range(2));mid=ow[0]+ow[1]+rv[0]+rv[1]+le(vo[0])+le(vo[1]);end=b''
y=[[h(11-re[i],I[i]['z']+pid,I[i]['c'],e+t) if t<=p else bytes(64) for i in range(2)] for t in range(2)];nf=b''.join(le(name(y[t][i]),32) if t<=p else bytes(32) for t in range(2) for i in range(2))
if FORM:      # a transaction without transparent parts, whose digest is the message
    memo=rb(1168);head=bytes([2,0])+le(vb)+le(1,4)+le(len(memo),2)+le(l,4)+le(fee);c1=b''.join(c[:OM] for c in cm[1:]);t=z(pid,32)+head[10:14]+head[:10]+bytes(6)+c1+head[14:16]+memo+a
    m=TS.new(data=t+bytes(-(len(t)+8)%136)+le(len(t)|16<<51,7),domain=0x1F).read(32);open(out+'.form','wb').write(head+c1+a+memo+cm[0][:OM]+nf[:32*2*(1+p)])
open(d+'/m','wb').write(m);ssl(f'pkeyutl -sign -rawin -inkey k -in m -out s -pkeyopt hexcontext-string:{pid.hex()} -pkeyopt deterministic:1');sig=open(d+'/s','rb').read();shutil.rmtree(d)
open(out+'.stm','wb').write(struct.pack('<6I3Q',2,K,e,p,l,0,fee,max(vb,0),max(-vb,0))+z(pid,32)+m+a+idw+rb(96)+nf+cm[0]+cm[1]+rt+rb(32)+b''.join(f[0] for f in F))
W=vk+uw+sig+k+nu+th+le(w)+le(cap)+le(lm)+mid
for i,o in enumerate(I):
    W+=struct.pack('<4I2Q',re[i],o['j'],o['b'],0,o['v'],o['pos'])+o['bl']+o['nk']+o['rcm']+o['s']+o['a0']+o['wr']+(pa(o['pos']) if re[i] else bytes(64*39))
    for f in range(K):W+=(F[f] if f>=o['b'] else E)[1](name(h(10,o['z']+pid,o['c'],f)),int(f>=o['b']))
open(out+'.wit','wb').write(W);open(out+'.prt','wb').write(b''.join(y[0]+y[1])+B+nu+I[0]['wr']+I[1]['wr']+xo(sig,h(22,k,n=17088))+end)
