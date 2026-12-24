# instance.py K out seed e p re_1..re_n b_1..b_n : made-up statement and witness; out.stm, out.wit, out.prt (ports, computed apart). FORM=1 also writes out.form, a transaction on a chain that all seeds share (eras of 16 blocks, lag 2, life 4)
import sys,os,random,struct,subprocess,tempfile,shutil
from Crypto.Hash import TurboSHAKE256 as TS
K,out,seed=int(sys.argv[1]),sys.argv[2],int(sys.argv[3]); R=random.Random(seed); rb=R.randbytes; FORM=os.environ.get('FORM'); RF=random.Random(K) if FORM else R
e,p,*x=map(int,sys.argv[4:]); N=len(x)//2; re,b=x[:N],x[N:]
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
O=os.environ.get('OPENSSL','openssl');ALG=os.environ.get('ALG','SLH-DSA-SHAKE-128f');pid=RF.randbytes(31);m=rb(32);d=tempfile.mkdtemp()
ssl=lambda a:subprocess.run([O,*a.split()],cwd=d,check=True)
ssl(f'genpkey -algorithm {ALG} -pkeyopt hexseed:{rb(48).hex()} -out k');ssl('pkey -in k -pubout -outform DER -out p')
vk=open(d+'/p','rb').read()[-32:];uw,k,nu,th=rb(64),rb(32),rb(32),rb(32);kd=h(2,h(1,vk,w=32),uw)
I=[];lv={R.getrandbits(39):rb(57)+le(5|1<<48,7) for _ in range(5)}
for i in range(N):
    o=dict(bl=rb(32),nk=rb(32),rcm=rb(32),a0=rb(32),j=R.randrange(2),v=R.getrandbits(49),s=bytes(32),b=b[i],pos=b[i]<<29|R.getrandbits(29)) if re[i] else dict(bl=bytes(32),nk=bytes(32),rcm=bytes(32),a0=bytes(32),j=0,v=0,s=rb(32),b=e,pos=0)
    cm=h(7,h(6,o['rcm'],h(5,h(3,o['bl'],kd),h(4,o['nk'],pid))),o['a0']+le(o['j'],1)+pid,o['v'])[:57];c=cm+le(1<<48,7);kx=xo(h(8,o['nk'],c),h(9,o['rcm'],c))[:32]
    o['wr']=xo(k,xo(h(20,kx,nu,i+1),h(21,o['bl'],nu,i+1))) if re[i] else rb(32);o['z'],o['c']=(kx,c) if re[i] else (o['s'],bytes(64))
    if re[i]: lv[o['pos']]=cm+le(o['b']|1<<48,7)
    I.append(o)
rt,pa=tree(lv,39,23,bytes(64));E=file([]);F=[file([RF.getrandbits(255)|1 for _ in range(RF.randrange(12))]) if f<e else E for f in range(K)]
fee=R.randrange(1,9999);cap=fee+R.randrange(99);w=cap+R.getrandbits(40);v1=[R.getrandbits(48) for _ in range(N-1)];l=R.getrandbits(24)
if FORM: v1[0]=sum(o['v'] for o in I)-sum(v1[1:])-w;l=16*e+2+11*p
vb=sum(o['v'] for o in I)-sum(v1)-w;lm=l+R.randrange(99);ow=[rb(64) for _ in I];idw=b'\1'+rb(31) if vb<0 else bytes(32)
D=h(15,h(15,ow[0],le(w)+le(cap)+le(lm)),idw,1)
for i in range(N):D=h(14,D,I[i]['c'],i+1)
B=h(13,th,D,N);a=le(name(B),32);vo=[w-fee]+v1;cm=[z(h(7,ow[j],a+le(j,1)+pid,vo[j])[:57]) for j in range(N)]
y=[[h(11-re[i],I[i]['z']+pid,I[i]['c'],e+t) if t<=p else bytes(64) for i in range(N)] for t in range(2)];nf=b''.join(le(name(y[t][i]),32) if t<=p else bytes(32) for t in range(2) for i in range(N))
if FORM:      # a transaction without transparent parts, whose digest is the message
    memo=rb(1168);head=bytes([N,0])+le(vb)+le(1,4)+le(len(memo),2)+le(l,4)+le(fee);c1=b''.join(c[:57] for c in cm[1:]);t=z(pid,32)+head[10:14]+head[:10]+bytes(6)+c1+head[14:16]+memo+a
    m=TS.new(data=t+bytes(-(len(t)+8)%136)+le(len(t)|16<<51,7),domain=0x1F).read(32);open(out+'.form','wb').write(head+c1+a+memo+cm[0][:57]+nf[:32*N*(1+p)])
open(d+'/m','wb').write(m);ssl(f'pkeyutl -sign -rawin -inkey k -in m -out s -pkeyopt hexcontext-string:{pid.hex()} -pkeyopt deterministic:1');sig=open(d+'/s','rb').read();shutil.rmtree(d)
open(out+'.stm','wb').write(struct.pack('<6I3Q',N,K,e,p,l,0,fee,max(vb,0),max(-vb,0))+z(pid,32)+m+a+idw+rb(96)+nf+b''.join(cm)+rt+b''.join(f[0] for f in F))
W=vk+uw+sig+k+nu+th+le(w)+le(cap)+le(lm)+b''.join(ow)+b''.join(map(le,vo))
for i,o in enumerate(I):
    W+=struct.pack('<4I2Q',re[i],o['j'],o['b'],0,o['v'],o['pos'])+o['bl']+o['nk']+o['rcm']+o['s']+o['a0']+o['wr']+(pa(o['pos']) if re[i] else bytes(64*39))
    for f in range(K):W+=(F[f] if f>=o['b'] else E)[1](name(h(10,o['z']+pid,o['c'],f)),int(f>=o['b']))
open(out+'.wit','wb').write(W);open(out+'.prt','wb').write(b''.join(y[0]+y[1])+B+nu+b''.join(o['wr'] for o in I)+xo(sig,h(22,k,n=17088)))
