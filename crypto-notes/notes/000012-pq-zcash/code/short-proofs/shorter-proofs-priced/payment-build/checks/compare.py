# compare.py SEED (by run.sh model) : signatures and keyed files of model.py (unkeyed files of instance.py) through the rows (librows.so: fill and all equations); verdicts compared with the model's verifiers
import sys,os,types,runpy,ctypes as C,random,struct,collections
from model import *
seed=int(sys.argv[1]); SG=int(os.environ.get('SG',0)); FA=int(os.environ['FA']); S=Sg(SG-1) if SG else None
def gen(tag):
    s=Sg(SG-1,tag); TC.clear()
    for n in 'signer_plain','signer_pooled': m=sys.modules[n]=types.ModuleType(n); m.pub=s.pub; m.sign=s.sign
    m=sys.modules['keyed_files']=types.ModuleType('keyed_files'); m.File=lambda ns,a,nw,xt,key,x0=0:file3(ns,key or b'',x0 or 0)
    sys.argv=['instance.py','64','model',str(seed),'40','1','1','1','3','20']; g=runpy.run_path('../instance.py'); r=[open(sys.argv[2]+e,'rb').read() for e in('.stm','.wit','.prt')]; [os.remove(sys.argv[2]+e) for e in('.stm','.wit','.prt')]; return g,r
L=C.CDLL('./librows.so'); L.rw_init(); po=C.create_string_buffer(1<<16); o=C.create_string_buffer(1024)
def rows(s,w): n=L.rw_run(s,w,po,1,o); return not n
c=collections.Counter(); R=random.Random(seed)
def T(k,s,w,v):
    r=rows(s,w); c[k,'model %d rows %d'%(v,r)]+=1
    if r!=v: print('DIFF',k,o.value)
if SG: g,(s,w,p)=gen(31); print('tag 31 key and signature: rows take',rows(s,w),o.value)
g,(s,w,p)=gen(0); print('honest',rows(s,w),'ports equal',po.raw[:len(p)]==p); put=lambda b,o,x:b[:o]+x+b[o+len(x):]
if SG:
    vk,m,sd,sig=g['vk'][:48],g['m'],g['sd'],g['sig']; ts=lambda k,x:T(k,s,put(w,112,x),S.ver(vk,m,x))
    for i in range(150): j=R.randrange(len(sig)) if i>40 else i*2; ts('sig flip',put(sig,j,bytes([sig[j]^1<<R.randrange(8)])))
    for l0 in range(13):
        for i in R.sample(range(S.v),2):
            for dd in 1,-1: ts('walk off by one',S.sign(sd,vk,m,dg=lambda l,d:[min(3,max(0,x+dd*(l==l0 and j==i))) for j,x in enumerate(d)]))
    if SG==2:
        def st(y): d=[N(y)>>2*i&3 for i in range(64)]; e=[sum(d[:i])-9*i//8 for i in range(64)]; return sum(d),max(e),min(e)
        sm=lambda y:bin(N(y)&0x55555555555555555555555555555555).count('1')+2*bin(N(y)&0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa).count('1')
        for nm,f in(('later valid counter',lambda a,n:a[0]==72 and a[1]<9 and a[2]>-9 and n>3000),('edge +8',lambda a,n:a[0]==72 and a[1]==8 and a[2]>-9),('edge -8',lambda a,n:a[0]==72 and a[2]==-8 and a[1]<9),('out +9',lambda a,n:a[0]==72 and a[1]==9),('out -9',lambda a,n:a[0]==72 and a[2]==-9),('sum 71',lambda a,n:a[0]==71),('sum 73',lambda a,n:a[0]==73)):
            for l0 in 0,1+seed%11,12: ts(nm,S.sign(sd,vk,m,pick=lambda l,y,n:70<sm(y)<74 and (f(st(y),n) if l==l0 else S.dig(y)[1])))
FL,nb=(12,128) if FA>1 else (19,64); RS=144+FL*nb; RL=(len(s)-688)//64; IS=2720+64*RS; o0=len(w)-2*IS; star=s[688+RL*63:]; rd=read3 if FA>1 else read2
def tr(k,i,f,rec,r):
    I=g['I'][i]; nm=g['name'](g['h'](10,I['z']+g['pid'],I['c'],f)); I2=g['I'][1-i]; n2=g['name'](g['h'](10,I2['z']+g['pid'],I2['c'],f)); v=True; ww=put(w,o0+IS*i+2720+RS*f,r)
    for j,(b,n) in enumerate(((I['b'],nm),(I2['b'],n2))):
        q=ww[o0+IS*(i^j)+2720+RS*f:][:RS]; _,gp,d,x=struct.unpack('<4I',q[:16]); v&=rd(rec,star,f>=b,n,gp,d,x,q[16:144],[q[144+nb*l:][:nb] for l in range(FL)])
    T(k,put(s,688+RL*f,rec),ww,v)
def mk(ns,f,x0):
    if FA>1: return file3(ns,R.randbytes(64)+g['pid']+b'\0'+LE(f,4),x0)
    os.environ['LIVE']=str(x0+1); return g['file'](ns,f)
X=337 if FA>1 else 342
for it in range(40):
    f=R.randrange(3,20); i=0; I=g['I'][0]; nm=g['name'](g['h'](10,I['z']+g['pid'],I['c'],f)); x0=R.choice([0,1,2,63,64,242,243,X-1,R.randrange(X)]); ns=[R.getrandbits(256) for _ in range(R.randrange(30))]      # input 1 is idle on f < 20
    for k,ex in(('tight gap',[nm-1,nm+1]),('top bit lo',[nm^1<<255]),('any',[])): rec,r=mk(ns+ex,f,x0); tr(k,i,f,rec,r(nm,1))
    rec,r=mk(ns+[nm],f,x0)
    for y in nm,nm+1: tr('spent name',i,f,rec,r(y,1))
    q=w[o0+IS+2720+RS*f:][:RS]; tr('spent, idle path',i,f,rec,q)
    rec,r=mk(ns,f,x0); q=r(nm,1); u=lambda o,v:put(q,o,LE(v,4))
    for gp in range(3): tr('gap',i,f,rec,u(4,gp))
    tr('dir bit',i,f,rec,u(8,N(q[8:12])^1<<R.randrange(FL*(1+(FA>1))))); tr('digit 3',i,f,rec,u(8,N(q[8:12])|3<<2*R.randrange(9)))
    e=48 if FA>1 else 64; top=rec[80+e*x0:][:e]; x1=R.randrange(X); tr('other x',i,f,rec,u(12,x1)); tr('top copied to x1',i,f,put(put(rec,80+e*x1,top),72,LE(X,8)),u(12,x1)); tr('N = x',i,f,put(rec,72,LE(x0,8)),q); tr('N huge',i,f,put(rec,72,LE(2**63+5,8)),q); tr('N + 2^32',i,f,put(rec,72,LE(2**32,8)),q)
    j=R.randrange(72); tr('T byte',i,f,put(rec,j,bytes([rec[j]^2])),q); j=80+e*x0+R.randrange(e); tr('top byte',i,f,put(rec,j,bytes([rec[j]^64])),q)
    for _ in range(4): j=R.randrange(16,RS); tr('read byte',i,f,rec,put(q,j,bytes([q[j]^1<<R.randrange(8)])))
    if FA>1: j=144+128*R.randrange(FL)+127; tr('bit 1023',i,f,rec,put(q,j,bytes([q[j]^128])))
    q=w[o0+IS+2720+RS*f:][:RS]; r0=s[688+RL*f:][:RL]; tr('idle x',1,f,r0,put(q,12,LE(R.randrange(1,X),4))); j=R.randrange(16,RS); tr('idle byte',1,f,r0,put(q,j,bytes([q[j]^8])))
print(sum(c.values()),'cases')
for k in sorted(c): print(*k,c[k])
