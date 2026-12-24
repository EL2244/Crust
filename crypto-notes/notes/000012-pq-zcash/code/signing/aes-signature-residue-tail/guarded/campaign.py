# IMG=dir python3 campaign.py MODE [n] : fault campaigns; the modes are in modes.py and weaknesses.py
from driver import *
import reference as lsk,re
md=sys.argv[1];n=int(sys.argv[2]) if len(sys.argv)>2 else 0;g=random.Random(int(os.environ.get('SD',1)));NP=int(os.environ.get('NP',2));K=JS['kept'];RB=0x20000000;FL=0x08000000;E=os.environ.get
G.fin([r['entry'] for r in JS['rows'] if r['name']=='Out'][0]&-2)
en=lambda n:[r['entry'] for r in JS['rows'] if r['name']==n][0]&-2;PZ=lambda s:G.poison((U*9)(s,K['BO'],K['BOE'],K['END'],en('O'),en('OC'),K['S'],K['S']+192,0x3000));PZ(0);HON=set()
def hon(r):HON.update((c.pc,c.h0,c.h1) for c in r.c[:r.nc] if c.w)
job0=job;NS=[0]
def job(seed,runs,f=(),**k):
  j=job0(seed,[r[:6] for r in runs],f,**k);j.snap=runs[0][6]
  return j
vw=lambda r:(r.nscr,r.tscr,r.tdraw,tuple(r.scr),r.shh,r.td0,r.nd);apv=lambda r:bytes(r.ap)[:4*r.apn]
for a,s_ in SY:
  if re.fullmatch('t[123]_(cT|cM|cO)|t[04]_cG',s_):G.mid(a)
class In:
  def __init__(s,seed,m,nz,press=PRESS,warm=1):
    NS[0]+=1
    s.key=lsk.key(seed)
    s.seed,s.m=seed,m;s.run=(lsk.NET,m,Z,0,nz,press,NS[0]*warm);F=lsk.KW[s.key];s.sec=[x for x in[F[i:i+8] for i in range(64,624,4)]+[seed[i:i+8] for i in range(0,28,4)] if x.count(0)<3 and len(x)==8]
    r=go(job(seed,[s.run],memo=4*warm)).r[0];hon(r);s.H=tx(r);s.v=(r.ttx,r.tlast,r.tref,r.end);s.scr=vw(r);s.ap=apv(r);s.np=r.np;s.cells=[(nm(c),c.t0,c.t1) for c in r.c[:r.nc]];s.du={c[2]-c[1] for c in s.cells};s.ph={c[0]:i for i,c in enumerate(s.cells)};s.ok=lsk.ver(s.key,m,s.H);s.late=r.late
    if warm and s.H:
      b=bytes(go(job(seed,[s.run],[dict(k=7,ph=s.ph['KT'])],memo=1)).ram)[K['S']:K['S']+32];s.sec+=[b[i:i+8] for i in range(0,28,4)]
      for c,a in(('KT',K['T']),('KT',K['T']+128),('KM',K['M']),('KM',K['BM']),('KO',K['BO'])):hon(go(job(seed,[s.run],[dict(k=3,ph=s.ph[c],a=RB+a,b=1)],memo=3)).r[0]);go(job(seed,[s.run],[dict(k=3,ph=s.ph[c],a=RB+a,b=1)],memo=5))
def cls(I,r):
  o=tx(r);p='' if vw(r)==I.scr else 'screen+';c=r.c[min(r.nc,96)-1]
  if not o and not r.nref:return p+'halt',(ST[r.st],nm(c),r.end-sum(x.t1-x.t0 for x in r.c[:min(r.nc,96)] if x.t1-x.t0 in I.du) if r.st!=4 else 0)
  if not o:return(p+'same',0) if r.tref==I.v[2] and r.nref==1 else(p+'refuse',(r.tref-r.tdraw*(r.nd>0),r.nref))
  t=(r.ttx-I.v[0],r.tlast-I.v[1],r.nref and r.tref)
  if o==I.H and apv(r)==I.ap and r.np==I.np:return(p+'same',0) if t==(0,0,0) else(p+'sig other time',t)
  if not any(o):return p+'zeros',t
  H=I.H;m=bytes(r.scr)[32:64] if p else I.m;c='VALID' if lsk.ver(I.key,m,o) else 'invalid'
  if apv(r)!=I.ap and lsk.ver(I.key,I.m,o):c+=' UNSHOWN'
  if not H:c+=' UNSHOWN(refused request)'
  if r.np<1:c+=' UNPRESSED'
  if any(s in o for s in I.sec):c+=' SECRET'
  if H and(H.startswith(o) or o.startswith(H)):return p+c+' prefix',(t,r.ntx)
  d=sum(a!=b for a,b in zip(W(o),W(H)))
  if d<3 and H:return p+c+' <3 words off',t
  hw=set(H[i:i+4] for i in range(len(H)-3));u=sum(o[i:i+4] not in hw for i in range(0,len(o),4))
  return p+c+' KEY alone'*(lsk.solo(I.key,m,o)>1)+' KEY replay'*(bool(H) and lsk.pair(I.key,I.m,H,m,o)>1)+' foreign'*(u>8),(t,u)
IN=[]
def one(x):
  i,f=x[:2];I=IN[i];rs=[I.run]+[IN[k].run for k in x[2:]];R=go(job(I.seed,rs,f,memo=1));b=bytes(R.ram)[:RS];L=R.r[R.nrun-1];c=[cls(IN[k],R.r[q]) for q,k in enumerate([i,*x[2:]][:R.nrun])]
  return c,tuple(R.hit),R.unk,L.st==1 and L.wake<1<<31 and any(s in b for s in I.sec),sum(c.end not in(0,11) for c in L.c[1:min(L.nc,96)]),min(L.nc,96)
def pz(x): # one seed, residue of every cell that read the seed replaced by two different random fills: the raw views must be equal
  o=[]
  for s in(12345,random.getrandbits(30)*4+3):PZ(s);a=one(x);o.append([(r.st==6,r.end*(r.st==6),r.ttx,r.tlast,r.nref,r.tref,vw(r),tx(r)) for r in R_.r[:R_.nrun]]);w=any(c.w and(c.pc,c.h0,c.h1) not in HON for r in R_.r[:R_.nrun] for c in r.c[:min(r.nc,96)])
  c=a[0][-1];a[0][-1]=(c[0]+' RESIDUE'*(o[0]!=o[1])+' ODDSTART'*(w and c[0]!='same')+' HANDLERREAD'*(R_.unk>>30),c[1]);return a
def jobs(L,one=one):
  with mp.Pool(NP) as P:return P.map(one,L,max(1,min(200,len(L)//(8*NP))))
def sites(I,f=()):
  C=(U*(96<<17))();G.counts(C);go(job(I.seed,[I.run],f,memo=0));G.counts(None);S=[];m=memoryview(C).cast('B').cast('I')
  for lo,hi in[JS['sup']]+JS['texts']:
    for ph in range(64):o=ph<<17;S+=[(ph,a,m[o+(a-FL)//2]) for a in range(lo,hi,2) if m[o+(a-FL)//2]]
  return S
def rep(L,R,key,tag=''):
  C=collections.Counter();X=collections.Counter()
  for x,r in zip(L,R):
    c='|'.join(y[0] for y in r[0]);c=c if any(r[1]) else 'unhit';C[c]+=1;C['(trap or timer)']+=r[4]>0;C['(unk op)']+=r[2]>0;C['(secret left in RAM)']+=r[3]
    if c not in('same','unhit') or r[3]:X[c+' LEFT'*r[3],key(x),str(r[0][-1][1])*('T' in E('SHOW',''))]+=1
  print(MD,md,tag,len(L),{k:v for k,v in C.items() if v},flush=True)
  for k,v in sorted(X.items(),key=lambda z:(not re.search('KEY|RESID|ODD|HANDL|UNSHOWN|SECRET|UNPR|LEFT|foreign',z[0][0]),-z[1]))[:int(E('TOP',6))]:print('  ',k,v)
  print('   refusal times',collections.Counter(str(r[0][-1][1]) for r in R if r[0][-1][0][:6]=='refuse').most_common(5))
  json.dump([(x,r) for x,r in zip(L,R) if r[0][-1][0]!='same'],open('build/cases/%s%s-%s.json'%(md,tag,MD),'w'))
def two(F,key): # the same faults under inputs 0 and 1 (two seeds)
  if E('PZ'):L=[(0,f) for f in F];return rep(L,jobs(L,pz),key,'-pz')
  L=[(i,f) for f in F for i in(0,1)];R=jobs(L);rep(L[::2],R[::2],key,'-a');rep(L[1::2],R[1::2],key,'-b');D=collections.Counter((key(x),str(a[0]),str(b[0])) for x,a,b in zip(L[::2],R[::2],R[1::2]) if a[0]!=b[0] and any(a[1]) and any(b[1]));print('views differ',sum(D.values()));[print('  ',k,v) for k,v in D.most_common(int(E('TOP',6)))]
os.makedirs('build/cases',exist_ok=True);rb=g.randbytes;M0,N0=rb(32),rb(32);IN+=[In(rb(32),M0,N0),In(rb(32),M0,N0)];I0=IN[0];assert '/fixedcoins' in IMG or I0.ok and IN[1].ok and(not I0.late or '/c-' in IMG);cn=lambda ph:I0.cells[ph][0];sec=lambda ph:any(r['name']==cn(ph) and r['secret'] for r in JS['rows']);sup=lambda a:a<JS['sup'][1]
BITS=[(a,1<<b) for a in range(18) for b in range(32) if not(a in(13,17) and b<2 or a==15 and b<1 or a==16 and b<28)]+[(18,1)];kf=lambda x:(cn(x[1][-1]['ph']),fn(x[1][-1].get('pc') or FL+64),x[1][-1]['k'])
def rf(ph,a,c,k=0):
  k=k or g.randrange(1,4);b=g.choice(BITS[:-31]);return dict(ph=ph,pc=a,occ=c,k=k,a=(0,0,b[0],RB+g.randrange(RS))[k],b=b[1])
exec(open(H+'/modes.py').read());exec(open(H+'/weaknesses.py').read())
