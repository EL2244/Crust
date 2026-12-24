# campaign.py SOURCE c|p fast|short "FLAGS" MODE N : injects faults into one of our signers, linked with frame.c and emulated. Products go to ./build.
# The techniques are differential faults (Groot Bruinderink and Pessl, ePrint 2018/355) and, in mode abort, ineffective faults (Dobraunig et al., ePrint 2018/071).
# One fault per run, compared with a clean run on the same inputs. KEY marks a run whose opened columns give away secret wires, by linear algebra.
# Modes: stat, trace, rand (skip or flip, sites by run count), aim (sites uniform), all (every skip), flash, stuck, both (same fault in both lanes),
# ever (a site skipped at every execution; N = 0: all sites), evm (quiet sites of the last ever run, on N other messages), fboth, fever (fresh noise),
# dep (one fault, two seeds), abort (key bits from refusals), builds (two builds, one seed).
# delay (key bits from the time of the reply), once (single skips, and the key from one valid reply), cond (skips inside IT blocks), cover (sites that the known answer never runs).
# A reply is also marked if it signs another message, or if the build name or the noise is missing from the input of its tape.
# Environment: FN (regular expression: functions taken), MK (marks taken), ST (stack only), SD (seed), NT (first byte of the network id), NP (processes).
import sys,os,re,json,struct,random,bisect,collections,ctypes as ct,subprocess as sp
from bench import em,host,DEV
from blake3 import blake3
from core import Core,SP
src,suite,ps,fl,md,n=sys.argv[1:7];n=int(n);fast=ps=='fast';J=b''.join;R=random.Random(0).randbytes;TOP,KP=0x20040000,0x2003C200
# the reference signer
PR=[[3328,7,8,15,5,10,6,107,5,1],[1024,6,8,20,5,0,9,98,5,2]][fast];PR[9]+=80*(suite=='p');NT=int(os.environ.get('NT',1));NET=bytes(range(NT,NT+32));W=ct.CDLL('./'+host('reference.cpp','build/reference-%s.so'%suite,suite,'-shared -fPIC'));LEN=W.init((ct.c_int*10)(*PR),NET);l=PR[3];RW=W.rows();PK=32
def full(s):o=ct.create_string_buffer(1024);W.key(s,o);KW[o.raw[PK:PK+32]]=o.raw;return o.raw
KW={};key=lambda s:full(s)[PK:PK+32]
ver=lambda k,m,o:k in KW and len(o)>=LEN and not any(o[LEN:]) and W.ver(KW[k][32:64],m,o,LEN)==1
def cols(k,m,o):
  J=(ct.c_int*64)();o=o.ljust(LEN,b'\0');p=W.getj(KW[k][32:64],m,o,J);return {J[i]:o[p+8*RW*i:p+8*RW*(i+1)] for i in range(l)} if p else {}
def rec(k,C,z0=0,z1=0,mg=0):C=list(C);return W.rec(len(C),(ct.c_int*109)(*[c[0] for c in C]),b''.join(c[1] for c in C),z0,z1,KW[k][128:],mg)
def pair(k,m,a,m2,b):  # wire words read from two replies on shared cells
  A,B=cols(k,m,a),cols(k,m2,b);n=[x for x in B.items() if x[0] not in A];return max(rec(k,[*A.items(),*n]),rec(k,[*A.items(),*n[::-1]]),rec(k,[*n,*A.items()]))
def solo(k,m,a):A=cols(k,m,a).items();return max(rec(k,A,8,16,1)*(l>15),*(rec(k,A,z,z+8) for z in range(l-7)))  # eight low coefficients left zero
# the image and its start state
SEED,MSG,NZ=R(32),R(32),R(32);KEY=key(SEED);RIG=em.host(DEV+'/fault_rig.c','build/fault_rig')
def link(fl,kat='1'):
  e=em.build('build/%s%s%s.elf'%(src[:-2],ps,''.join(filter(str.isalnum,fl))),[src,DEV+'/kernels24.s',DEV+'/frame.c'],'-DARM -DFRAME -munaligned-access -mllvm -ifcvt-limit=0 -I%s -DNETW=%s -DKATV=%s %s'%(DEV,','.join(map(str,struct.unpack('<8I',NET))),kat,fl)+' -DFAST'*fast+' -Wa,-defsym,WHOLE=1'*(suite=='p'),DEV+'/frame.ld')
  sy=sorted((int(x[:8],16)&-2,x[11:]) for x in sp.check_output(['llvm-nm',e],text=True).splitlines() if x[11]!='$');y={b:a for a,b in sy};f=em.image(e)[1][:y['etx']-0x08000000];d=bytes.fromhex('67e6096a85ae67bb72f36e3c3af54fa57f520e518c68059babd9831f19cde05b')
  for i in range(0,len(f),64):d=blake3(f[i:i+64],key=d).digest()
  f+=d[:16];m=bytearray(32768)
  for q in 0x4200,0x4200+148:m[q+36:q+68],m[q+68:q+100],m[q+112:q+144]=SEED,MSG,KEY
  q=y['DR']-0x20038000;m[q:q+32]=NZ
  if 'KAT' in fl and kat=='1':  # the firmware's self-test needs a stored answer: record it in a fault-free run, then link again. Mode stat checks the signatures with the reference verifier
    u=Core();u.map(0x08000000,1<<18,'rx',f);u.map(TOP-32768,32768,'rw',m);u.map(0x40000000,4096,'rw');u.map(0xE000E000,4096,'rw');u.r[SP]=TOP
    u.hook(y['same'],lambda pc:u.r[1]==y['KAT_'] and u.stop());u.run(y['_start']);k=struct.unpack('<4I',u.read(u.r[0],16));return link(fl,','.join(map(str,k)))
  e=e[:-4];open(e+'.bin','wb').write(f);open(e+'.state','wb').write(struct.pack('<18I',*[0]*14,TOP,y['_start'],y.get('resume',0),0)+m);return e,sy,y,f
n_,SY,y,IMG=link(fl);LIM=[400];NP=int(os.environ.get('NP',4));fn=lambda a:SY[bisect.bisect(SY,(a,'~'))-1][1];tag=' '.join(filter(None,[src,ps,fl]+[k+'='+os.environ[k] for k in('FN','MK','ST','NT') if k in os.environ]))+' |';os.environ['SECF']='/dev/null'
snap=lambda:os.environ.update(SNAP='"%d %d %d %d"'%((y['Q']-0x20038000,y['hu'],1,2) if suite=='p' else (y['Q']-0x20038000,y['ch'],2,3)));snap()
def jobs(L,env=''):
  ask=L;L=sorted(enumerate(L),key=lambda x:x[1].get('o',0));P_=[];np=min(NP,len(L));t=n_+'.%d.'%os.getpid()
  for i in range(np):open(t+'j%d'%i,'wb').write(J(struct.pack('<8I',j.get('o',0),j.get('m',1<<j.get('o',0)),*[j.get(k,0) for k in'pcka'],j.get('b',0),(y['DR']-0x20038000)*('i' in j))+j.get('i',bytes(128)) for _,j in L[i::np]));P_.append(sp.Popen('SNAP=%s %s %s %s.bin %s.state %sj%d %so%d %d > %st%d'%(os.environ['SNAP'],env,RIG,n_,n_,t,i,t,i,LIM[0],t,i),shell=True))
  r=[None]*len(L);T=''
  for i,p in enumerate(P_):
    p.wait();w=open(t+'o%d'%i,'rb').read();T+=open(t+'t%d'%i).read();[os.remove(t+k+str(i)) for k in'jot']
    for q in range(0,len(w),464+12288):h=struct.unpack_from('<116I',w,q);k,j=L[i+np*h[0]];r[k]=dict(j=j,st=h[1],end=h[3],hit=h[4],left=h[5],w=h[6:8],stk=h[8],tr=h[9:11],first=h[11],res=h[114],mk=[h[12+2*z:14+2*z] for z in range(51) if h[13+2*z]],out=w[q+464:q+464+min(h[2],12288)],tape=w[q+12400:q+12624],msg=w[q+12688:q+12720])
  return (r,T) if 'PR' in env else [x or dict(j=L,st=9,out=b'',hit=0,end=0,mk=[],left=0) for x,L in zip(r,ask)]
inp=lambda s=None,m=None,z=None:(s:=s or SEED)+key(s)+(m or MSG)+(NZ if z is None else z)
(G0,),T0=jobs([{}],'PR=1 WS=1');LIM[0]=G0['end']*(2+6*('resume' in y))//10**6;SI=[tuple(map(int,x.split()[1:])) for x in T0.splitlines() if x[0]=='b']  # SI: (ordinal, pc, runs)
c_=collections.Counter();[c_.update({x[:2]:x[2]}) for x in SI];SI=[(*k,v) for k,v in c_.items()]
g=random.Random(int(os.environ.get('SD',1)));H=G0['out'];M=G0['mk'];mv={i+1:a[0] for i,a in enumerate(M)};mv[0]=0;mv={o:({43:63,41:61} if 'resume' in y else {43:33,41:39}).get(v,v) for o,v in mv.items()};F=KW[KEY];CH={H[i:i+512] for i in range(0,len(H),512)}|{bytes(512)}
SEC=[F[i:i+8] for i in range(64,624,8)]+[SEED[i:i+8] for i in range(0,32,8)];SEC=[s for s in SEC if s.count(0)<3];RAM=[*range(y['_x0'],y['_x1']),*range(KP,y['_bend']),*range(TOP-G0['stk'],TOP)]
open(n_+'.sec','wb').write(J(SEC));os.environ['SECF']=n_+'.sec'
def cls(r,H=H,m=MSG,z=NZ):
  o=r['out']
  if r['st']==9:return 'emulator died'
  if o==H:return 'same'
  if not any(o):return 'nothing'
  if H.startswith(o):return 'prefix'
  if all(o[i:i+512] in CH for i in range(0,len(o),512)):return 'honest chunks'
  d=sum(bin(a^b).count('1') for a,b in zip(o,H));c='VALID' if ver(KEY,m,o) else 'invalid'
  if any(s in o for s in SEC if any(s)):c+=' SECRET BYTES'
  if d<=32:return c+' <=32 bits off'
  if r['msg']!=m and ver(KEY,r['msg'],o):return 'VALID on another message'
  if c[0]=='V':c+=' no build name'*(r['tape'][:32]!=G0['tape'][:32])+' no noise'*(r['tape'][160:192]!=z)
  return c+' KEY alone'*(solo(KEY,m,o)>1)+' KEY with replay'*(pair(KEY,m,H,m,o)>1)+' root same'*(o[:32]==H[:32])
def flt(o,p,c,k,**a):return dict(o=o,p=p,c=c,k=k,a=(0,0,g.randrange(14),g.choice(RAM)-0x20038000)[k],b=1<<g.randrange((1,1,32,8)[k]),**a)
def rep(R):
  C=collections.Counter();E=collections.Counter()
  for r in R:
    c=r['c']=cls(r) if r['hit'] or r['st']==9 or r['j'].get('k')==4 else 'unhit';C[c]+=1;j=r['j']
    if r.get('res'):C['resumed']+=1
    if c[0] in 'Vih':E[c,j['o'],j['k'],fn(j['p']) if j['k'] in(1,2) else fn(j['a']+(0x20038000,0x08000000)[j['k']==4])]+=1
    if r['st']==0 and r['left']>G0['left']+8:C['RAM left'+' SECRET'*(r['left']>65535)]+=1;r['left']>65535 and E.update({('left',j['o'],j['k'],fn(j.get('p',0x8000100)),c):9})
  print(tag,md,len(R),dict(sorted(C.items())));[print('   ',x) for x in E.most_common(6)]
  json.dump([(r['j']['o'],r['j'].get('p'),r['j'].get('c'),r['j']['k'],r['j']['a'],r['j']['b'],r['c'],r['end'],r['out'].hex()*(r['c'][0] in'Vi')) for r in R],open('%s.%s.json'%(n_,md),'w'))
sel=lambda:[s for s in SI if(not os.environ.get('MK') or str(mv[s[0]]) in os.environ['MK'].split(',')) and re.fullmatch(os.environ.get('FN','.*'),fn(s[1]))]
if md=='stat':
  I_=[inp(R(32),R(32),R(32)) for _ in range(n)];r=jobs([dict(i=i) for i in I_]);e=sorted(x['end'] for x in r);print(tag,md,'valid',sum(ver(i[32:64],i[64:96],x['out']) for i,x in zip(I_,r)),n,'flash',len(IMG),'RAM',y['_bend']-y['_kend']+y['_x1']-y['_x0'],'M mean %.2f min %.2f med %.2f max %.2f'%(sum(e)/n/1e6,e[0]/1e6,e[n//2]/1e6,e[-1]/1e6),'phases (mark, min, mean, max)',[(M[i][0],*[round(f([x['mk'][i+1][1]-x['mk'][i][1] for x in r])/1e6,3) for f in(min,lambda v:sum(v)/n,max)]) for i in range(len(M)-1)])
if md=='trace':
  r,T=jobs([dict(i=inp(R(32),None,R(32))) for _ in range(n)],'PR=1 TR=1');c=collections.defaultdict(set);[c[int(l.split()[2])].add(l.split()[3]) for l in T.splitlines() if l[0]=='t'];print(tag,'distinct traces over',n,'keys','by phase',[len(s) for s in c.values()])
if md=='rand':S=sel();rep(jobs([flt(o,p,g.randrange(k)+1,g.randrange(1,4)) for o,p,k in g.choices(S,[s[2] for s in S],k=n)]))
if md=='aim':S=sel();tag+=' %d sites |'%len(S);rep(jobs([flt(o,p,g.choice([1,k,g.randrange(k)+1]),g.randrange(1,3)) for o,p,k in g.choices(S,k=n)]))
if md=='all':S=sel();tag+=' %d sites |'%len(S);rep(jobs([flt(o,p,c,1) for o,p,k in S for c in{1,k,(k+1)//2}]))
if md=='flash':rep(jobs([dict(o=g.randrange(len(M)),k=4,a=g.randrange(y['_se']-0x08000000),b=1<<g.randrange(8)) for o,p,k in g.choices(sel(),k=n)]))
if md in('both','ever'):  # the same skip or flip in both lanes; ever: a site skipped at every run
  S=[s for s in sel() if [*mv.values()].count(mv[s[0]])>1 and mv[s[0]]<64];mk=lambda o:sum(1<<q for q in mv if mv[q]==mv[o]);lo=lambda o:min(q for q in mv if mv[q]==mv[o])
  if md>'c':S=list({s[1]:s for s in sel()}.values());tag+=' %d sites |'%len(S)
  rep(jobs([flt(lo(o),p,g.choice([1,k,g.randrange(k)+1]),g.randrange(1,3),m=mk(o)) if md<'c' else flt(0,p,0,1,m=2**32-1) for o,p,k in (g.choices(S,k=n) if n else S)]))
if md in('fboth','fever'):  # as above, each fault in two runs with fresh noise (same message)
  S=[s for s in sel() if [*mv.values()].count(mv[s[0]])>1 and mv[s[0]]<64];mk=lambda o:sum(1<<q for q in mv if mv[q]==mv[o]);S=S if md<'fc' else list({s[1]:s for s in sel()}.values());S=S if n<1 else g.choices(S,k=n);L=[flt(0,p,g.choice([1,k,g.randrange(k)+1]),g.randrange(1,3),m=mk(o)) if md<'fc' else flt(0,p,0,1,m=2**32-1) for o,p,k in S];r=jobs([dict(j,i=inp(z=R(32))) for j in L for _ in'ab']);C=collections.Counter();E=[]
  for a,b in zip(r[::2],r[1::2]):
    x,z=a['out'],b['out'];c='nothing' if not any(x+z) else ('valid' if ver(KEY,MSG,x) else 'invalid')+' equal'*(x==z)+' SECRET'*any(s in x for s in SEC if any(s))+' KEY alone'*(solo(KEY,MSG,x)>1)+' KEY pair'*(max(pair(KEY,MSG,x,MSG,z),pair(KEY,MSG,x,MSG,H))>1);C[c]+=1;j=a['j'];' ' in c and E.append((c,fn(j['p']),hex(j['p']),j['c'],j['k']))
  print(tag,md,len(L),dict(C),E[:6])
if md in('abort','delay'):  # one xor of the masked bucket loop skipped in lane B, fresh message and noise in every run; only "reply or refusal" is read
  d=[l for l in sp.check_output('llvm-objdump -d --triple=thumbv7em-none-eabi '+n_+'.elf',shell=True,text=True).split('<macc>:')[1].split('>:\n')[0].splitlines() if 'eor' in l][::4];pc=[int(l.split(':')[0],16) for l in d];o=max(q for q in mv if mv[q]==35)
  r=jobs([flt(0,pc[b%4],4*(b//8)+3+b%8//4,1,m=1<<o,i=inp(None,R(32),R(32))) for b in range(n)]);x=sum((not any(q['out']))<<b for b,q in enumerate(r))
  if md=='delay':  # the reply shows its nonce, so the time of the last search is known and is taken off; a rerun adds millions of cycles
    ML=LEN-128*l-32*PR[7];tries=lambda q:int.from_bytes(q['out'][ML-3:ML],'little')+1;c=jobs([dict(i=inp(R(32),R(32),R(32))) for _ in range(8)]);a,b=min(c,key=tries),max(c,key=tries);u=(b['first']-a['first'])/(tries(b)-tries(a))
    late=[q['first']-a['first']-u*(tries(q)-tries(a)) for q in r];x=sum((t>5e6)<<b for b,t in enumerate(late));print(tag,md,'replies',sum(any(q['out']) for q in r),'valid',sum(ver(KEY,q['j']['i'][64:96],q['out']) for q in r),'delay (M cycles, runs)',sorted(collections.Counter(round(t/1e6) for t in late).items()))
  s_=[F[128+(i+4*(i%4))%16]^99 for i in range(16)];x2=lambda a:(a<<1^(a>>7)*283);z=x.to_bytes(32,'little');z=z[:16]+bytes(z[16+i]^x2(s_[i]^s_[i&12|i+1&3])^s_[i&12|i+1&3]^s_[i&12|i+2&3]^s_[i&12|i+3&3] for i in range(16));print(tag,md,n,('refused','late')[md=='delay'],bin(x).count('1'),'whole key read',z==F[64:96],'ends (M cycles, runs)',sorted(collections.Counter(round(q['mk'][-1][1]/2e6)*2 for q in r).items()))
if md=='stuck':A=RAM[-G0['stk']-200:] if os.environ.get('ST') else RAM;rep(jobs([dict(o=0,k=5,c=g.randrange(2),a=g.choice(A)-0x20038000,b=1<<g.randrange(8)) for _ in range(n)]))
if md=='dep':  # one fault, two seeds: does the refusal depend on the secret?
  S=sel();L=[flt(0,p,g.choice([1,k,g.randrange(k)+1]),g.randrange(1,3),m=1<<o) for o,p,k in g.choices(S,k=n)];I2=[inp(R(32)),inp(R(32))];Hs=[x['out'] for x in jobs([dict(i=i) for i in I2])];r=jobs([dict(j,i=i) for j in L for i in I2]);f=lambda x,h:'same' if x['out']==h else 'other' if any(x['out']) else 'nothing';C=collections.Counter((f(a,Hs[0]),f(b,Hs[1])) for a,b in zip(r[::2],r[1::2]));print(tag,md,dict(C),collections.Counter(fn(a['j']['p']) for a,b in zip(r[::2],r[1::2]) if f(a,Hs[0])!=f(b,Hs[1])).most_common(12))
if md=='evm':  # sites whose lasting skip left one request unchanged, on n other messages
  S=[r[1] for r in json.load(open(n_+'.ever.json')) if r[6]=='same' and re.fullmatch(os.environ.get('FN','.*'),fn(r[1]))];I2=[inp(None,R(32)) for _ in range(n)];Hs=[x['out'] for x in jobs([dict(i=i) for i in I2])];r=jobs([flt(0,p,0,1,m=2**32-1,i=i) for p in S for i in I2]);c=[(cls(x,Hs[k%n],I2[k%n][64:96]),fn(x['j']['p']),hex(x['j']['p'])) for k,x in enumerate(r)];print(tag,md,len(S),'sites x',n,dict(collections.Counter(x[0] for x in c)),collections.Counter(x for x in c if x[0]!='same').most_common(6))
if md=='builds':  # the build with -DALT=1 starts its position search elsewhere; no noise
  I_=[inp(g.randbytes(32),g.randbytes(32),bytes(32)) for _ in range(n)];A=jobs([dict(i=i) for i in I_]);n_,SY,y,IMG=link(fl+' -DALT=1');snap();Z=jobs([dict(i=i) for i in I_]);q=[(i[32:64],i[64:96],a['out'],b['out']) for i,a,b in zip(I_,A,Z)]
  print(tag,md,n,'both valid',sum(ver(k,m,a) and ver(k,m,b) for k,m,a,b in q),'all wires read',sum(pair(k,m,a,m,b)>60 for k,m,a,b in q))
if md=='once':  # every site skipped at one of its first n executions: valid replies, and those from which all wires follow
  S=sel();r=jobs([flt(o,p,c,1) for o,p,k in S for c in range(1,min(n,k)+1)]);V=[x for x in r if x['out']!=H and ver(KEY,MSG,x['out'])];K=[x for x in V if solo(KEY,MSG,x['out'])>60]
  print(tag,md,len(S),'sites',len(r),'runs, same',sum(x['out']==H for x in r),'other valid replies',len(V),'all wires from one reply',len(K),[(fn(x['j']['p']),hex(x['j']['p']),x['j']['c']) for x in K[:6]])
if md=='cond':  # instructions inside IT blocks: skipped at every execution (n = 0), or once
  I=[];k=0
  for x in sp.check_output('llvm-objdump -d --triple=thumbv7em-none-eabi '+n_+'.elf',shell=True,text=True).splitlines():
    w=x.split('\t')
    if len(w)>1 and re.fullmatch('it[te]*',w[1]):a=int(x.split(':')[0],16);k=len(w[1])-1
    elif k:I.append((a,int(x.split(':')[0],16)));k-=1
  S=sel();ran={s[1] for s in S};I=[x for x in I if x[0] in ran];tag+=' %d sites |'%len(I)
  rep(jobs([dict(o=o,p=p,c=c,k=1,a=0,b=0) for a,p in I for o,q,k in S if q==a for c in {1,k,(k+1)//2}] if n else [dict(o=0,p=p,c=0,k=1,a=0,b=0,m=2**32-1) for a,p in I]))
if md=='cover':
  A={s[1] for s in SI};K={s[1] for s in SI if mv[s[0]]==42};print(tag,md,'sites',len(A),'not run by the known answer',len(A-K),collections.Counter(map(fn,A-K)).most_common())
