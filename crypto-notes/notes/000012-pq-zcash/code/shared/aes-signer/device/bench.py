# Builds bare signer images, compares their bytes with the reference signer and counts emulated cycles. Products go to ./build.
import sys,os,json,struct,math,subprocess as sp
DEV=os.path.dirname(os.path.abspath(__file__));SIG=os.path.dirname(DEV);sys.path.insert(0,DEV+'/../../cortex-emulator')
import emulator as em
def reference(suite):
  """Folder with the test vectors (and the BLAKE3 library) of a suite."""
  d='build/reference-'+suite
  if not os.path.exists(d+'/vec-p5-fast.json'):em.sh('bash %s/build.sh %s %s'%(SIG,suite,os.path.abspath(d)))
  return d
def host(src,out,suite,x=''):
  if suite!='c':x+=' -I%s %s/libb3.a'%(os.environ['BLAKE3'],reference(suite))
  if not os.path.exists(out):os.makedirs('build',exist_ok=True);em.sh('g++ -std=c++17 -O2 -march=native -w -DFB=%d -I%s/suite-%s %s/%s -o %s %s'%(80*(suite=='p'),SIG,suite,DEV,src,out,x))
  return out
class Signer:
  """src: device source; suite c or p; kind plain, free or hidden; keccak: one Keccak-p[12] call as the hash."""
  def __init__(s,src,suite,kind='plain',keccak=False):
    s.src,s.suite,s.kind,s.keccak=src,suite,kind,keccak
    s.vec=host('vectors.cpp','build/vectors-'+suite+'k'*keccak,suite,'-DSIGNER_HASH=\'"keccak.h"\''*keccak)
    s.kernels=DEV+'/kernels%d.s'%(32 if kind=='hidden' else 24);s.base='-DARM -I%s -I%s'%(DEV,em.HERE)+' -DKR=12'*keccak+' -Wa,-defsym,WHOLE=1'*(suite=='p')
  def image(s,fast,flags=''):
    return em.build('build/%s%s%d%s.elf'%(s.src[:-2],'k'*s.keccak,fast,''.join(filter(str.isalnum,flags))),[s.src,s.kernels],'%s -DCK=256 %s %s'%(s.base,'-DFAST'*fast,flags))
  def vectors(s,fast,n):return [tuple(map(bytes.fromhex,l.split())) for l in sp.check_output([s.vec,s.kind,str(fast),str(n)],text=True).splitlines()]
  def name(s,fast,flags=''):return ' '.join(filter(None,[s.src,'keccak'*s.keccak,('short','fast')[fast],flags]))
  def compare(s,fast,n,flags='-DVEC -DNOSW'):
    """n reference signatures: equal bytes; cycles, phases and sizes of the first run, and its slowdown on slow flash."""
    e=s.image(fast,flags);eq=0;os.environ['WS']='1'
    for i,(a,b) in enumerate(s.vectors(fast,n)):
      if 'KAT' in flags:a=a[:256]+em.run(e,a)['out'][0x11000:0x11010]+a[272:]
      o=em.run(e,a);eq+=o['out'][:len(b)]==b
      if i==0:f=o;del os.environ['WS']
    m=f['marks'];print(s.name(fast,flags),'| equal',eq,'of',n,'| bytes',len(b),'port',f['cnt'][0],'| M cycles %.2f'%(m[-1][1]/1e6),'slow flash x%.2f x%.2f'%f['waits'],'| flash',f['flash'],'RAM',f['ram'],'+ stack',f['stack'])
    print('   phases',[(p[0],round((q[1]-p[1])/1e6,2)) for p,q in zip(m,m[1:])]);print('   functions',f['top'][:8],flush=True)
  def known(s):
    """The test vectors that build.sh writes."""
    d=reference(s.suite);r=[]
    for fast in(0,1):
      e=s.image(fast,'-DVEC -DNOSW')
      for v in [json.load(open(d+'/vec-p5-%s.json'%('short','fast')[fast]))] if s.kind=='hidden' else [v for v in json.load(open(d+'/vec.json')) if(v['set']=='fast')==fast]:
        x=lambda k:bytes.fromhex(v[k])
        if s.kind=='hidden':a=x('sec')[:32]+x('net')+x('sec')[32:]+x('bid')+x('m')+x('req')+x('noise')+x('zc')+bytes(32)+x('mu')
        else:a=x('seed')+x('net')+struct.pack('<I28x',v['index'])+x('bid')+x('m')+x('req')+x('noise')+x('pk')
        r.append(em.run(e,a)['out'][:len(x('sig'))]==x('sig'))
    print(s.src,'test vectors equal:',sum(r),'of',len(r),flush=True)
  def traces(s,fast,n):
    """Address and branch traces over n keys at forced coins."""
    e=s.image(fast,'-DVEC -DFIXC=1');os.environ.update(TR='1',MU='1');t={tuple(em.run(e,a)['trace']) for a,b in s.vectors(fast,n)};del os.environ['TR'],os.environ['MU']
    print(s.name(fast),'| distinct traces over',n,'keys:',len(t),flush=True)
  def stats(s,fast,n,flags,first,last,free,gate=0):
    """Mean and tail of the time: fixed part from 8 runs, searches from the nonces of n reference signatures times the cost of a try.
    first, last: marks of the two long searches; free: marks of other phases whose time depends on public coins; gate: cycles a try to recheck the first nonce."""
    ML=((1802,2079),(2709,2898))[s.kind=='hidden'][fast];e=s.image(fast,flags);V=s.vectors(fast,n);N=[(0 if fast else int.from_bytes(b[32:35],'little')+1,int.from_bytes(b[ML-3:ML],'little')+1) for a,b in V];fx=set();g=[]
    for(x,_),(a,b) in zip(V[:8],N):
      m=em.run(e,x)['marks'];d=[(p[0],q[1]-p[1]) for p,q in zip(m,m[1:])];ph=lambda S:sum(c for k,c in d if k in S);g.append((a,b,ph(first),ph(last)));tree=[y for y in d if y[0]==22][:1];fx.add(tuple([y for y in d if y[0] not in first+last+free]+tree));t=m[-1][1]-ph(first+last)-gate*a
    c1=0 if fast else(g[0][2]-g[1][2])/(g[0][0]-g[1][0]);cJ=sum(x[3] for x in g)/sum(x[1] for x in g);F=t+g[0][2]-c1*g[0][0];T=sorted(F+(c1+gate)*a+cJ*b for a,b in N);mJ=sum(b for a,b in N)/n
    print(s.name(fast),'| distinct times of the fixed phases',len(fx),'| fixed %.2f M, cycles a try %d %d, mean tries %d | M mean %.1f p50 %.1f p99 %.1f max %.1f, at tail 2^-40 %.0f'%(F/1e6,c1/2,cJ/2,mJ,sum(T)/n/1e6,T[n//2]/1e6,T[99*n//100]/1e6,T[-1]/1e6,(F+1024*c1+cJ*mJ*40*math.log(2))/1e6),flush=True)
