# IMG=dir python3 driver.py : runs the test vector of format 85 on an image built with -DVEC
import ctypes as ct,json,struct,os,sys,time,random,collections,bisect,subprocess as sp,multiprocessing as mp
H=os.path.dirname(os.path.abspath(__file__));IMG=os.environ.get('IMG','build/vec');U=ct.c_uint
class Ft(ct.Structure):_fields_=[(k,U) for k in'k run ph pc occ a b c'.split()]
class Job(ct.Structure):_fields_=[('seed',U*8),('bid',U*8),('req',U*40*3),('nreq',U*3),('nz',U*8*3),('press',U*3),('memo',U),('trace',U),('lim',U),('f',Ft*4),('snap',U)]
class Cell(ct.Structure):_fields_=[(k,U) for k in'msp pc t0 t1 end minsp memo w h0 h1'.split()]
class Run(ct.Structure):_fields_=[(k,U) for k in'st end ntx ttx tlast nref tref nscr tscr tdraw late nc pt wake'.split()]+[('scr',U*48),('c',Cell*96),('tx',U*2200)]+[(k,U) for k in'td0 nd np shh apn'.split()]+[('ap',U*1100)]
class Res(ct.Structure):_fields_=[('nrun',U),('hit',U*4),('unk',U),('unkpc',U),('r',Run*3),('ram',ct.c_ubyte*32768)]
G=ct.CDLL(H+'/build/core.so');BIN=open(IMG+'/img.bin','rb').read();JS=json.load(open(IMG+'/img.json'));RS=JS['ramsz'];G.init(BIN,len(BIN),RS);MD=os.path.basename(IMG);ROW={r['msp']:r for r in JS['rows']}
SY=sorted((int(l[:8],16)&-2,l[11:]) for l in sp.check_output(['llvm-nm',IMG+'/img.elf'],text=True).splitlines() if l[0]!=' ' and l[11]!='$');fn=lambda a:SY[bisect.bisect(SY,(a,'~'))-1][1]
W=lambda b:struct.unpack('<%dI'%(len(b)//4),b);PRESS=int(os.environ.get('PRESS',300000));LIM=int(os.environ.get('LIM',400));Z=bytes(32)
def job(seed,runs,f=(),bid=Z,memo=2,trace=0): # runs: [(net,m,req,idx,noise,press)]; f: dicts
  j=Job();j.seed[:]=W(seed);j.bid[:]=W(bid);j.memo,j.trace,j.lim=memo,trace,LIM
  for i,(net,m,rq,ix,nz,p) in enumerate(runs):w=W(net+m+rq)+(ix,85);j.req[i][:26]=w;j.nreq[i]=26;j.nz[i][:]=W(nz);j.press[i]=p
  for i,x in enumerate(f):
    for k,v in x.items():setattr(j.f[i],k,v)
  return j
R_=Res()
def go(j):G.run(ct.byref(j),ct.byref(R_));return R_
tx=lambda r:bytes(r.tx)[:4*min(r.ntx,2200)];nm=lambda c:ROW.get(c.msp,{}).get('name',hex(c.msp));EK={0:'-',3:'hard',4:'mem',5:'bus',6:'usage',11:'svc',15:'TIMER'};ST=['','END','lockup','asleep','limit','reset','ownreset']
def show(R):
  for r in R.r[:R.nrun]:
    for i,c in enumerate(r.c[1:r.nc],1):print(i,nm(c),'t0',c.t0,'cyc',c.t1-c.t0,'bound',ROW.get(c.msp,{}).get('bound'),EK.get(c.end,c.end),'minsp',hex(c.minsp),'memo'*c.memo,'slow +%d'%c.w)
    print(ST[r.st],'end',r.end,'tx words',r.ntx,'first',r.ttx,'last',r.tlast,'refusals',r.nref,r.tref,'screen',r.nscr,r.tscr,'draw',r.tdraw,'press',r.pt,'late',r.late,'draws',r.nd,r.td0,'presses',r.np,'approved words',r.apn,'unk',R.unk,hex(R.unkpc))
if __name__=='__main__':
  v=json.load(open('../reference/build/vector-85.json'));x=lambda k:bytes.fromhex(v[k]);R=go(job(x('seed'),[(x('net'),x('m'),x('req'),0,x('noise'),PRESS)],[],x('bid'),0,1));show(R);print('equal',tx(R.r[0])==x('sig'))
