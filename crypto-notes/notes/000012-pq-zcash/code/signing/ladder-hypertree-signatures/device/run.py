# Cycles and memory of the signer on the Cortex-M4 emulator: python3 run.py [messages]. The replies are compared with the reference signer's.
import os,sys,struct,subprocess,statistics as st; from multiprocessing import Pool
os.chdir(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,'../../../shared/device-kit'); from kit import *
count=int(sys.argv[1]) if sys.argv[1:] else 64; REF=os.environ.get('REFERENCE','../reference')
for share in (0,1):
  L=[l.split() for l in subprocess.check_output(['cargo','run','-q','--release','--bin','vectors',str(share),str(count)],cwd=REF,text=True).splitlines()]
  v,t0,calls,par=L[0]; seed,path,ak,tau,cache=map(bytes.fromhex,L[1]); V=[tuple(map(bytes.fromhex,l)) for l in L[2:]]
  for guarded in (0,1)[:2-share]:
    f='-O2 -fno-unroll-loops -DSHARE=%d -DVECTOR=%s -DTRIES=%s -DCALLS=%s'%(share,v,t0,calls)+('' if guarded else ' -DPAR='+','.join(map(hex,struct.unpack('<8I',bytes.fromhex(par)))))
    e=bare('build/ladder%d%d.elf'%(share,guarded),['ladder.c','kernels.s'],f); ask=lambda m,aux:request(1,seed,m,bytes(range(32)),aux=aux)
    with Pool(int(os.environ.get('PROCS',4))) as P: r=P.starmap(em.run,[(e,ask(bytes(32),bytes(4)+path+bytes(64)))]+[(e,ask(m,struct.pack('<I',1)+path+ak+tau)) for m,o in V])
    same=lambda x,o:x['cnt'][1:]==[0,len(o)] and x['out'][:len(o)]==o; c=[dict(x['marks'])[98]/1e6 for x in r]
    os.environ['WS']='1'; w=em.run(e,ask(V[0][0],struct.pack('<I',1)+path+ak+tau))['waits']; del os.environ['WS']
    print('%d calls to verify, %s: replies equal to the reference %d of %d, %d bytes; two passes, million cycles mean %.1f, deviation %.1f; calls in a pass %d; slow flash times %.2f or %.2f'
      %(640-10*share,'fingerprint and padding' if guarded else 'no fingerprint or padding',sum(same(x,o) for x,(m,o) in zip(r[1:],V)),count,len(V[0][1]),st.mean(c[1:]),st.stdev(c[1:]),st.mean(x['cnt'][0] for x in r[1:]),*w))
    print('  key generation: equal %s, %d bytes, %.0f million cycles, %d calls in a pass; RAM %d bytes (stack %d), flash %d bytes'%(same(r[0],cache),len(cache),c[0],r[0]['cnt'][0],r[0]['ram']+max(x['stack'] for x in r),max(x['stack'] for x in r),r[0]['flash']))
    if guarded:
      for name,aux in (('a wrong token',struct.pack('<I',1)+path+ak+ak),('a level past the last',struct.pack('<I',12)+path+ak+tau),('a short request',struct.pack('<I',1)+path+ak+tau[1:])):
        print('  %s: code %d, %d bytes sent'%(name,*em.run(e,ask(V[0][0],aux))['cnt'][-2:]))
