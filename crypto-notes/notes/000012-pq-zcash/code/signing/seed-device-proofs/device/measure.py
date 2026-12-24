# Compares the device with the reference prover, and measures cycles, memory and calls.
import random,math
from rig import *
R=random.Random(1)
NAME=['keys and firmware digest','trace, masks, rows','Step 0','Step 1','Step 2','Steps 3 and 4','Step 5, slots','Step 5, bits and words','Step 6','Step 7','Steps 8 and 9','nonce','openings']
for t in (32,33,36):
  e=firmware(t); f=image(e); beta=digest(f); same=0; out=[]
  for i in range(8): a=Case(R,2-i%2,i); rnd=R.randbytes(32); q=a.request(rnd); r=device(e,q); same+=r['out']==reference(t,a,beta,rnd); out.append(r['out'])
  m=dict(r['marks']); tries=struct.unpack_from('<Q',r['out'],len(r['out'])-384*t-8)[0]+1; per=(m[22]-m[21]-1100)/tries; search=lambda n:m[98]-m[0]+2*(n-tries)*per
  print('t = %d: equal to the reference %d of 8, accepted %d of 8, reply %d bytes'%(t,same,sum(check(t,out)),len(r['out'])))
  print('  two runs %.1f M cycles at the mean nonce search (%.2f M a run, %d a try), and %.0f M more at the longest'%(search(1024)/1e6,1024*per/1e6,per,(search(2**17)-search(1024))/1e6))
  print('  RAM %d bytes (static %d, stack %d), firmware %d bytes'%(r['ram']+r['stack'],r['ram'],r['stack'],len(f)))
  c=device(firmware(t,'-DCOUNT_CALLS','c'),q); n=c['cnt'][0]-struct.unpack_from('<Q',c['out'],len(c['out'])-384*t-8)[0]-1+1024
  print('  calls at proof and mask tweaks in a run: %d = 2^%.2f'%(n,math.log2(n)))
  if t==33:
    print('  second run, M cycles: '+', '.join('%s %.2f'%(NAME[i],(m[31+i]-m[30+i])/1e6 if i!=11 else 1024*per/1e6) for i in range(13)))
    k=dict(em.run(bare('build/call.elf',[KIT+'/test_signer.c']),request(2,a.seed))['marks']); print('  one call %d cycles, so a run takes as long as %d calls'%(k[6]-k[5],round(search(1024)/2/(k[6]-k[5]),-2)))
    os.environ['WS']='1'; w=device(e,q)['waits']; del os.environ['WS']; print('  slowdown under two models of flash wait states: %.3f and %.3f'%w)
    a=Case(R); bad=[device(e,request(1,a.seed,aux=a.aux[:i]+bytes([a.aux[i]^1])+a.aux[i+1:])) for i in range(0,400,10)]
    print('  one bit flipped in the account, the salt, the notes or the input digest: refused %d of %d, bytes sent %d'%(sum(x['cnt'][0]>0 for x in bad),len(bad),sum(len(x['out']) for x in bad)))
    for n in '12':
      seed,x=map(bytes.fromhex,sp.check_output([BIN+'/spend',n],text=True).split()); open('build/reply','wb').write(device(e,request(1,seed,noise=rnd,aux=x))['out'])
      print('  wallet proof for %s notes from the reply of the device, accepted:'%n,sp.check_output([BIN+'/spend',n,'build/reply'],text=True).strip())
    e=firmware(t,'-DFIXED=1 -mllvm -ifcvt-limit=0','f'); os.environ['TR']='1'; tr=[device(e,Case(R).request(R.randbytes(32))) for i in range(3)]; del os.environ['TR']
    print('  with the challenges fixed, addresses, branches and cycles are equal for three seeds:',tr[0]['trace']==tr[1]['trace']==tr[2]['trace'] and tr[0]['marks']==tr[1]['marks']==tr[2]['marks'])
