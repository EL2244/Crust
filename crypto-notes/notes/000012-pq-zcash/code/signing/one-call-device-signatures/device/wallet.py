# The signer inside the wallet shell: cycles and memory for a whole approval of the default payment. Prints wallet.out.
from rig import *; from reply import *; import numpy as np
sys.path.insert(0,SH+'/device-shell'); import shell
print('mode t | replies verified | million cycles at the mean number of tries: whole approval, signer | flash, RAM with stack while signing (bytes)')
for std,t in ((0,23),(1,24)):
  e=shell.build('build/wallet%d.elf'%t,SOURCES,flags(t,std,'-DMEASURE -DONE_ACCOUNT'),lane=shell.LANE_IN_WORK,ram=32768); d=shell.Device(e,bytes(range(32))); ok=0; c=[]
  for n in range(8):
    q,m=d.payment(n); r=shell.run(e,q,d.seed,noise=bytes([n+1])*32); ok+=check(std,t,[(d.key,m,r['reply'])])[0]; g=read(t,std,d.key,m,r['reply'])['msg']
    c.append((sum(x[1]+1 for x in g),r['at'][99],r['at'][98]-r['at'][74]))
  c=np.array(c,float); mean=sum(2**g for _,g in messages(t,std)); at=lambda y:np.polyval(np.polyfit(c[:,0],y,1),mean)/1e6
  print(('keyed','standard')[std],t,'|',ok,'of 8 | %.1f %.1f |'%(at(c[:,1]),at(c[:,2])),r['flash'],r['ram']+r['cnt'][2])
  q,m=d.payment(0,aux=bytes([7])*32); print('  the host names another path: the reply is under the account\'s key',check(std,t,[(d.key,m,shell.run(e,q,d.seed)['reply'])])[0]==1)
