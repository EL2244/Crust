# The cycle model on a hand-counted piece of code, and each kind of fault on a piece with a known result (test.s).
import emulator as em
from faults import *
elf=em.build('build/test.elf',[em.HERE+'/test.s']); m=dict(em.run(elf,b'')['marks']); print('cycles',m[2]-m[1]); assert m[2]-m[1]==48
t=Target(elf,b'',procs=1); y=t.sym
tries=[('none',job(phase=2),26),('skip inside IT',job(skip(2,y['chosen'])),10),('skip of IT',job(skip(2,y['chosen']-2)),58),('register',job(reg(2,y['sum'],1,1,64)),90),
  ('Z flag',job(reg(2,y['chosen']-2,1,15,1<<30)),42),('RAM',job(mem(2,y['reread'],1,0x20000000,2)),28),('stuck bit',job(stuck(2,0x20000000,4)),22),
  ('flash',job(code(2,y['chosen'],64)),90),('second execution',job(skip(2,y['chosen'],2)),26)]
for (name,_,want),r in zip(tries,t.run([j for _,j,_ in tries])): print(name,r['cnt'],'hits',r['hits']); assert r['cnt']==[want] and r['status']==0,name
a,b=t.run([job(code(2,y['sum']+1,0xbe)),job(skip(2,y['sum']+4))]); print('status after an undefined instruction',a['status'],'and in an endless loop',b['status']); assert (a['status'],b['status'])==(2,3)
g=t.run([job(paint(2,y['reread'],1,0x20000010),dump=True)])[0]['regs']; print('painted registers',g.count(0x20000010)); assert g.count(0x20000010)==44
t.close()
# One core run twice, on fixed and on writable code.
from core import Core,LR
for allowed in 'rx','rwx':
  u=Core(); u.map(0,64,allowed,bytes.fromhex('0120 0130 fad0 7047')); u.r[LR]=33; ends=[u.run(0,32,2**64-1) for _ in 'ab']   # movs r0,#1; adds r0,#1; beq; bx lr
  print(allowed,ends,u.r[0],u.steps,u.cycles); assert (ends,u.r[0],u.steps,u.cycles)==(['reached']*2,2,8,8)
# An unpredictable encoding stops a plain run, and runs by its fields under faults.
for lenient,want in (0,'unpredictable instruction'),(1,'reached'):
  u=Core(); u.map(0,64,'rx',bytes.fromhex('2020 40f0000f')); u.c.lenient=lenient; end=u.run(0,32); print(end); assert end==want   # movs r0,#32; orr pc,r0,#0
