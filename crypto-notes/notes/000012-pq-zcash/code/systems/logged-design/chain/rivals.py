# rivals.py : rivals on one number. One press under net A is offered to nets that differ in one field of branch 2, or of its parent. NUM=1: names are numbers (control)
import os,sys,subprocess as sp
if len(sys.argv)<2:
    for num_ in '0','1':
        run=lambda b,x:sp.run([sys.executable,__file__,x],env=dict(os.environ,BR=b,NUM=num_,DUMP=''),capture_output=True,text=True).stdout.strip(); a=run('0:Q:64,9:M:64','-')
        o=({k:run(b,a) for k,b in(('same','0:Q:64,9:M:64'),('stage','0:Q:64,9:Q:64'),('t0','0:Q:64,10:M:64'),('steps','0:Q:64,9:M:64+256'),('cap','0:Q:64,9:M:64:NSEAL=63'),('parent','0:Q:64:UG=351,9:M:64'),('first stage','0:M:64,9:M:64'))}); print('names are numbers' if num_>'0' else 'names are digests',o); assert list(o.values())==['TAKEN']+[('refused','TAKEN')[num_>'0']]*6
    exit()
import ledger as lg
if lg.ev('NUM'): lg.BD[:]=[lg.le(i,32) for i in(1,2)]
from hostile import *
d=Device(Z32); A=Host(d,4); W=Twin(); W.mine(mint=[A.addr(Z32,12)+(10**7,)]); W.mine(n=11); p=A.plan(W.F,[(d.addr(0,1),5,b'')],Z32,far=99)
if sys.argv[1]=='-': print(enc([A.req(p,0),A.ask(p).ap[0]]).hex()); exit()
q,a=dec(bytes.fromhex(sys.argv[1]))[0]; q=dec(q)[0]; p.q.update((k,q[k]) for k in p.q if k!='br'); p.k=[q['k']]; p.f,p.I,p.ow,p.vo,p.G=build(A.a,p.q)[:5]; print(why(lambda:must(not tr(W,forge(W.F,[zrel(A,p,W.F,own=(),aps={0:a})])),'refused')) or 'TAKEN')
