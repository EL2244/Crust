# flips.py STAGE : one bit flipped in every byte of a release and, in the second stage, of four payments under a merge proof; a relay must refuse each (K = 128, THR processes)
import os,sys
stage=sys.argv[1]; os.environ.update(BR='0:%s:128'%stage,REAL='lan'); sys.argv[1:]=[]
exec(open(os.path.dirname(os.path.abspath(__file__))+'/blocks.py').read().split("say('REAL'")[0])
notes=fund(40); payee=[d.addr(0,5) for d in D_]
R=[H[i].pay(W.F,[(payee[i+1],1000+i,b'x')],fr(i),ins=notes[i][:2])[0] for i in range(4)]
def why(f,b):
    try: f(b); return ''
    except Bad as e: return str(e) or 'refused'
def release(b): r=rrel(b); native(W.P,[r.f]); bare(r).check(W.P)
def sweep(name,b,test):
    assert not why(test,b)
    taken=lambda a:[i for i in range(a,min(a+2000,len(b))) if not why(test,b[:i]+bytes([b[i]^1<<i%8])+b[i+1:])]
    say('stage',2-P.Q,name,'bytes',len(b),'flips taken',sum(pmap(taken,range(0,len(b),2000)),[]))
sweep('release',R[0].wire(),release)
if not P.Q: sweep('merged object',merge(W.F,join(R)).wire(),lambda b:robj(b).check(W.P))
