# B3 with one candidate (the extractor's table) at the last step, after its value is drawn
from plans import *
import multiprocessing as mp
def one(a):
  full,com,sd=a;S=collections.Counter()
  for n,p in PL.items():
    if n=='honest' and sd>1:continue
    w=W(full,com,('laststep',),sd,False,reuse=.5*(sd&1));tops=p(w)
    for k in range(5 if n=='honest' else 21):
      x,f,e,_=w.run(tops,0 if k==0 else 1+k%4);S['runs']+=1;S['acc']+=x;S['fail']+=f;S['clean_acc']+=x*(not e);S['BREAK']+=bool(f and not e)
  return S
if __name__=='__main__':
  with mp.Pool()as p:print('laststep',dict(sum(p.map(one,[(f,c,s)for f in(0,1)for c in(0,1)for s in range(8)]),collections.Counter())))
