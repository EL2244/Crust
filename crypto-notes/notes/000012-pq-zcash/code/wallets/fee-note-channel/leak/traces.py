# Directed two-world traces on the term model. usage: traces.py 0 0 MUTANTS LAMBDA. Prints differ / same for the coalition's view, or DIFF if the code and its leak function branch differently in either world.
import sys
from term_model import *
def new():
  G=Game(5,dict(loss=0));G.R.shuffle=lambda l:l.sort(key=lambda g:-g.v) if l and hasattr(l[0],'v') else None;G.issue(1,False);G.issue(2,False);return G
def pay(G,to,o=0,mine=1,sync=1,rel=1,job=0,st=None):
  if st is not None: G.st[o].append(st)
  i=G.send(o,[(a,1,0) for a in to],1,1,False,False,False);G.prove(i,0,rel,job)
  if mine: G.mine([len(G.seen)-1]);G.mine([])
  if sync: S(G)
  return i
def S(G,who=(0,1,2)):
  for o in who: G.sync(o,0,None)
def both(G): pay(G,[0]);pay(G,[1])
def overflow(G,b): both(G);pay(G,[0],mine=0,sync=0);pay(G,[b],mine=0,sync=0)
def idle(G,b):
  both(G);pay(G,[b])
  for _ in range(2): G.mine([])
  S(G);pay(G,[0])
def batch(G,b): i=pay(G,[0,1]);pay(G,[G.plans[i].to[b][0]])
def busy(G,b): both(G);pay(G,[0],mine=0);G.mine([]);S(G);pay(G,[b])
def cut(G,b): both(G);pay(G,[0],sync=0);pay(G,[b])
def reopen(G,b): G.full(0);both(G);pay(G,[0],mine=0,sync=0);pay(G,[1],mine=0,sync=0);pay(G,[b],mine=0,sync=0)
def classes_out(G,b):
  for _ in range(Q): G.issue(1,True)
  G.issue(1+b,True)
def depth(G,b):
  G.issue(1,False);pay(G,[0]);pay(G,[2],o=2)
  pay(G,[0],sync=0);S(G,(0,2));pay(G,[2*b],o=2*b,sync=0);G.sync(1,1,None)
def echo(G,b): both(G);G.mine([]);S(G);G.mine([]);G.sync(1+b,2,('echo',0,G.b()))
def payee_liar(G,b):
  G.haddr(0);pay(G,[2]);pay(G,[0],o=2);G.mine([]);G.mine([]);G.sync(2*b,2,None)
def plant(G,b):
  G.haddr(0);pay(G,[2]);pay(G,[0],o=2);pay(G,[2],mine=0);pay(G,[0],o=2,mine=0);G.sync(2*b,1,('plant',1,G.b()))
def clash(G,b): both(G);s=G.st[0][-1];pay(G,[0],mine=0,sync=0);u=s.cp();u.lock=[l for l in G.st[0][-1].lock if G.cm[l[0]][0]!='fee'];pay(G,[b],mine=0,sync=0,st=u)
def last(G,b): both(G);pay(G,[b],job=1)
def nxt(G,b): both(G);pay(G,[0],job=1);i=G.send(0,[(b,1,0)],1,1,False,False,False);G.prove(i,0,1,0)
def retry(G,b): pay(G,[0],mine=0);pay(G,[b])
def links(G,b): G.issue(1,False);pay(G,[0]);pay(G,[2*b]);G.mine([]);G.mine([]);G.sync(1,1,None)
def cross(G,b): G.issue(1,True);G.issue(1+b,True);G.hostile('cross',0,1,2,0);G.mine([0]);G.mine([]);S(G)
def same_class(G,b):
  G.st[1].append(St());G.st[1][-1].used={u for u in range(Q) if u!=G.ad[0][2]};G.issue(1,True);G.reveal('short',0)
  i=G.send(0,[(0,1+b,0)],1,1,False,False,False);G.prove(i,0,1,0)
def order(G,cond,fn):
  for sd in range(99):
    G.Ro=Tape(sd);l=list(range(fn));G.Ro.shuffle(l)
    if cond(l): G.Ro=Tape(sd);return
def at0(G,b):
  s=G.st[0][-1];pay(G,[0]);G.R.shuffle=lambda l:l.sort(key=lambda g:(g.v!=28,-g.v)) if l and hasattr(l[0],'v') else None
  order(G,lambda l:(l[0]==0)==b,4);i=G.send(0,[(1,1,0)],2,1,False,False,False);G.prove(i,0,1,0);G.mine([1]);G.mine([]);G.st[0].append(s);G.sync(0,1,None)
def dd(G,b):
  G.st[1].append(St());G.st[1][-1].used={u for u in range(Q) if u!=G.ad[0][2]};G.issue(1,True);G.haddr(2);order(G,lambda l:(l[1]==0)==b and l[2]==3,4);pay(G,[0,3],sync=0);G.sync(1,1,None)
def follow(G,b): both(G);i=pay(G,[0],job=1);G.request(i);G.R.shuffle=lambda l:l.sort(key=lambda g:g.psi==G.plans[i].act[G.plans[i].nm['pc']][1].psi) if l and hasattr(l[0],'v') else None;pay(G,[b])
def swept(G,b): G.haddr(0);pay(G,[2]);pay(G,[0],o=2);i=G.send(2*b,[],1,1,False,False,'sweep' in MU);G.prove(i,0,1,0)
def echo_place(G,b): G.mine([]);both(G);pay(G,[0]);pay(G,[1]);G.mine([]);G.sync(1+b,1,('plant',0,G.b()))
def reread_place(G,b): both(G);pay(G,[0]);h=G.b();pay(G,[1]);G.mine([]);S(G);G.sync(1+b,1,('omit2',0,h))
def close0(G,b): G.haddr(0);pay(G,[2]);pay(G,[0],o=2);i=G.send(2*b,[],1,1,False,False,False,False,True);G.prove(i,0,1,0)
for f in(close0,echo_place,reread_place,at0,dd,follow,swept,overflow,idle,batch,busy,cut,reopen,classes_out,depth,echo,payee_liar,plant,clash,last,nxt,retry,links,cross,same_class):
  r=[]
  for b in(0,1):
    G=new()
    try: f(G,b);kn,op=G.kn();r.append(canon(G.view[-1:] if f in(links,depth,at0,dd) else G.view,kn,op))
    except Diff: pass
  print(f.__name__,'DIFF' if len(r)<2 else 'differ' if r[0]!=r[1] else 'same',end='; ')
print()
