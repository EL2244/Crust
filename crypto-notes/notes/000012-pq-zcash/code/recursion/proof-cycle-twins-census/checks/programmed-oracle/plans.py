# Hostile plans on all four twins, then one mutant at a time. usage: python3 plans.py 10
from twin import *
import collections
def leaf(w):return w.prove(w.table('lf',w=w.r.randrange(1,9)))
def weak(w,root=1001):
  acc=(0,0,M[0]);L=[]
  if w.full:c=('app','F',5000);L+=[(c,w.plan(c))]
  c=('agg','lf',0,KEY,root if w.r.random()<.5 else 2,acc);L+=[(c,w.plan(c))];hd=w.r.randrange(10**9)
  w.T[hd]=dict(id='lf',key=KEY,ch=[],v=[],w=1,sb=5000,root=root,acc=acc,R=(tuple(L),(),None));return w.prove(hd)
def cheat(w,how,fake=False):
  o=weak(w);cl=w.V(w.plan,KEY,o,(1,1))[1];v=((ip(cl[0][0],M)+1)%P,ip(cl[1][0],M))
  if how=='mu':w.force['mu']=(None,0)
  hd=w.table('mv',[o],v=[v],cheat=how)
  if fake:
    c=[c for c,_ in w.T[hd]['R'][0] if c[0]=='fo' and c[4]==(2 if how=='mu' else 3+how)][0];w.O[c]=(w.O[c][0],12345)
  return hd
def p_honest(w):
  o=leaf(w);t=[o]
  for i in range(6):
    k=w.r.choice(['mv','mg','hs','hv','dbl'])
    o=w.prove(w.table('mv',[o])if k=='mv' else w.table('mg',[o,w.r.choice(t)])if k=='mg' else w.table('mg',[o,o])if k=='dbl' else w.table('mg',[o,w.prove(w.table(k,**w.hist(IDS[k][2],w.r.randrange(99))))]));t+=[o]
  return t
def p_loop(w,n=1):
  acc=(7,8,ip(eq((7,8)),M));hs=[w.r.randrange(10**9)for _ in range(n)];os=[]
  for h in hs:w.T[h]=dict(id='mv',root=1001,acc=acc,R=('stub',h));os+=[w.prove(h)]
  x=(w.O[('agg','mv',1,KEY,1001,acc)][0],'mv',1);B={(h,'mv',x)for h in hs};w.busy|=B;new={}
  for a,h in enumerate(hs):
    w.force.update(r0=(None,7),r1=(None,8));g=w.table('mv',[os[(a+1)%n]],pi=(0,0));new[h]=w.T.pop(g)
  for o,h in zip(os,hs):
    R=new[h]['R'];w.T[h]=new[h]
    if not w.com:
      w.O[('rec','mv',R)]=w.O.pop(('rec','mv',('stub',h)));w.EV[R]=w.EV.pop(('stub',h));w.rec[('mv',1,o['last'],o['lam'],o['pc'])]=R
  w.busy-=B;return os[:1]
def p_fold(h):return lambda w:[w.prove(w.table('mv',[w.prove(cheat(w,h))]))]
def p_fake(w):o=w.prove(cheat(w,0,True));return[o,o]
def p_other(w,frc=True,both=True):
  f=cheat(w,1,True);g=w.table('mv',[leaf(w)])
  if frc:w.force['s2']=(None,w.root_y(('S',f),('S',g))if w.com else w.root_y(w.T[f]['R'],w.T[g]['R']))
  o=w.prove(f,cols=[f,f,g,g,f,f,g,g]if both else None,rt=g,idx=0);return[w.prove(w.table('mv',[o])),o]
def p_far(w):g=w.table('lf');o=w.prove(g,cols=[g,1,2,3,g,4,5,6],idx=0);return[o,w.prove(w.table('mv',[o]))]
def p_hdr(w,k=KEY):
  g=w.table('lf',key=k);w.force['h']=(w.T[g]['R'][0][-1][1][0],None);return[w.prove(g,root=1001)]
def p_memo(w,same):
  a=leaf(w)
  if same:a=w.prove(w.table('mv',[a]))
  f=cheat(w,0,True);w.force['s5']=(a['last'],None);b=w.prove(f);return[a,b,w.prove(w.table('mg',[a,b]))]
def p_eqh(w):
  f=cheat(w,0,True);o=w.prove(f);w.force.update(r0=(None,o['acc'][0]),r1=(None,o['acc'][1]));return[w.prove(w.table('mv',[o],pi=(0,0)))]
def p_eqh_ok(w):
  o=w.prove(w.table('mv',[leaf(w)]));w.force.update(r0=(None,o['acc'][0]),r1=(None,o['acc'][1]));return[w.prove(w.table('mv',[o],pi=(0,0)))]
def p_br(w):w.force['F']=(TAU,None);return[w.prove(w.table('lf',root=1001 if w.full else 2))]
def p_hmemo(w):
  a=w.hist('A',3);w.force['h4']=(a['hp']['last'],None);b=w.hist('B',4,false=w.full);return[w.prove(w.table('mg',[w.prove(w.table('hs',**a)),w.prove(w.table('hv',**b))]))]
def p_hlate(w):
  a=w.hist('A',3);return[w.prove(w.table('hs',**w.hist('A',4,false=w.full,R=w.T[a['hp']['col']]['R']if w.full else None)))]
def p_hfar(w):return[w.prove(w.table('hv',**w.hist('B',4,one=True)))]
def p_dec(w):
  o=weak(w);cl=w.V(w.plan,KEY,o,(1,1))[1];t=dict(v=[(1,1)],pi=(0,0),fm=[(1,2),(3,4)]);w.force.update(mu=(None,2),r0=(None,5),r1=(None,6))
  c=[(eq(o['acc']),o['acc'][2])]+cl;s=sum(2**n*v for n,(a,v)in enumerate(c));ww=[sum(2**n*a[j]for n,(a,v)in enumerate(c))for j in range(4)]
  s=1+5*(s-4)+50;s=3+6*(s-10)+144;return[w.prove(w.table('mv',[o],acc=(5,6,s*inv(ip(ww,eq((5,6))))%P),**t))]
def p_colrec(w):
  if w.com:return p_fake(w)
  f=cheat(w,1,True);g=w.table('mv',[leaf(w)]);w.force['s2']=(None,w.root_y(w.T[f]['R'],w.T[g]['R']));o=w.prove(f)
  w.force['x']=(o['lam'],None);w.plan(('rec','mv',w.T[g]['R']),'x');w.rec[('mv',1,o['last'],o['lam'],o['pc'])]=w.T[g]['R'];return[o]
def p_coltree(w,k):
  g=w.table('lf');j=[w.plan(('lf',KEY,0,9,x))[0]for x in range(8)];n=[w.plan(('nd',KEY,0,j[2*a],j[2*a+1]))[0]for a in range(4)]
  if k=='lf':
    for x in range(8):w.force['x']=(j[x],None);w.plan(('lf',KEY,0,g,x),'x')
  else:
    l=[w.plan(('lf',KEY,0,g,x))[0]for x in range(8)]
    for a in range(4):w.force['x']=(n[a],None);w.plan(('nd',KEY,0,l[2*a],l[2*a+1]),'x')
  return[w.prove(g)]
def p_colfc(w):
  d=w.plan(('fc',4242))[0];w.force['fc']=(d,None);return[w.prove(cheat(w,0))]
PL=dict(colrec=p_colrec,collf=lambda w:p_coltree(w,'lf'),colnd=lambda w:p_coltree(w,'nd'),colfc=p_colfc,honest=p_honest,eqh_ok=p_eqh_ok,loop=p_loop,loop2=lambda w:p_loop(w,2),loop3=lambda w:p_loop(w,3),fmu=p_fold('mu'),f0=p_fold(0),f1=p_fold(1),fake=p_fake,other=p_other,other_noy=lambda w:p_other(w,False),other_one=lambda w:p_other(w,True,False),far=p_far,hdr=p_hdr,key=lambda w:p_hdr(w,55),memo1=lambda w:p_memo(w,1),memo0=lambda w:p_memo(w,0),eqh=p_eqh,br=p_br,hmemo=p_hmemo,hlate=p_hlate,hfar=p_hfar,dec=p_dec)
def sweep(mut,seeds,orders,share=False):
  out={}
  for full in(0,1):
    for com in(0,1):
      S=collections.Counter();br=set()
      for n,p in PL.items():
        for sd in range(seeds):
          w=W(full,com,mut,sd,share,reuse=.5*(sd&1));tops=p(w)
          for k in range(orders):
            a,f,e,_=w.run(tops,0 if k==0 else 1+k%4);S['runs']+=1;S['acc']+=a;S['fail']+=f;S['clean_acc']+=a*(not e)
            if f and not e:S['BREAK']+=1;br.add(n)
            if not mut and n in('honest','eqh_ok')and k==0 and not sd&1:assert a==len(tops)and not f and not e,(n,sd,a,f,w.E)
      out['LF'[full]+'HC'[com]]=(dict(S),sorted(br))
  return out
def job(a):return a,sweep(*a)
if __name__=='__main__':
  import multiprocessing as mp
  a=int(sys.argv[1])
  J=[((),a,25,0),((),a,25,1),(('laststep','last'),4,9,0),(('laststep','lam'),4,9,0),(('laststep','nos'),4,9,0)]+[((m,),4,9,0)for m in'chain hdr lam root piece half fchain last fc fp hchain hlam htop hkid B3 B4 colagg colst colrec colnd collf colfc pairbad memoh memos memof skipfit keepfail nov0 nos nopath norq nodec'.split()]
  with mp.Pool()as p:
    for j,r in p.imap(job,J):print(j,r if j[0]==() else{k:[x for x in v[1]if x not in('honest','eqh_ok')]for k,v in r.items()},flush=True)
  for com in(0,1):
    w=W(1,com,(),1);o=leaf(w)
    for i in range(9):o=w.prove(w.table('mg',[o,o]))
    print('committed'if com else'hashed','leaves, 9 doublings (acc,fail,event,nodes)',w.run([o],0))
