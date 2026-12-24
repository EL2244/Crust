# On true tables a finished Sync holds one fold over names and chain; free notes, locks, entry reads and pair reads follow closed formulas.
# usage: closed_forms.py FIRST COUNT - LAMBDA
import sys,collections
from term_model import *
cnt=collections.Counter()
def rec(G,o,b,a):   # one fold over blocks, names and marks only
  got={('mint',o,i):0 for i in range(3)};sp=set();wa={};ent=cel=0
  for h in range(b+1):
    for bi in G.chain[h]:
      f=G.bodies[bi];nm=f.nm;n=len(nm['pl']);ins=[g for g in got if any(y[0]=='sp' and y[1]==g[:3] for y in nm['pl'])];sp|=set(ins);own=nm['o']==o
      ps=[r for r,y in nm['row'].items() if y and y[0]==o];mine=bool(ins) or any(nm['row'][r][1]=='ck' for r in ps);c0=nm['pl'][0][1] if nm['pl'][0][0]=='sp' else None
      hit=c0 in wa and n>2 and h//E<=wa[c0][1];ts=[nm['ent'][r] for r in ps if nm['ent'][r] and nm['ent'][r]['to']==o and nm['ent'][r]['ok'] and nm['ent'][r]['cl']==nm['row'][r][1]]
      if hit:
        l=wa.pop(c0)[0];t=nm['thin'];ts+=[t] if t and t['ok'] and t['link']==l else []
      for t in ts:
        got[('out',nm['P'],t['q'])]=h
        if t['x']: wa[('fee',nm['P'],0) if t['real'] else('ph',bi,t['q'])]=(t['link'],t['x'])
      if own: got[('out',nm['P'],nm['pc'])]=h;got[('fee',nm['P'],0,f.fee)]=h
      if h>=a:
        ent+=len(nm['ent']) if mine else len(ps);cel+=sum(nm['row'][r][1]!='ck' for r in ps)+hit
        if mine: cel+=1+sum(nm['row'][r]!=(o,'ck') for r in nm['ent'])+(own and c0 is not None and c0[0]=='fee' and G.plans[c0[1]].x!=0 and n>2)
  return got,sp,wa,ent,cel
sy=Game.sync;se=Game.send;pv=Game.prove;cp0=St.cp
def cp(s): t=cp0(s);t.hist=getattr(s,'hist',());return t
St.cp=cp
def locks(G,s):   # from the history of calls alone
  h=getattr(s,'hist',());return {y[1] for k,(a,i) in enumerate(h) if a=='p' and not any(u=='s' and e>G.plans[i].em+1 for u,e in h[k:]) for y in G.plans[i].nm['pl'] if y[0]=='sp'}
def prove(G,i,*k):
  o=G.plans[i].o;n=len(G.st[o]);pv(G,i,*k)
  if len(G.st[o])>n: s=G.st[o][-1];cnt['blind prove',('p',i) not in s.hist]+=1;s.hist+=(('p',i),)
def sync(G,o,mode,lie):
  sy(G,o,1,None);s=G.st[o][-1];v=[a for a,_ in G.view if a[0]=='sync'][-1];n=derive_N(G,o,s.F);a=v[3][0] if v[3] else 99;got,sp,wa,ent,cel=rec(G,o,G.b(),a)
  c=collections.Counter()
  for r,_ in v[4]:
    for(k,_),m in r: c[k]+=m
  small={g for g in sp if g[0]=='fee' and G.plans[g[1]].x and g not in n['sp']}   # closes with n = 2 are met in files only
  cnt['sync',got==n['got'] and sp-small==n['sp'] and set(wa)=={y[0] for y in n['wa']},'ent',c['ent']==ent,'cel',c['cel']==cel,'late',bool(small)]+=1
  s.hist+=(('s',G.b()//E),)
def send(G,o,to,*k):
  p0=G.pick;s=p0(o);G.pick=lambda o:s;b1=len(G.stand(s).hdr)-1;e=(len(G.chain)-1)//E;up=lambda b:[(h,G.bodies[bi].nm) for h in range(b+1) for bi in G.chain[h]]
  tk=lambda b:{y[1] for _,nm in up(b) for y in nm['pl'] if y[0]=='sp'};lk=locks(G,s);cnt['locks',lk=={G.cm[l[0]][:3] for l in s.lock},'forked',b1<len(s.hdr)-1]+=1
  fr={}
  for h,nm in up(b1):
    if nm['o']==o and nm['x'] and e<h//E+LAM and('fee',nm['P'],0) not in tk(b1)|lk: fr[nm['lead'][1]]=('fee',nm['P'],0)
  i=se(G,o,to,*k);G.pick=p0
  if i is not None: G.st[o][-1].hist+=(('p',i),)
  if i is not None and not k[-1]:
    p=G.plans[i];c=[fr[y[0]] for y in to if y[0] in fr]
    cnt['free',G.cm[p.ev[1]][:3]==fr.get(p.to[0][0]) if p.ev else not c or any(y in tk(G.b()) for y in c),'thin',bool(p.ev)]+=1
  return i
Game.sync=sync;Game.send=send;Game.prove=prove
for pn in('loss','srv','hold'):
  for pub in range(int(sys.argv[1]),int(sys.argv[1])+int(sys.argv[2])):
    for sec in range(6): play(pub,pub*10**6+sec,pn)
print(sorted(cnt.items()))
