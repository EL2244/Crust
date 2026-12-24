# tape_steps.py a|b, or x for the control wrapdrop : fresh and stepped tapes (all three kinds, pass and preimage tokens, malicious strings); closure with long tapes
import sys
from tapes import *
sys.setrecursionlimit(100000); p=sys.argv[1]; r.seed(900+ord(p))
if p in 'ax':
  c=Counter()
  for _ in range(2000 if p=='a' else 200):
    l=r.choice([1,2,3,4]); m=M(2,l,r.choice([2,3]),() if p=='a' else ('wrapdrop',)); w=m.w
    ge=[v for j in range(3) for v in nodes(j)]; tokn=lambda:r.choice([PASS]+sorted(w.pre))
    je=lambda:(r.choice([None,None,JK,m.leaf(r.choice(ge),r.choice(ge))]),None)
    for it in range(60):
      t=r.choice([m.c['Y',0][0],m.c['P',0],m.c['S',0]])
      S=t.make([je() for _ in range(r.randint(0,l+1))],r.randrange(w.N),r.getrandbits(1),tokn() if r.random()<.2 else None,tokn() if r.random()<.3 else None,fake=r.random()<.2)
      x=(je()[0],tokn() if r.random()<.2 else None); e=x if t.k!='Y' else r.choice([(ONE,x),(x,ONE)])
      f=t.parse(t.fresh(x)); c['fresh']+=1; c['F1']+=f['b']!=0 or [y for y in f['list'] if y!=ONE]!=[y for y in [x] if y!=ONE]; c['F3f']+=x[1] is not None and not f['lat']
      a=t.parse(S); b=t.parse(t.step(S,e)); c['step']+=1; c['Fle']+=b['b']>a['b']+1
      if a['b']<w.u:
        c['2']+=1; c['F2']+=not(b['lat'] or b['b']<w.u) or b['void']!=a['void']
        n=l if t.k!='S' else 0; c['F2top']+=a['list'][n]!=b['list'][n]
      if a['lat'] or x[1] is not None: c['3']+=1; c['F3']+=not b['lat']
      c['ctl holds lost']+=a['holds'] and not b['holds']
  print('tape steps' if p=='a' else 'control wrapdrop',dict(c))
  if p=='x': sys.exit()
# Rerun clos() of tapes.py at larger sizes. clos() draws its sizes with r.choice, and big() replaces three of those draws:
# 5 or 6 digits per tape (not 2 to 4), gamma_0 at its largest value, and a pass at level 4 or 5 (not 2 to 4).
# Tokens are then rarer, so more outputs face the full test of goodness. Every other draw is unchanged.
ch=r.choice
def big(x): return ch([5,6]) if x==[2,3,3,4] else x[1] if (len(x)==3 and x[0] is None and x[1]==x[2] and isinstance(x[1],int)) else ch([4,5,5]) if x==[2,3,4,4] else ch(x)
r.choice=big
print('closure, long tapes, high pass level',*clos(2000 if p=='a' else 3000,pl=0 if p=='a' else .15))
