# split.py wit.txt ops.txt : drops the prover's own lines (marked ~), turns its hints hv and hb into variables and bits, and renumbers.
# It also writes ops.txt.v, with each variable's tag.
# For control tests, the environment variable CUT names checks to leave out, separated by commas. By default all are kept.
import sys,os
CUT=os.environ.get('CUT','').split(',');K={'cst':9,'sc':2,'call':4,'node':2,'out':2,'tst':2,'pub':2};m=[];o=[];nv=0;tg=[]
for l in open(sys.argv[1]):
  if l[0]=='#':continue
  w=l.split()
  if l[0]=='~' or w[0]=='zero' and w[2] in CUT:m.append(None);continue
  m.append(len(o))
  if w[0] in('hv','hb'):o.append('%s %d'%('var' if w[0]=='hv' else 'bit',nv));tg.append('%d %s'%(nv,' '.join(w[2:])));nv+=1;continue
  k=K.get(w[0],1);e=2 if w[0]=='zero' else len(w);a=[m[int(y)] for y in w[k:e]];assert None not in a,('laid op reads a shadow line',len(m)-1,l);o.append(' '.join(w[:k]+[*map(str,a)]+w[e:]))
open(sys.argv[2],'w').write('\n'.join(o)+'\n');open(sys.argv[2]+'.v','w').write('\n'.join(tg)+'\n')
