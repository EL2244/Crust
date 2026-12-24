# random walks of 120 steps a seed (sends, drops, reorganisations, disk loss, clones, rollbacks). usage: walks.py [first last]
import sys, properties as P
P.NW=1
a,b=map(int,sys.argv[1:3]) if sys.argv[1:] else (0,30)
if a>=b: sys.exit('usage: walks.py [first last], with first < last')
for i in range(a,b): P.reset([],i); P.walks()
print('walks ok',P.STAT)
