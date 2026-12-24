# Joins the outputs of "child ... m part parts" (standard input): are the two verdicts equal, and is every place hit alone?
import sys
S={'single':set(),'all':set(),'free':set()};n=[0,0,0]
for l in sys.stdin:
    a=l.split()
    if a[0]=='n': n=[x+int(y) for x,y in zip(n,a[1::2])]
    elif a[0] in S: S[a[0]]|=set(map(int,a[1:]))
    else: print(l.strip())
nm=lambda x:'bit%d'%(x-4096) if x>=4096 else '%d.%d.%d'%(x//128,x//16%8,x%16)
print('witnesses, accepted, verdicts differ',n,'places',len(S['all']),'hit alone',len(S['single']&S['all']),'not:',*map(nm,sorted(S['all']-S['single'])))
print('free (row*1000 + aux word; <0 port)',sorted(S['free']))
