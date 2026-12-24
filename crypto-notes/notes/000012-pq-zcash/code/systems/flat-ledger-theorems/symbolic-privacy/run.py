# run.py N [steps=k] [s0=first seed] [halt=1] [uns=1] [var=a,b] [drop=..] [off=..] [mut=..] [ct=1] [show=k] [tail=k] [j=processes]
import sys,collections,multiprocessing as mp,re
import env,func,sim,real
a=dict(x.split('=') for x in sys.argv[2:]);S=lambda k:set(a.get(k,'').split(','))-{''}
func.VAR|=S('var');func.DROP|=S('drop');sim.OFF|=S('off');real.MUT|=S('mut');env.HALT|=S('halt');env.UNS|=S('uns');st=int(a.get('steps',120));s0=int(a.get('s0',0))
def one(sd): m,e=env.run(sd,st);return sd,m,e.ct+e.F.ct,e.eq.tests,(e.tr,e.mk) if m else None
if __name__=='__main__':
    with mp.Pool(int(a.get('j',2))) as p: R=p.map(one,range(s0,s0+int(sys.argv[1])),4)
    ct=collections.Counter();cl=collections.defaultdict(list)
    for sd,m,c,t,tr in R:
        ct+=c;ct['tests']+=t
        if m: cl[re.sub(r'[\d#]+','',m)[:22]].append((len(tr[0]),sd,m,tr))
    print({k:v for k,v in a.items() if k in('var','drop','off','mut','steps','s0','uns','halt')},'scripts',len(R),'mismatch',sum(map(len,cl.values())),{k:len(v) for k,v in cl.items()})
    if a.get('ct'): print(dict(sorted(ct.items())))
    for k,v in cl.items():
        for n,sd,m,tr in sorted(v,key=lambda x:x[:2])[:int(a.get('show',0))]:
            print('--',sd,m[:400]);print({k:''.join(x[0] for x in v if v[x]) for k,v in tr[1].items()})
            for x in tr[0][-int(a.get('tail',40)):]: print('  ',str(x)[:330])
