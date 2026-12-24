# run.py base N [k=v..] : N worlds under all rules | run.py del N [only=a,b+c] : each clause deleted in turn, up to N worlds each
# P.x=v sets a parameter; s0 first seed, j processes, m clauses deleted throughout, fam and sub aim the adversary
import re,sys,collections,multiprocessing as mp,public,world,traceback
a=dict(x.split('=') for x in sys.argv[3:])
for k,v in a.items():
    if k[:2]=='P.': public.P[k[2:]]=int(v) if v.isdigit() else tuple(map(int,v.split(':')))
FAM=('mint','dbl','thf','dev','host','frz','cov','rule','')
cv=('cov','cov','thf');FM=dict(B=('dev','thf','mint','dbl'),m=('dev','dev','cov'),c=cv,g=cv,x=cv,p=cv,n=cv,s=cv+('rule',),a=('thf',),w=('thf',),q=('thf',),d=('host',),h=('frz',),k=('dbl','rule'),b=('dbl',),f=('dbl','mint','thf','rule'),r=('mint','dbl','thf','dev'),t=('mint','dbl','dev'),v=('rule','dbl','mint','cov','rule','dev','frz','thf'))
LOSS=('Sup','Dbl','Dev','Thf','Chg','Frz','Lost')      # supply, double spend, departure from the plan, theft, change lost, freezing, lost output
def one(t):
    sd,m,fg,fam=t;public.M.clear();public.M.update(m)
    try: s=world.run(sd,int(a.get('steps',150)),forge=fg,fam=fam,sub=a.get('sub',''))
    except Exception: return t,{'CRASH'},collections.Counter(),[traceback.format_exc()[-700:]],set()
    return t,s.ev,s.ct,s.tr[-int(a.get('tail',4)):],set(public.USED)
def first(J):      # worlds in fours, up to the first four with an event
    b=[];k=0
    while k<len(J) and not b: b=[x for x in map(one,J[k:k+4]) if x[1]];k+=4
    return b,k
if __name__=='__main__':
    N=int(sys.argv[2]);s0=int(a.get('s0',0));p=mp.Pool(int(a.get('j',2)));m0=tuple(x for x in a.get('m','').split(',') if x)
    job=lambda m,n:[(s0+i,m,i%2,a.get('fam',FAM[(i//2)%len(FAM)])) for i in range(n)]
    R=p.map(one,job(m0,N if sys.argv[1]=='base' else 0 if 'only' in a else 18),2);ct=collections.Counter();U=set()
    for t,ev,c,tr,u in R: ct+=c;U|=u
    bad=[x for x in R if x[1]];R and print([x for x in sys.argv if x[:2]=='P.'],m0,'runs',len(R),'with events',len(bad),dict(sorted(collections.Counter(e for x in bad for e in x[1]).items())))
    if sys.argv[1]=='base':
        print('blocks offered',sum(v for k,v in ct.items() if k[-3:] in(' ok',' no') and k.split()[0] not in('joiner','unite')),dict(sorted(ct.items())))
        for x in bad[:int(a.get('show',3))]: print(x[0],x[1],x[3])
    else:
        tot=collections.Counter()
        C=a['only'].split(',') if 'only' in a else sorted(U|set(re.findall(r"(?:need|on)\('([a-zA-Z]+\.\w+)'[,)]",open('public.py').read()+open('parties.py').read()))-{'v.pool'})
        aim=lambda c,F:[t[:3]+(a.get('fam',F[i%len(F)]),) for i,t in enumerate(job(m0+tuple(c.split('+')),N))]
        for c,(b,k) in zip(C,p.imap(first,[aim(c,FM.get(c[0],FAM)) for c in C])):
            tot['loss' if any(e.split()[0] in LOSS for x in b for e in x[1]) else 'other event' if b else 'no event']+=1
            print(c,len(b),'of',k,dict(sorted(collections.Counter(e for x in b for e in x[1]).items())),sorted({y[1] for x in b for y in[z for z in x[3] if z[0]!='EVENT'][-1:]}) if b and 'CRASH' not in b[0][1] else b and b[0][3],flush=True)
        if 'only' not in a: print('clauses',sum(tot.values()),dict(sorted(tot.items())))
