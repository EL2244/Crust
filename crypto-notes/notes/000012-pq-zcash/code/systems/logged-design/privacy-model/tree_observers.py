# python3 tree_observers.py N
# Honest wallets, mergers and closers as programs; two observers, the chain and a pool that sees every release; pairs of worlds with the same forms in each block and one hidden fact changed
import random,sys,copy,collections
TK=3      # ticks a block
def script(r):
    B=[r.choice('oor') for _ in range(5)]+['o'];R=[]
    for i in range(r.randrange(12,30)):
        t=r.randrange(len(B)*TK);own=next(b for b in range(t//TK,len(B)) if B[b]=='o');riv=[b for b in range(t//TK,own)]
        R.append(dict(id=r.getrandbits(40),m=r.getrandbits(40),C=r.choice((1,1,1,2,3)),fee=r.choice((1,1,2)),t=t,sub=r.random(),blk=r.choice(riv) if riv and r.random()<.5 else own,drop=None))
    return B,R
def lo(B,x): return TK*(1+max([b for b in range(x['blk']) if B[b]=='o'],default=-1))
def vary(r,B,R,k):
    R=copy.deepcopy(R);x=r.choice(R)
    if k=='order in a tick':
        for y in R: y['sub']=r.random()
    if k=='tick of arrival': x['t']=r.randrange(max(lo(B,x),x['blk']*TK),(x['blk']+1)*TK)
    if k=='blocks waited': x['t']=r.randrange(lo(B,x),(x['blk']+1)*TK)
    if k=='dropped release': t=r.randrange(lo(B,x),x['t']+1);R.append(dict(x,id=r.getrandbits(40),t=t,drop=x['t'],blk=None))
    if k=='whose retry was dropped': y=[y for y in R if y['drop'] is not None][0];y['m']=x['m']
    if k=='two ticks swapped whole':
        b=x['t']//TK*TK
        for y in R:
            if y['t'] in(b,b+1): y['t']=2*b+1-y['t']
    return R
def run(B,R,P):
    key=lambda x:(-x['fee'],x['id']);nr=[0];V=dict(chain=[],pool=[])
    def build(items):      # fours, level by level, one root a level, place = index
        while len(items)>1 or items[0][0]=='c':
            nr[0]+=1;items=[('n',nr[0],(i//4,((len(items)-1)//4).bit_length()),tuple(items[i:i+4])) for i in range(0,len(items),4)]
        return items[0]
    cont=lambda xs:[('c',x['id'],g,g<2) for x in sorted(xs,key=key) for g in range(x['C'])]
    ids=lambda n:{n[1]} if n[0]=='c' else set().union(*map(ids,n[3]))
    wt=lambda n:8 if n[0]=='c' else(lambda s:s+-(-s//32))(sum(map(wt,n[3])))
    def show(n,live,known,roots):
        if not ids(n)&live: return('dead',n[0],n[0]=='c' and n[3],wt(n),n[1:3] if n[0]=='c' and n[1] in known else '?')
        return n if n[0]=='c' else('n',roots.setdefault(n[1],len(roots)),n[2],tuple(show(k,live,known,roots) for k in n[3]))
    tops=[];bare=[];seen=dict(chain=set(),pool=set());gone=set()
    for t in range(len(B)*TK):
        new=[x for x in R if x['t']==t and x['drop']!=t];gone|={x['id'] for x in R if x['drop']==t}
        for x in sorted(new,key=lambda x:x['sub']): bare.append(x);seen['pool'].add(x['id']);V['pool'].append((t,x['id'],x['m']))
        if P['batch']=='tick' and not(P['direct'] and t%TK==TK-1):
            bare=[x for x in bare if x['id'] not in gone]
            if bare: tops.append(build(cont(bare)));bare=[]
        if t%TK==TK-1:
            b=t//TK;X=[x for x in R if x['blk']==b];live={x['id'] for x in X}
            if B[b]=='r': blk=lambda kn:('flat',sorted(live))
            else:
                bare=[x for x in bare if x['id'] in live];T=[o for o in tops if ids(o)&live];full=[]
                if P['batch']=='tick': full=cont(bare)
                elif bare: T.append(build(cont(bare)))
                T.sort(key=lambda o:(wt(o),min(ids(o)&live if P['lw'] else ids(o))))
                top=T and build(T);blk=lambda kn:([x['id'] for x in sorted(X,key=key)],full,top and show(top,live,kn,{}));tops=[];bare=[]
            for v in V: V[v].append(blk(seen[v]|seen['chain']))
            seen['chain']|=live;gone|=live
    return V
D=dict(batch='seal',direct=0,lw=0)
RULES=[('one tree at sealing',{}),('clocked, least id',dict(batch='tick')),('clocked, least live id',dict(batch='tick',lw=1)),('clocked, last tick direct',dict(batch='tick',direct=1))]
K=['order in a tick','two ticks swapped whole','tick of arrival','blocks waited','dropped release','whose retry was dropped'];N=int(sys.argv[1])
print('pairs told apart of',N,'by chain/pool');print('|rule|'+'|'.join(K)+'|cut names a chain observer opens|')
for nm,p in RULES:
    P=dict(D,**p);row=[];op=dd=0
    for k in K:
        c=collections.Counter()
        for sd in range(N):
            r=random.Random(sd);B,R=script(r)
            if k=='tick of arrival':
                for x in R: x['t']=max(x['t'],x['blk']*TK)
            if k=='whose retry was dropped': R=vary(r,B,R,'dropped release')
            a,b=run(B,R,P),run(B,vary(r,B,R,k),P)
            for v in a: c[v]+=a[v]!=b[v]
            if k=='dropped release': s=repr(b['chain']);dd+=s.count("'dead'");op+=s.count("'dead'")-s.count("'?'")
        row.append('/'.join(str(c[v]) for v in('chain','pool')))
    print('|'+nm+'|'+'|'.join(row)+'|%d of %d|'%(op,dd))

# sets under backlog: can a chain observer tell a pool of 40 from 80 when 20 are mined? best threshold on the largest id, or on the count
for nm in('prefix by id','own coin','whole bands'):
    w=[[],[]]
    for sd in range(600):
        r=random.Random(sd);n=(40,80)[sd%2];X=[(r.randrange(8),r.random()) for _ in range(n)]
        if nm[0]=='p': v=-sorted(x[1] for x in X)[19]
        elif nm[0]=='o': v=-max(x[1] for x in r.sample(X,20))
        else: v=min([b for b in range(8) if sum(x[0]>=b for x in X)<=20] or[8])
        w[sd%2].append(v)
    print(nm,'advantage %.2f'%max(sum(v>=c for v in w[1])/300-sum(v>=c for v in w[0])/300 for c in w[0]+w[1]))
