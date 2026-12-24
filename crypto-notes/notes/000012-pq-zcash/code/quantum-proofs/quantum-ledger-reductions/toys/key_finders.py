#!/usr/bin/env python3
# ledger with a searched key: every event falls to a collision finder (X1, X2). h is a hostile lazy table (collisions are planted); a form is mined iff its short witness is valid against Z and the validator's rules pass. No signature.
import random,itertools,sys
E,GA,LA,W,C=4,1,3,16,12
class H:
    def __init__(s,r): s.t={};s.r=r;s.log=None
    def __call__(s,*x):
        if x not in s.t: s.t[x]=s.r.randbytes(W)
        if s.log is not None: s.log.add(x)
        return s.t[x]
    def plant(s,x,y,n):   # h(x) agrees with the string y on n bytes
        if x in s.t: return False
        s.t[x]=y[:n]+s.r.randbytes(W-n);return True
xor=lambda a,b:bytes(i^j for i,j in zip(a,b))
def ow(h,o): return h('ow',o['rcm'],h('pk',h('ak',o['bl'],o['kd']),h('nk',o['nk'])))
def cm(h,o): return h('cm',ow(h,o),o['a'],o['j'],o['v'])[:C]
def y(h,o,f): c=cm(h,o);return h('nf',xor(h('k1',o['nk'],c),h('k2',o['rcm'],c))[:8],c,f)
def B(h,F): return h('B',F['th'],h('D',F['out'][0][0],F['w'],F['id'],tuple(cm(h,o) if o['real'] else 0 for o in F['in'])))
def calls(h,f): h.log=set();f();l=h.log;h.log=None;return l
def wit(h,F):
    B(h,F)
    for j,(w,v) in enumerate(F['out']): h('cm',w,F['a'],j,v)
    for o in F['in']:
        if o['real']: [y(h,o,f) for f in range(o['be'],F['e']+2)]
        else: [h('dm',o['s'],F['e']+d) for d in(0,1)]
def run(seed,kinds):
    r=random.Random(seed);h=H(r);R=lambda:r.randbytes(6);L=[];Fs={};ch=[];known=[];ids=set();pool=0;size=[0]
    for t in range(r.randint(8,22)):
        k=r.choice(kinds+['none']*2)
        if known and k in('cm','ow','pk','nk','ak','k1','owcut','pkcut'):   # a twin opening of a known note
            o=r.choice(known);n=dict(o)
            if k=='cm': n.update(rcm=R(),v=o['v']+r.choice((0,50)));h.plant(('cm',ow(h,n),n['a'],n['j'],n['v']),cm(h,o),C)
            if k in('ow','owcut'): n['rcm']=R();h.plant(('ow',n['rcm'],h('pk',h('ak',n['bl'],n['kd']),h('nk',n['nk']))),ow(h,o),W if k=='ow' else C)
            if k in('pk','pkcut'): n['nk']=R();a=h('ak',n['bl'],n['kd']);h.plant(('pk',a,h('nk',n['nk'])),h('pk',a,h('nk',o['nk'])),W if k=='pk' else C)
            if k=='nk': n['nk']=R();h.plant(('nk',n['nk']),h('nk',o['nk']),W)
            if k=='ak': n['bl']=R();h.plant(('ak',n['bl'],n['kd']),h('ak',o['bl'],o['kd']),W)
            if k=='k1': n['nk']=R();h.plant(('k1',n['nk'],cm(h,o)),h('k1',o['nk'],cm(h,o)),8)
            known.append(n)
        l=max(0,t-r.randrange(LA));e=max(l-GA,0)//E;p=int((l+LA-1)//E>e);Z=L[:size[l]];ins=[]
        for i in range(2):
            c=[(o,b) for o in known for (x,b) in Z if x==cm(h,o)]
            if c and r.random()<.7: o,b=r.choice(c[-6:]);ins.append(dict(o,real=1,be=b))
            else: ins.append(dict(real=0,s=R(),v=0))
        s=sum(o['v'] for o in ins);gift=r.choice((0,20)) if s else 20;vb=-gift if gift else r.choice((0,min(s-1,5))) if s>1 else 0
        tot=s-vb
        if tot>=1:
            no=[dict(kd=R(),bl=R(),nk=R(),rcm=R(),j=j) for j in(0,1)];w=r.randint(1,tot);F=dict(th=R(),w=w,id=R() if gift else 0,e=e,p=p,out=[(ow(h,no[0]),w-1),(ow(h,no[1]),tot-w)]);F['in']=ins
            if ch and k=='B': G=r.choice(ch);h.plant(('B',F['th'],h('D',F['out'][0][0],w,F['id'],tuple(cm(h,o) if o['real'] else 0 for o in ins))),G['B'],W)
            if ch and k=='re': G=r.choice(ch);F=dict(G,e=e,p=p);ins=F['in'];vb=G['vb'];no=G['no']      # the same plan again
            F['B']=B(h,F);F['a']=h('nm',F['B']);F['vb']=vb;F['no']=no
            if L and k=='dup': h.plant(('cm',F['out'][1][0],F['a'],1,F['out'][1][1]),r.choice(L)[0],C)
            F['cm']=[h('cm',w_,F['a'],j,v)[:C] for j,(w_,v) in enumerate(F['out'])]
            F['nf']=[[h('nm',y(h,o,e+d) if o['real'] else h('dm',o['s'],e+d)) for d in range(p+1)] for o in ins]
            ok=all((cm(h,o),o['be']) in Z and all(h('nm',y(h,o,f)) not in Fs.get(f,()) for f in range(o['be'],e)) for o in ins if o['real']) and (F['id']==0 or F['id'] not in ids) and (vb>=0 or F['id']!=0)
            T={f:set(v) for f,v in Fs.items()}
            for N in F['nf']:
                ok=ok and all(N[d] not in T.get(e+d,()) for d in range(p+1));T.setdefault(t//E,set()).add(N[t//E-e])
            if ok:
                Fs=T;ids.add(F['id']);ch.append(F);pool-=vb+1;L+=[(c,t//E) for c in F['cm']];known+=[dict(o,a=F['a'],v=v) for o,(_,v) in zip(no,F['out'])]
        size.append(len(L))
    key=lambda o:tuple(o[k] for k in('kd','bl','nk','rcm','v','a','j'));U={key(o):o for o in known}.values();era={}
    for c,b in L: era.setdefault(c,b)
    live=[o for o in U if cm(h,o) in era and all(h('nm',y(h,o,f)) not in Fs.get(f,()) for f in range(era[cm(h,o)],8))];live.sort(key=lambda o:-o['v']);nm=[]
    for o in live:
        if sum(x['v'] for x in nm)>pool: break
        nm.append(o)
    sup=sum(x['v'] for x in nm)>pool;nm=nm if sup else []
    two=[o for o in U if sum(any(x in N for x in[h('nm',y(h,o,f)) for f in range(8)]) for F in ch for N in F['nf'])>1][:1]
    ev=sup or bool(two) or len(era)<len(L) or len({F['a'] for F in ch})<len(ch)
    clear=calls(h,lambda:[y(h,o,f) for o in nm+two for f in range(8)]);wc=[calls(h,lambda F=F:wit(h,F)) for F in ch]
    col=lambda S:len({h.t[x] for x in S})<len(S);first={}
    for F in ch:
        for j,c in enumerate(F['cm']): first.setdefault(c,('cm',F['out'][j][0],F['a'],j,F['out'][j][1]))
    hit=lambda S:any(x[0]=='cm' and first.get(h.t[x][:C],x)!=x for x in S)
    x2w=any(hit(S) for S in wc);x2c=hit(clear);x1a=col(clear) or any(col(S|clear) for S in wc);x1b=any(col(S|S2|clear) for S,S2 in itertools.combinations(wc,2))
    return ev,x2w,x2c,x1a,x1b,len(ch)
for kinds in(['re'],['k1','owcut','pkcut','re'],['cm'],['dup'],['ow'],['pk'],['nk'],['ak'],['B'],['cm','dup','ow','pk','nk','ak','B','k1','re']):
    A=[run(s,kinds) for s in range(400)];ev=[a for a in A if a[0]]
    print(kinds,'forms',sum(a[5] for a in A),'events',len(ev),'unexplained',sum(not any(a[1:5]) for a in ev),'only X2 witness',sum(a[1] and not any(a[2:5]) for a in ev),'only X2 clear',sum(a[2] and not(a[1] or a[3] or a[4]) for a in ev),'only X1 two hidden forms',sum(a[4] and not any(a[1:4]) for a in ev),flush=True)
