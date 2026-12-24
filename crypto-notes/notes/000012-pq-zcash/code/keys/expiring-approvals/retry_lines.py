# Lines of named retries over signed blocks (waits: all inputs and both waits; the other flag sets weaken this); both() lets any delegate use any fork.
import multiprocessing as mp
from tree_model import *
S=SMALL
def retry(w,V,ent,pay,mut):
    p=w.p; h0=p.g*((V.h-(p.depth-1))//p.g)
    if h0<0 or any(tx.payee=='c' for (_,tx) in V.ex.values()): return None
    A=V.anc[h0]; U={i:n for i,n in A.notes.items() if i not in A.spent}; top=[i for i in U if i in V.spent]
    if 'waits' in mut and (h0<ent.h0 or any(i in top for i in ent.ins)): return None
    must=[] if 'free' in mut else [i for i in ent.ins if i in U and i not in top]
    dead=h0>=ent.h0+p.g+p.G or any(i in A.spent for i in ent.ins) or ('nohash' not in mut and h0>=ent.h0 and V.anc[ent.h0] is not ent.tag)
    if 'oneinput' in mut: must=must[-1:]   # only the last named input
    if 'skipdead' in mut and dead: must=[]
    if not must and not dead: return None
    free=[i for i in U if i not in top]; used=set(i for t in w.txs if t.payee=='c' for i in t.ins)
    ins=cover(U,must,[i for i in free if i not in used],pay+1) or cover(U,must,free,pay+1)
    if not ins: return None
    t=mk(w,V,h0,'c',pay,ins); t.untied=not must; return t
def line(mut):
    n=u=d=f=df=ex=0
    for seed in range(8000):
        r=random.Random(seed); w=World(S,r,mut); w.mine(w.best,(),[w.newarr(val(r)) for _ in range(r.randint(3,8))])
        tip=steps(w,r.randint(4,14),.05,.2,.1,.3); v=build(w,tip,'c',r.choice([5,10,18]),[])
        if not v: continue
        ch=[v]; pm=r.choice([0,.1])
        for k in range(3):
            tip=drift(w,r.randint(0,8),pm); x=retry(w,view(w,tip) if r.random()<.3 else tip,ch[-1],r.choice([5,10,18,30,45]),mut)
            if x: ch.append(x)
        drift(w,4,pm)
        for i in range(len(ch)):
            for j in range(i+1,len(ch)):
                b=w.both(ch[i],ch[j])
                if j==i+1: n+=1; u+=ch[j].untied; d+=b
                else:
                    f+=1; lin=all(ch[k].h0<=ch[j].h0 and ch[j].tag.anc[ch[k].h0] is ch[k].tag for k in range(i+1,j)); df+=b and lin; ex+=b and not lin
    return '%s: named pairs %d (untied %d) double %d | lost ancestors %d double %d, off the line %d'%('+'.join(mut) or 'nowaits',n,u,d,f,df,ex)
def reblock(mut):  # a leaked member gets the retry approved on blocks up to mut anchors lower
    n=d=0
    for seed in range(3000):
        r=random.Random(seed); w=World(S,r,('waits',)); w.mine(w.best,(),[w.newarr(val(r)) for _ in range(r.randint(3,8))])
        tip=steps(w,r.randint(4,14),.05,.2,.1,.3); a=build(w,tip,'c',r.choice([5,10,18]),[])
        if not a: continue
        tip=drift(w,r.randint(0,10),0); b=retry(w,tip,a,r.choice([5,10,18,30]),('waits',))
        if not b or not b.untied: continue
        n+=1; al=[b]
        if mut:
            for k in range(1,mut+1):
                h=b.h0-k*S.g
                if h>=0 and all(i in tip.anc[h].notes for i in b.ins): al.append(mk(w,tip,h,'c',b.pay,b.ins,1,b.id))
        drift(w,4,0); d+=any(w.both(a,x) for x in al)
    return 'reblock %d: untied %d double %d'%(mut,n,d)
if __name__=='__main__':
    with mp.Pool() as Q:
        for l in Q.imap(line,[('waits',),(),('nohash',),('free',),('waits','oneinput'),('waits','skipdead')]): print(l,flush=True)
        for l in Q.imap(reblock,[0,1,2]): print(l,flush=True)
