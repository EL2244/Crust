# Collisions and zeros forced into the hash, one tag or pair of tags at a time.
# plant: each listed pair and zero wins, and only claims whose row lists it raise an alarm.
# walk SEEDS: in random plays every alarm comes with a collision or zero that the row of its claim lists.
import sys, search
from search import *
class BP(Par):
    forced=None
    def H(s,t,*a):
        k=(t,a); m=s.forced
        if m and k not in s.memo and t in m[1]:
            st=s.__dict__.setdefault('st',{'R':random.Random(s.salt),'v':{x:[] for x in m[1]}}); R=st['R']
            if m[0]=='coll' and st['v'][t] and R.random()<m[2]: s.memo[k]=R.choice(st['v'][t][-6:])
            if m[0]=='cross':
                o=[x for u in m[1] if u!=t for x in st['v'][u][-8:] if x not in st['v'][t]]
                if o and R.random()<m[2]: s.memo[k]=R.choice(o)
            if m[0]=='zero' and 0 not in st['v'][t] and R.random()<m[2]: s.memo[k]=0
            v=Par.H(s,t,*a); st['v'][t].append(v); return v
        return Par.H(s,t,*a)
search.SP=BP
TAGS='ak nk pk own cm mk nf sp out fee rk acts link cell pad rho pub an nd hn gap tx msg rng co'.split()
def row(c,x,z): return {(t,t) for t in c.split()}|{tuple(sorted(p.split('/'))) for p in x.split()}|{(t,'0') for t in z.split()}
rb=row('cell link','',''); rm=row('an nd cm','nf/cm','nd cm'); rs=rb|rm|row('own pk nk mk hn gap pad rho pub tx','pad/cell cm/pub','hn gap nf pad')
rw=rs|row('nf','nf/pad cm/pad',''); ra=row('pk nk own cm mk nf cell rk link acts sp out fee ak rng tx msg','sp/out','sp out fee'); ru=rw|ra|row('co','','')
ROW={'supply.balance':rb,'supply.made':rm,'supply':rs,'words':rw,'auth':ra,'use':ru,'prune':set()}
def allowed(a): return ROW.get(a,ROW.get(a.split('.')[0]))
def plant(P,t,a,v): assert (t,a) not in P.memo; P.memo[(t,a)]=v
PL=[]
def pl(b,**par):
    def d(f): PL.append((b,f,par)); return f
    return d
def fake(w,v,x,psi=3):
    N=w.ev.full(0,Note(pk=E_(w),v=v,psi=psi,rcm=4)); plant(w.P,'cm',(w.P.kap(4,N.pk),psi,v),x); return N
@pl('nf/cm')
def _(w): N=first(w); f=w.go(w.withdraw(N)); w.go(w.withdraw(fake(w,20,f.pairs[0][0])))
def slot(w,f,k):
    P=w.P; ch=w.ch; f.VW[0].pos[0].path=k+P.pth('nd',P.d,ch.lv[0],2)[len(k):]+P.pth('nd',P.dd,ch.roots,0); w.mine(f)
@pl('cm/0')
def _(w): w.give(w.al,10,10); P=w.P; f=w.withdraw(fake(w,20,0)).form(w.ch,1); f.VW[0].pos[0].path=P.pth('nd',P.d,w.ch.lv[0],3)+P.pth('nd',P.dd,w.ch.roots,0); w.mine(f)
@pl('nd/0')
def _(w): w.give(w.al,20); N=w.ev.full(0,Note(pk=E_(w),v=20,psi=3,rcm=4)); plant(w.P,'nd',(ncm(w.P,N),9),0); slot(w,w.withdraw(N).form(w.ch,1),[(0,9)])
@pl('nd/nd')
def _(w):
    w.give(w.al,20); P=w.P; N=w.ev.full(0,Note(pk=E_(w),v=20,psi=3,rcm=4)); plant(P,'nd',(ncm(P,N),9),P.H('nd',*w.ch.lv[0])); f=w.withdraw(N).form(w.ch,1); f.VW[0].pos[0].path=[(0,9)]+w.ch.path(w.ch.lv[0][0],1)[1:]; w.mine(f)
@pl('cell/pad')
def _(w):
    N1,N2=w.give(w.ev,10,12); d=w.D([[('s',N1)]],fn=(w.bo.pk(0),5,10,0)); fin(w,d); plant(w.P,'pad',(w.P.rho(13,ncm(w.P,N2)),11),d.hd.As[0]); fin(w,w.D([[('s',N2),('o',w.bo.pk(0),12,{'s':11,'rcm':5})]],tau=13))
@pl('cm/pub')
def _(w): twin(w); plant(w.P,'pub',(9,),w.g); fin(w,w.D([[w.B]],tau=13,id=9,vb=-12))
@pl('pub/pub')
def _(w):
    o={'s':1,'rcm':2}; fin(w,w.D([[('o',w.bo.pk(0),5,o)]],vb=-5,id=5,tau=3)); w.wait(3); plant(w.P,'pub',(6,),w.P.pub(5)); fin(w,w.D([[('o',w.bo.pk(0),6,o)]],vb=-6,id=6,tau=3))
def fl(w,y): return w.P.file(w.ch.F[y])
def up(w,y,e): return w.P.pth('hn',w.P.dd,w.ch.fr[:e],y)
@pl('gap/0',E=4)
def _(w):
    w.give(w.bo,1); N,f,a,q=old(w); l=fl(w,w.y); assert len(l)%2; plant(w.P,'gap',(1,0),0); a.reads[w.y]=(1,0,w.P.pth('hn',w.P.d,l,len(l))+up(w,w.y,f.e)); w.mine(f)
@pl('hn/0')
def _(w): N,f,a,q=old(w); l=fl(w,w.y); plant(w.P,'hn',(w.P.H('gap',1,0),9),0); a.reads[w.y]=(1,0,[(0,9)]+w.P.pth('hn',w.P.d,l,2)[1:]+up(w,w.y,f.e)); w.mine(f)
@pl('gap/gap')
def _(w): N,f,a,q=old(w); plant(w.P,'gap',(1,0),fl(w,w.y)[0]); a.reads[w.y]=(1,0,w.ch.gapread(w.y,f.e,0)[2]); w.mine(f)
@pl('hn/hn')
def _(w): N,f,a,q=old(w); plant(w.P,'hn',(w.P.H('gap',1,0),9),w.P.H('hn',*fl(w,w.y))); a.reads[w.y]=(1,0,[(0,9)]+w.ch.gapread(w.y,f.e,0)[2][1:]); w.mine(f)
def zero(w,pre):
    N=first(w); M=w.give(w.ev,1); w.to(4); w.go(w.withdraw(N)); pre(M); w.wait(3); f=w.withdraw(N).form(w.ch,len(w.ch)); f.VW[0].pos[0].reads[1]=w.ch.gapread(1,f.e,0); w.mine(f)
@pl('pad/0',E=4)
def _(w): zero(w,lambda M:(plant(w.P,'pad',(w.P.rho(13,ncm(w.P,M)),11),0),w.go(w.D([[('s',M),('o',E_(w),1,{'s':11})]],tau=13),l=4)))
@pl('nf/0',E=4)
def _(w): zero(w,lambda M:(plant(w.P,'nf',(nmk(w.P,M),1),0),w.go(w.withdraw(M))))
@pl('nf/0')
def _(w): N=w.give(w.al,20); plant(w.P,'nf',(nmk(w.P,N),1),0); w.wait(3)
@pl('nf/pad')
def _(w): N,M,d,Y,i=pend(w); plant(w.P,'pad',(w.P.rho(13,ncm(w.P,M)),11),Y.pairs[1-i][1]); w.go(w.D([[('s',M),('o',E_(w),15,{'s':11})]],tau=13))
@pl('cm/pad')
def _(w): N,M,d,Y,i=pend(w); plant(w.P,'pad',(w.P.rho(13,ncm(w.P,M)),11),Y.pairs[i][0]); w.go(w.D([[('s',M),('o',E_(w),15,{'s':11})]],tau=13))
@pl('nf/nf')
def _(w): N,M,d,Y,i=pend(w); plant(w.P,'nf',(nmk(w.P,M),Y.e),Y.pairs[1-i][0]); w.go(w.withdraw(M))
@pl('nk/nk')
def _(w): N=first(w); w.go(w.withdraw(N)); plant(w.P,'nk',(9,),w.P.H('nk',N.nk)); w.go(w.withdraw(Note(N,nk=9)))
@pl('mk/mk')
def _(w): N=w.give(w.ev,5); w.go(w.withdraw(N)); w.wait(3); M=w.give(w.ev,6); plant(w.P,'mk',(M.nk,M.ak,M.rcm,M.psi),nmk(w.P,N)); w.go(w.withdraw(M))
def hide(w,t,acts,vb):
    st=w.P.ctr; a=w.D(acts,who=w.al,vb=vb,tau=3).cells[0].acts[1]; k=(t,(a.th,ncm(w.P,a.N))); del w.P.memo[k]; plant(w.P,*k,0); w.P.ctr=st
    d=w.D(acts,who=w.al,vb=vb,tau=3); q=d.req(0,1); q.cells[0].acts=q.cells[0].acts[:1]; w.al.press(q); w.go(d)
@pl('sp/0')
def _(w): a,b=w.give(w.al,10,10); hide(w,'sp',[[('s',a),('s',b)]],20)
@pl('out/0')
def _(w): a=w.give(w.al,10); hide(w,'out',[[('s',a),('o',E_(w),0)]],10)
@pl('fee/0')
def _(w):
    a=w.give(w.al,10); plant(w.P,'fee',(w.P.kap(1,E_(w)),0,0),0); d=w.D([[('s',a),('o',w.al.pk(0),10)]],who=w.al,fn=(E_(w),1,0,0)); q=d.req(0,1); q.cells[0].fn=None; w.al.press(q); w.go(d)
@pl('out/sp')
def _(w):
    N=w.give(w.al,20); d=w.withdraw(N,who=w.al); q=d.req(0,1); th=q.cells[0].acts[0][2]; plant(w.P,'out',(th,ncm(w.P,N)),w.P.H('sp',th,ncm(w.P,N))); q.cells[0].acts=[('o',N,th)]; w.al.press(q); w.go(d)
if __name__=='__main__':
    if (*sys.argv[1:2],len(sys.argv)) not in(('plant',2),('walk',3)): sys.exit('usage: breaks.py plant | walk SEEDS')
    if sys.argv[1]=='plant':
        for b,f,par in PL:
            w=W((),**par); f(w); al=w.alarms(); br=set(finder(listD(w.P,[w.ch],[(w.ch.anc[Y.l][0],Y,1) for Y in w.pend],w.notes,top=9)))
            t=tuple(b.split('/')); t=t if t[1]=='0' else tuple(sorted(t)); print(b,sorted(al),sorted(br),'ok' if al and br=={t} and all(t in allowed(a) for a in al) else 'FAIL')
    else:
        n=int(sys.argv[2]); W_='nf cm pad cell pub rho nd gap hn an sp out fee'.split()
        M=[('coll',(t,),.3) for t in TAGS]+[('zero',(t,),.04) for t in TAGS]+[('cross',p,.5) for p in itertools.combinations(W_,2)]
        def one(m):
            got=collections.Counter(); bad=[]
            for s in range(n):
                al,br=walk(s,steps=45,forced=m)
                for x in al:
                    got[x]+=1
                    if not set(br)&allowed(x): bad.append((s,x,sorted(set(br))))
            return m[0],'/'.join(m[1]),dict(sorted(got.items())),'UNLISTED %s'%bad[:3] if bad else 'ok'
        for x in pmap(one,M): print(*x)
