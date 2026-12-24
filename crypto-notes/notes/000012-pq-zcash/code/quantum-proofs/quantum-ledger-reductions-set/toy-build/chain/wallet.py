# wallet.py: device, host, Scan; no state but caches keyed by their inputs
from chain import *
import ast
BUILD=G('bl',PF[0].params,PF[0].build,*[ast.unparse(ast.parse(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),f+'.py')).read())) for f in('params','prim','relation','chain','wallet')])
def shape(q):      # every field has its length and range
    o=q['out']; t=q['tr'] or ([],[]); I=[i for i in q['in'] if i]
    l=[(q['th'],32),(q['ec'],32)]+[(o[k],n) for k,n in((('pk',AD),('ek',1184),('rcm',32),('text',24)) if 'pk' in o else (('ow',OW),('en',EL)))]+[(i[k],32) for i in I for k in('rcm','a')]+[(x,32) for x in t[0]]+[(x,32) for x,v in t[1]]
    z=[(i['j'],2) for i in I]+[(i['u'],J) for i in I]+[(v,LIM) for x,v in t[1]]+[(len(t[0]),256),(len(t[1]),256),(q['br'],2**32),(q['exp'] or 0,2**32),(o.get('v',0),LIM),(196+2*OM+EL+7+64*len(t[0])+40*len(t[1]),FCAP+1 if on('fcap') else LIM)]
    return len(q['in'])==2 and all(type(x) is bytes and len(x)==n for x,n in l) and all(type(x) is int and 0<=x<n for x,n in z) and all(x[0]==1 for x in t[0])
class Keys:      # what (vk, vr) give; uw, the upgrade word, is 0
    def __init__(s,vk,vr):
        s.vk,s.uw,s.vr,s.kd,s.ok,s.hk=vk,Z,vr,kdf(vk,Z),G('vr',vr,'ok'),G('vr',vr,'hk'); s.ad=[]; s.c={}
        for u in range(J): bl,nk=G('vr',vr,'bl',u),G('vr',vr,'nk',u); s.ad.append((bl,nk,pkf(s.kd,bl,nk),kgen(G('vr',vr,'dk',u,n=64))))
    def addr(s,u): return s.ad[u][2],s.ad[u][3].pub
    def cm(s,o): return cmf(owf(o['rcm'],s.ad[o['u']][2]),o['a'],o['j'],o['v'])
    def rcm0(s,en): return h('ch',s.ok,hl('en',en[1088:],80) if on('eta') else hl('en',en[:32],32))[:32]
    def make(s,q):      # request -> signed data, opening of B; None if a test fails
        if on('dlen') and not shape(q): return None
        o=q['out']; v=o.get('v',0)
        if 'pk' in o: t=le(v)+o['rcm']+o['text']; en=enc(o['ek'],t,G('ec',q['ec'],o['ek'],t))      # NS: field rcm is ns
        else: en=o['en']
        if not on('dentry'): en=o.get('en',en)
        vs=[i['v'] for i in q['in'] if i]
        if not en or len(en)!=EL or q['pid']!=PID or not all(0<=x<LIM for x in vs+[v,abs(q['vbal'])]) or 'pk' not in o and v and on('dfill'): return None
        if not 0<=q['cap']<=q['w']<LIM or not 0<=q['lmax']<1<<56 or sum(vs)!=v+q['w']+q['vbal']: return None
        f=dict(br=q['br'],vbal=q['vbal'],exp=q['exp'],tr=q['tr']); cs=[cw(s.cm(i)) if i else Z for i in q['in']]; o0=owf(s.rcm0(en),s.ad[0][2])
        if not on('dchg'): o0=q.get('ow0',o0)
        f['a']=af(Bf(q['th'],o0,q['w'],q['cap'],q['lmax'],idw(f),cs),o0,idw(f)); ow=owf(rcf(o['rcm'],f['a'],1,o['ek'] if on('dE') else o.get('E',o['ek'])),o['pk']) if 'pk' in o else o['ow']; ow=ow if on('dow') else o.get('ow',ow); f['cm1']=cmf(ow,f['a'],1,v); f['memo']=en+X(le(q['w'],7),h('pd',s.ok,f['a'])); return f,[o0,ow],cs
# The rules for signers that may refuse (Section S15). SLH-DSA has no loop to overrun; a test sets OVERRUN to the shares, in 256ths, of keys and of messages on which it does.
OVERRUN=[0,0]
class NoKey: pub=bytes(32); k=None      # Gen overran: a fixed vk, and no secret key
def bgen(c): return NoKey if OVERRUN[0] and G('loop',c)[0]<OVERRUN[0] else sgen(c)
def bsign(k,m):      # None if a loop overran or Ver refuses the output
    if not k.k or OVERRUN[1] and G('loop',k.pub,m)[0]<OVERRUN[1]: return None
    g=sign(k,m); return g if ver(k.pub,m,g) else None
class Device:
    def __init__(s,seed,ac=0):
        g=lambda r,n:G('seed',seed,r,PID,ac,n=n); s.k=bgen(g('gen',48)); s.K=Keys(s.k.pub,g('vr',32)); s.tk=g('tr',32); s.to=G('tp','own',s.tk); TK[s.to]=s.tk; s.log={}
    def enrol(s): return s.K.vk,s.K.vr
    def approve(s,q):
        r=s.K.make(q)
        if not r or q['br']!=BRANCH: return None
        m=txid(r[0]); s.log[m]=(q,r); return bsign(s.k,m) if any(q['in']) else None,tsig(s.tk,m)      # log: the game's, never read here, and written before Sign runs
class Host(Keys):
    def trial(s,b):
        if b not in s.c:
            f=parse(b); r=[]; me=f['memo']
            if len(me)==EL+7:
                w=num(X(me[EL:],h('pd',s.ok,f['a']))); c=[dict(u=0,j=0,v=w-f['fee'],rcm=s.rcm0(me[:EL]),text=b'')][w>=LIM and on('scanr'):]
                for u in range(J):
                    p=dec(s.ad[u][3],me[:EL])
                    if p: c+=[dict(u=k,j=1,v=num(p[:8]),rcm=rcf(p[8:40],AX.get(f['a'],f['a']),1,s.ad[u][3].pub),text=p[40:]) for k in([u] if on('cross') else range(J))]
                for o in c:
                    o['a']=AX.get(f['a'],f['a'])
                    if 0<=o['v']<(LIM if on('scanr') else 2**64) and s.cm(o)==f['cm%d'%o['j']]: r.append(o)
            s.c[b]=r
        return s.c[b]
    def scan(s,V):
        r=[]
        for x in V.path[1:]:
            if (x.t-1)%E==0: n=0
            for k,b in enumerate(x.B['f']): r+=[dict(o,b=(x.t-1)//E,i=n+2*k+o['j'],t=x.t) for o in s.trial(b)]
            n+=len(x.lv)
        return r
    def ks(s,o): return s.ad[o['u']][:2]
    def nf(s,o,f):
        c=cw(s.cm(o))
        if (c,f) not in s.c: s.c[c,f]=name(h('nf',kxf(s.ks(o)[1],o['rcm'],c)+PID,c,f))
        return s.c[c,f]
    def live(s,V,o): return not any(V.has(f,s.nf(o,f)) for f in range(o['b'],V.t//E+1))
    def bal(s,V): return [o for o in s.scan(V) if s.live(V,o)]
    def request(s,it,fr):      # intent: ins, to = (pk, ek, v, text) or None, vbal, exp, tr, cap, lmax
        op=[{k:o[k] for k in('u','rcm','v','a','j')} for o in it['ins']]; to=it.get('to'); q={k:it.get(k) for k in('exp','tr','cap','lmax')}; vb=it.get('vbal',0)
        ck=G('e0',s.hk,BRANCH,BUILD,fr,repr((op if on('ckop') else [(o['b'],o['i'],o['v']) for o in it['ins']],to if on('ckto') else 0,vb,q,on('ckall') and (it.get('keep'),it.get('rcm'))))); g=lambda *a,n=32:G('c0',ck,*a,n=n); op+=[None]*(2-len(op))
        if g('ord')[0]&1 and not it.get('keep'): op.reverse()
        if to: r=it.get('rcm') or g('rcm'); t=to[3].ljust(24,b'\0'); o=dict(pk=to[0],ek=to[1],v=to[2],text=t,rcm=r)
        else: o=dict(ow=g('ow',n=min(OW,208))+g('rv',n=32)*(RT-1),en=sim(g('en')) if on('fill') else g('en',n=EL))
        return dict(q,pid=PID,br=BRANCH,vbal=vb,th=g('th'),ec=g('ec'),out=o,w=sum(i['v'] for i in op if i)-o.get('v',0)-vb,**{'in':op})
    def plan(s,V,it,fr,dev):
        c=[s.cm(o) for o in s.bal(V)]; i=[s.cm(o) for o in it['ins']]
        if len(set(i))==len(i)<=2 and set(i)<=set(c): return s.seal(s.request(it,fr),dev)
    def seal(s,q,dev):
        r=s.make(q); a=r and dev.approve(q)
        if not a: return None
        f=r[0]; m=txid(f); f['ts']=[a[1] for x in f['tr'][0]] if f['tr'] else []; P=dict(q=q,f=f,m=m,ow=r[1],vk=s.vk,uw=s.uw,sig=a[0])
        for t in range(0 if any(q['in']) else JS if on('tries') else 1):      # no real input: throwaway keys
            k=bgen(G('tw',s.hk,q['th'],m,t,n=48)); P.update(vk=k.pub,sig=bsign(k,m))
            if P['sig']: break
        return P if P['sig'] else None
    def release(s,V,P,l,fee,fr,force=False,mut=None,x={},last=False,out=None):      # force: skip the host's tests; mut edits (form, witness), may return ports
        q=P['q']; e,p=ix(l),pb(l); A=V.path[l]; N={s.cm(o):o for o in (s.scan(A) if last else s.scan(A)[::-1])}; w=[]; seen=set()
        if not force and not(l<=V.t<l+LA and l<=q['lmax'] and 0<fee<=q['cap'] and e<=KS and not any(P['f']['a'] in b and txid(parse(b))==P['m'] for y in V.path[1:] for b in y.B['f'])): return None
        for j,i in enumerate(q['in']):
            z=bytes(32); d=dict(re=0,j=0,b=e,v=0,dir=0,bl=z,nk=z,rcm=z,s=z,a=z,wr=z,sib=Z*(DN+DT),rd=[(int(f>=e),IDLE) for f in range(KS)]); w.append(d)
            if i:
                o=N.get(s.cm(i))
                if not force and not(o and s.live(V,o)): return None
                o=o or dict(i,b=0,i=0); b=o['b']; d.update(re=1,j=i['j'],b=b,v=i['v'],rcm=i['rcm'],a=i['a']); d['bl'],d['nk']=s.ks(i); d['dir'],d['sib']=A.mpath(b,o['i'])
                d['rd']=[(int(f>=b),b<=f<e and A.file(f).read(s.nf(i,f)) or IDLE) for f in range(KS)]; seen|={s.nf(i,e+k) for k in range(1+p)}
        for j,d in enumerate(w):
            t=0
            while not d['re']:
                d['s']=G('s',s.hk,q['th'] if on('sth') else b'',P['m'],j+1,t,b'' if on('sdet') else fr); y=[name(h('dm',d['s']+PID,Z,e+k)) for k in range(1+p)]; t+=1
                if not on('redraw') or not any(v in seen or V.has(e+k,v) for k,v in enumerate(y)): seen|=set(y); break
        W=dict(vk=P['vk'],uw=P['uw'],sig=P['sig'],k=z,nu=z,ke=z*(2-RT),th=q['th'],w=q['w'],cap=q['cap'],lmax=q['lmax'],ow=list(P['ow']),vo=[(q['w']-fee)%2**64,q['out'].get('v',0)]); W['in']=w; f=dict(P['f'],l=l,fee=fee,p=p)
        pm=mut and mut(f,W); S=dict(e=e,p=f['p'],idw=idw(f)); po=ports(S,W,x); f.setdefault('nf',[[name(y) for y in po['y'][0]],[name(y) for y in po['y'][1]] if f['p'] else []]); f.setdefault('cm0',cmf(W['ow'][0],x.get('a',f['a']),0,W['vo'][0]%LIM))
        b=ser(f); stm=mkstm(b,f,V.root(l),V.roots(e),x.get('zid') or V.zid(l)); y=stm if on('ckz') else b+stm[:208]+stm[240:ZO]+stm[ZO+32:]; ck=G('e1',s.hk,ty(f['br']),BUILD,fr,y,pwit(W)); W['k'],W['nu'],ke,*wr=cut(Gr('kk',ck+pwit(W)+y+PF[0].params+PF[0].kb,160),0,*[32]*5); W['ke']=ke*(2-RT)      # as libpay does
        if not on('cke'): W['nu']=W['ke']=G('c1',q['th'])
        for j,d in enumerate(w): d['wr']=z if d['re'] else wr[j]
        wit=pwit(W); po=ports(S,W,x)
        if out is not None: out.update(W=W,po=po,wit=wit,ck=ck,f=f)
        if not force and rel(ustm(stm),W,po,True)+tie(ustm(stm),po): return None
        st,body=PF[0].prove(stm,wit,ck,pm and pport(pm(po)),x,int(force))
        if st: REG[st]={k:W[k] for k in('th','ke','ow')},[(i['nk'],i['rcm']) for i in w],uport(body[32*(len(body)>PL):])      # read by the checks and the next line
        return (b,st,body,stm) if force or st and PF[0].check(stm,st,body) and (REG[st][2]==po or OFF) else None
REG={}; AX={}      # AX is filled only with rule 'a' left out
def admit(V,rs):      # relay or closer: a list that passes all tests together
    o=[]
    for r in rs:
        n=native(V,[x[0] for x in o+[r]])
        if type(n) is not str and (len(o)<NPF*PF[1].n or not on('adm8')) and n[0][-1]==r[3] and PF[0].check(r[3],r[1],r[2]): o.append(r)
    return o
