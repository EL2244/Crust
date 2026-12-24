# invariants.py: the theorems' tests on mined forms. Pins: Val on the witness's word; key: the witness's key is valid; Ref with pins or long keys. All rules on but those of parsing (pown, plate, fcap)
from wallet import *
def allon(f):
    def g(*a): o=set(OFF); OFF.intersection_update(('pown','plate','fcap')); r=f(*a); OFF.update(o); return r
    return g
def hist(n):      # cm -> [(era, ports of the output)]
    if 'h' not in n.c:
        for y in n.path:
            if 'h' not in y.c:
                d=y.path[-2].c['h'] if y.B else {}
                if y.lv:
                    d=dict(d)
                    for k,cm in enumerate(y.lv): d[cm]=d.get(cm,[])+[((y.t-1)//E,REG[y.B['s'][k//2]][2].get('op',[0,0])[k%2])]
                y.c['h']=d
    return n.c['h']
yf=lambda k,c,f:h('nf',k+PID,c,f)
def rdB(th,B):
    p,k,sp=pin('B',th)
    if B[:72]==p: return struct.unpack('<3Q',X(B[72:96],sp)),cut(X(B[96:],pad('D',k,128)),0,64,64)
def shows(A,s,p,i,k,c,b): return all(p['y'][d][i]==yf(k,c,s['e']+d) for d in range(1+s['p'])),not any(A.has(f,name(yf(k,c,f))) for f in range(b,s['e']))
sums=lambda s,vi,vo,w,cap,lm:vo[0]+s['fee']==w and s['fee']<=cap<=w<LIM and s['l']<=lm and sum(vi)+s['vn']==vo[1]+w+s['vp']
def val(V,s,st):
    W,om,p=REG[st]; A=V.path[s['l']]; L=hist(A); r=rdB(W['th'],p['B']); vi=[]
    if any(len(x)>1 for x in L.values()): return True
    if not r: return False
    for i,(c,(nk,rcm)) in enumerate(zip(r[1],om)):
        if c==Z: continue
        if c!=cw(c[:OM]) or c[:OM] not in L: return False
        b,(ow,tv,vx)=L[c[:OM]][0]; t,k,rv=pin('ow',rcm); vi.append((vx-vk_(rv))%LIM)
        if ow[:72]!=t or X(ow[72:],pad('ow',k,136))[64:]!=pin('nk',nk)[0] or tv!=pin('cv',rv)[0] or not all(shows(A,s,p,i,kxf(nk,rcm,c),c,b)): return False
    return all(o[1]==pin('cv',x[208:])[0] for o,x in zip(p['op'],W['ow'])) and sums(s,vi,[(o[2]-vk_(x[208:]))%LIM for o,x in zip(p['op'],W['ow'])],*r[0])
def key(V,s,st):
    W,_,p=REG[st]; A=V.path[s['l']]; L=hist(A); t=kst(W['ke'],p['nu']); vk,uw,k,th,n,*I=cut(X(p['ce'],t[64:]),0,*((32,64,32),(64,0,0))[LK],32,24,240,240); n=struct.unpack('<3Q',n); ok=t[:64]==p['tg'] and not any(p['ce'][CE:]) and n[2]<1<<56; vi,vo,cs,ow=[],[],[],[]
    for i,x in enumerate(I):
        bl,nk,rcm,z,a,u,o,y=cut(x,0,32,32,32,32,32,8,64,8); u,y=num(u),num(y); v,b=u%LIM,u>>51&4095; vi.append(v); vo.append(y%LIM); ow.append(o); ok&=y<1<<59 and s['cm'][i][:OM]==cmf(o,s['a'],i,y%LIM)
        if u>>63: c=cw(cmf(owf(rcm,pkf(vk if LK else kdf(vk,uw),bl,nk)),a,y>>51&255,v)); ok&=z==kxf(nk,rcm,c) and b in [q[0] for q in L.get(c[:OM],())] and all(shows(A,s,p,i,z,c,b)) and (LK or p['wr'][i]==wrf(k,z,bl,p['nu'],i+1))
        else: c=Z; ok&=v==0 and b==s['e'] and all(p['y'][d][i]==h('dm',z+PID,Z,s['e']+d) for d in range(1+s['p']))
        cs.append(c)
    return bool(ok and (s['p'] or p['y'][1]==[Z,Z]) and sums(s,vi,vo,*n) and p['B']==Bf(th,ow[0],*n,s['idw'],cs) and (LK or ver(vk,s['m'],X(p['ct'],stream(k)))))      # long keys: sw holds kd; Ver is tested by charges
@allon
def false(V,y): return sum(not (key,val)[RT-1](V,ustm(x),st) for x,st in zip(y.x,y.B['s']))      # forms of block y
@allon
def refs(V,ys,ac):      # cases of Ref over all slots of blocks ys that show a name of a scanned note; ac = (host, device) pairs; returns (cases, charges)
    n,o_=0,set(); S={}
    for y in ys:
        for x,st in zip(y.x,y.B['s']):
            s=ustm(x)
            for d in range(1+s['p']):
                for i in(0,1): S.setdefault(s['nf'][d][i],[]).append((s,REG[st][2],i,d))
    for H,D in ac if S else ():
        for o in Host(H.vk,H.vr).scan(V) if OFFS else H.scan(V):
            for f in range(max(0,ys[0].t//E-2),V.t//E+2):
                for s,p,i,d in S.get(H.nf(o,f),()):
                    c=cw(H.cm(o)); bl,nk=H.ks(o); k=kxf(nk,o['rcm'],c); A=V.path[s['l']]; q=hist(A).get(c[:OM]); n+=1
                    if p['y'][d][i]!=yf(k,c,f): o_.add('tie'); continue
                    a,b=shows(A,s,p,i,k,c,max(z[0] for z in q) if q else 0); g=[x.log[s['m']][0]['th'] for _,x in ac if s['m'] in x.log]; r=RT==2 and g and rdB(g[0],p['B'])
                    o_|={j for j,z in zip('1234',(f!=s['e']+d or not a,not(q and b),r and r[1][i]!=c,not ver(H.vk,s['m'],X(p['ct'],stream(wrf(p['wr'][i],k,bl,p['nu'],i+1)))))) if z}
    return n,o_
OFFS=False
def rd(z,l):      # the reading of history: from zid_l and the log alone, one lookup a place, backwards
    o=[]
    if RT==1:
        w,v,g,e=struct.unpack('<32s32sQQ',GLOG[3,z])
        for g in range(g)[::-1]: w,x=cut(GLOG[2|g<<4,w],0,32,64); o.append(x)
        for f in range(e)[::-1]: d=GLOG[b'pq-chain-G-files'+u32(f),v]; v=d[4:36]; o.append(set(cut(d,36,*[32]*num(d[:4])))); assert len(d)==36+32*len(o[-1])
        assert v==w==P0; return o[::-1]
    for l in range(l)[::-1]:
        d=GLOG[b'pq-chain-G-block'+u32(l),z]; a,b,z=struct.unpack_from('<II32s',d); q=40+4*a; fs=[]
        for _ in range(b): n=num(d[q:q+4]); fs.append(d[q+4:q+4+n]); q+=4+n
        assert q==len(d) and sum(struct.unpack_from('<%dI'%a,d,40))==b
        st=[]
        for j in range(a)[::-1]: z,x=cut(GLOG[1|l<<4|j<<34,z],0,32,32); st.append(x)
        o.append((st[::-1],fs))
    assert GLOG[0,z]==bytes(32)+P0; return o[::-1]
def sound(V,x):      # a mined statement: roots from the history under ITS zid, m, id, e, p from the form, Tie on all forms below (ports of the bodies released)
    s=ustm(x); o=rd(x[ZO:ZO+32],s['l']); e=ix(s['l']); f=parse(FORM[x[208:240]][0]); ok=(s['e'],s['p'],s['m'],s['idw'])==(e,pb(f['l']),txid(f),idw(f)) and e<=KS and x[176:208]==ty(BRANCH)
    if RT==1: F,lv=o[:e],o[e:]
    else:
        F,lv=[set() for _ in range(e+2)],[]
        for t,(st,fs) in enumerate(o):
            for b,sb in zip(fs,V.path[t+1].B['s']): g=parse(b); lv+=[leaf(g[k],t//E) for k in('cm0','cm1')]; F[t//E]|=set(g['nf'][t//E-ix(g['l'])]); ok&=V.path[t+1].memo(sb,lambda:not tie(dict(g,idw=idw(g),cm=[g[k].ljust(64,b'\0') for k in('cm0','cm1')]),REG[sb][2]))
    er=[[] for _ in range(s['l']//E+1)]; [er[num(y[OM:OM+2])].append(y) for y in lv]
    return ok and s['rt']==levels('nd',[(levels('nd',y,EN,DN)[-1] or [EN[DN]])[0] for y in er],EN,DT,DN)[-1][0] and s['R']==[File(y).root for y in F[:e]]+[RS]*(KS-e)
true=lambda V,l:[(y.st[0],y.B['f']) for y in V.path[1:l+1]] if RT==2 else [{v for x in V.span(f) for v in x.nm} for f in range(ix(l))]+[leaf(c,(y.t-1)//E) for y in V.path[1:l+1] for c in y.lv]
