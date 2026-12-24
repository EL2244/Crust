# relation.py: structs of circuit.h and the payment relation on integers; returns the clauses that fail
from prim import *
u64=lambda *v:struct.pack('<%dQ'%len(v),*v); u32=lambda *v:struct.pack('<%dI'%len(v),*v)
RD,IH=16+128+64*DF,32+192+64*(DN+DT); WH=32+64+SL+96+24+2*OW+16+32*(RT==1); IN=IH+KS*RD; SH=48+7*32+128+128+64+32; ZO=592; PL=17576+CE
def pstm(s): return u32(2,KS,s['e'],s['p'],s['l'],0)+u64(s['fee'],max(s['vbal'],0),max(-s['vbal'],0))+PID+b'\0'+s['m']+s['a']+s['idw']+s['id']+s['nx']+s['nr']+b''.join(s['nf'][0])+(b''.join(s['nf'][1]) if s['p'] else Z)+b''.join(c.ljust(64,b'\0') for c in s['cm'])+s['rt']+s['zid']+b''.join(s['R'])+RS*(KS-len(s['R']))
def pinp(i): return u32(i['re'],i['j'],i['b'],0)+u64(i['v'],i['dir'])+i['bl']+i['nk']+i['rcm']+i['s']+i['a']+i['wr']+i['sib']+b''.join(u32(lv,g,d,0)+k+s for lv,(g,d,k,s) in i['rd'])
def pwit(w): return w['vk']+w['uw']+w['sig']+w['k']+w['nu']+w['th']+u64(w['w'],w['cap'],w['lmax'])+b''.join([o[:208] for o in w['ow']]+[o[208:] for o in w['ow']])+u64(*w['vo'])+w.get('ke',b'')+b''.join(map(pinp,w['in']))
def cut(b,o,*n):
    r=[]
    for k in n: r.append(b[o:o+k]); o+=k
    return r
def ustm(b):
    assert len(b)==SH+64*KS; n,K,e,p,l,_,fee,vp,vn=struct.unpack_from('<6I3Q',b); pid,m,a,idw,ty,nx,nr,a0,a1,b0,b1,c0,c1,rt=cut(b,48,*[32]*11,64,64,64)
    return dict(e=e,p=p,l=l,fee=fee,vp=vp,vn=vn,pid=pid,m=m,a=a,idw=idw,nf=[[a0,a1],[b0,b1]],cm=[c0,c1],rt=rt,R=cut(b,SH,*[64]*KS))
def uwit(b):
    assert len(b)==WH+2*IN; vk,uw,sig,k,nu,th,t,o0,o1,r0,r1,vo,ke=cut(b,0,32,64,SL,32,32,32,24,*((64,64,0,0,16,32),(208,208,32,32,16,0))[RT-1]); w=dict(vk=vk,uw=uw,sig=sig,k=k,nu=nu,th=th,ke=ke,ow=[o0+r0,o1+r1],vo=list(struct.unpack('<2Q',vo))); w['w'],w['cap'],w['lmax']=struct.unpack('<3Q',t); w['in']=[]
    for o in(WH,WH+IN):
        i=dict(zip('re j b _ v dir'.split(),struct.unpack_from('<4I2Q',b,o))); i.update(zip('bl nk rcm s a wr sib'.split(),cut(b,o+32,*[32]*6,64*(DN+DT)))); i['rd']=[]
        for q in range(o+IH,o+IN,RD): lv,g,d,_=struct.unpack_from('<4I',b,q); i['rd'].append((lv,(g,d,b[q+16:q+144],b[q+144:q+RD])))
        w['in'].append(i)
    return w
def words(w,i,x={}):      # tag, first word, c of an input; x: extra witness read only by rules left out in controls
    if not i['re']: return ('dm',i['s'],Z) if on('dmtag') else ('nf',i['s'],x.get('c',Z))
    c=cw(cmf(owf(i['rcm'],pkf(kdf(w['vk'],w['uw']) if on('kd') else x.get('kd') or kdf(w['vk'],w['uw']),i['bl'],i['nk'])),i['a'],i['j']&255,i['v']%LIM)); return 'nf',kxf(i['nk'],i['rcm'],c),c
def ports(s,w,x={}):
    q=[words(w,i,x) for i in w['in']]
    if RT==2: z=dict(op=[opf(o,v) for o,v in zip(w['ow'],w['vo'])])
    else: t=kst(w['ke'],w['nu']); z=dict(tg=t[:64],ce=X((kdf(w['vk'],w['uw']) if LK else w['vk']+w['uw']+w['k'])+w['th']+u64(w['w'],w['cap'],w['lmax'])+b''.join(i['bl']+i['nk']+i['rcm']+k+i['a']+u64(i['v']%LIM|i['b']%4096<<51|i['re']%2<<63)+o+u64(v%LIM|i['j']%256<<51) for i,(_,k,c),o,v in zip(w['in'],q,w['ow'],w['vo'])),t[64:])+bytes(8))
    return dict(z,y=[[h(t,k+PID,c,s['e']+d) if d<=s['p'] or not on('y1') else Z for t,k,c in q] for d in(0,1)],B=Bf(w['th'],w['ow'][0],w['w'],w['cap'],w['lmax'],s['idw'],[c if i['re'] else Z for i,(t,k,c) in zip(w['in'],q)]),nu=w['nu'],
      wr=[wrf(w['k'],k,i['bl'],w['nu'],j+1) if i['re'] else i['wr'] for j,(i,(t,k,c)) in enumerate(zip(w['in'],q))],ct=X(w['sig'],stream(w['k'])))
pport=lambda p:b''.join(p['y'][0]+p['y'][1])+p['B']+b''.join(o+t+le(v) for o,t,v in p.get('op',()))+p['nu']+b''.join(p['wr'])+p['ct']+p.get('tg',b'')+p.get('ce',b'')
def uport(b):
    a,c,d,e,B,o0,o1,nu,w0,w1,ct,tg,ce=cut(b,0,64,64,64,64,*((64,0,0),(224,288,288))[RT-1],32,32,32,SL,64,CE+8); p=dict(y=[[a,c],[d,e]],B=B,nu=nu,wr=[w0,w1],ct=ct)
    return dict(p,tg=tg,ce=ce) if RT==1 else dict(p,op=[(o[:208],o[208:280],num(o[280:])) for o in(o0,o1)])
def tie(s,p,x={}):
    d=dict(tnf=all(s['nf'][d][i]==name(p['y'][d][i]) for d in range(1+s['p']) for i in(0,1)),ta=s['a']==(name(p['B']) if RT==1 else afp(p['B'],p['op'][0],s['idw'])))
    if RT==2:
        d['tvx']=all(o[2]<LIM for o in p['op'])
        for j,o in enumerate(p['op']): d['cm%d'%j]=o[2]<1<<56 and s['cm'][j]==cmp(o,s['a'] if on('a') else x.get('a',s['a']),j).ljust(64,b'\0')
    return [k for k,v in d.items() if not v and on(k)]
def rel(s,w,p,strict=False,x={}):      # strict: also the idle reads and the step bits that the rows ask
    bad=[]; t=lambda k,v:v or not on(k) or bad.append(k); w=dict(w,nu=p['nu']); q=ports(s,w,x); e=s['e']
    t('y',q['y']==p['y']); t('B',q['B']==p['B']); t('ct',q['ct']==p['ct'])
    if RT==1: t('tg',q['tg']==p['tg']); t('ce',q['ce']==p['ce'])
    for a,b in zip(q.get('op',()),p.get('op',())): t('tv',a[1]==b[1]); t('vx',a[2]==b[2]%LIM); t('vxr',b[2]<LIM)
    for j,i in enumerate(w['in']):
        tg,k,c=words(w,i,x); t('fmt',i['re']<2 and i['b']<4096 and i['j']<256); t('vin',i['v']<LIM)
        if i['re']: t('path',climb('nd',leaf(c[:OM],i['b']&4095),i['dir'],i['sib'])==s['rt']); t('wr%d'%(j+1),q['wr'][j]==p['wr'][j])
        else: t('v0',i['v']==0); t('db',RT==2 or i['b']==e)
        lv=[r[0] for r in i['rd']]
        if strict: t('step',set(lv)<={0,1} and lv==sorted(lv) and lv.count(0)<=i['b'])
        for f,(l,(g,d,ks,sb)) in enumerate(i['rd']):
            owe=i['re'] and i['b']+(not on('first'))<=f<e-(not on('last'))
            if owe or strict: t('gap',g<3 and num(ks[32*g:32*g+32])<num(name(h('nf',k+PID,c,f)))<num(ks[32*g+32:32*g+64])); t('root',climb('fn',h('fl',ks[:64],ks[64:]),d,sb)==(s['R'][f] if owe or l else RS))
    a=s['a'] if on('a') else x.get('a',s['a'])
    for j in(0,1): t('vout',w['vo'][j]<LIM); t('cm%d'%j,RT==2 or s['cm'][j]==cmf(w['ow'][j],a,j,w['vo'][j]%LIM).ljust(64,b'\0'))
    t('chg',w['vo'][0]+s['fee']==w['w']); t('cap',s['fee']<=w['cap']); t('capw',w['cap']<=w['w']<LIM); t('lmax',s['l']<=w['lmax']<1<<56)
    d=sum(i['v'] for i in w['in'])+s['vn']-w['vo'][1]-w['w']-s['vp']; t('bal',(d%LIM if not on('int') else d if on('vout') else d%2**64)==0); t('sig',ver(w['vk'],s['m'],w['sig'])); return bad
if __name__=='__main__':      # relation.py stm wit [ports]
    import sys; f=[open(a,'rb').read() for a in sys.argv[1:]]; s,w=ustm(f[0]),uwit(f[1]); assert s['pid'][:31]==PID; p=uport(f[2]) if f[2:] else ports(s,w); print(rel(s,w,p),rel(s,w,p,True),tie(s,p))
