# Attacks on the wallet model of model.py. Each function returns a true value iff its attack works, and is run under the full rules and under mutants.
# account_overlap and salt_reuse always add the mutant coins_no_ad, under which the envelope ignores the label.
import math,collections
from model import *
def ok(f):
    try: return f()
    except AssertionError as e: return False
def mint_opened():
    (a,b,c),C=setup(1); RULES.clear(); o=C.mk(a.A,[to(b,700,'secret',0)]); C.mine((),o); l=C.b[-1]['lv'][0]
    rec=closure({l[f] for f in('cm','c','out','mem','N','ad')}|set(b.ad[0]))[1]; return bool({l['c'],l['cm'],l['out'],l['mem']}&rec)
def mint_opened_ovk(): # same, adversary also holds the miner's ovk
    (a,b,c),C=setup(1); RULES.clear(); o=C.mk(a.A,[to(b,700,'secret',0)]); C.mine((),o); l=C.b[-1]['lv'][0]
    return l['c'] in closure({l[f] for f in('cm','c','out','mem','N','ad')}|set(b.ad[0])|{a.A.ovk})[1]
def mint_repeats():
    (a,b,c),C=setup(1); s=[]
    for _ in(0,1): o=C.mk(a.A,[to(b,700,'',0)],ZC); C.mine((),o); s.append({o[0][f] for f in('N','out','mu','c','cm')})
    return bool(s[0]&s[1])
def branch_loss():
    (a,b,c),C=setup(1); n=a.notes(C); BR[0]=2; t=send(a,C,n,[to(b,50,keep=0)]); l=leaf(t,1); return bool(C.mine([t])) and not In(b.A.ivk,l)
def account_overlap():
    (a,b,c),C=setup(1); MUT.add('coins_no_ad'); sd=[rb() for _ in range(4)]; u=[User(True,sd[:3]),User(True,sd[:2]+sd[3:])]
    ts=[Build(x.A,C,[],[to(b,50,keep=0)],z=ZC,gift=500,truth=False) for x in u]; account_overlap.ak=bool(set(u[0].A.ak)&set(u[1].A.ak)); return len(set(fields(ts[0]))&set(fields(ts[1]))) or False
def spend_linked():
    (a,b,c),C=setup(1); t=send(c,C,c.notes(C),[to(a,50,i=1)]); C.mine([t]); s=send(a,C,[n for n in a.notes(C) if n['val']==50],[]); C.mine([s]); nf=[e for e,w in zip(s['cells'][0]['nf'],s['W']) if w['real']][0]
    return nf in closure({a.A.nk,a.A.pol,t['W'][1]['o']['rcm'],*a.ad[1],*C.lam,*C.nf})[1]
def rest_unsigned(): # a relay replaces the memo and the record of a signed transaction
    (a,b,c),C=setup(1); t=send(a,C,a.notes(C),[to(b,50)]); f=dict(t,cells=[dict(t['cells'][0],mem=rb(M+16),out=rb(48))])
    return C.valid(f)
def public_out_repeat():
    (a,b,c),C=setup(1); n=a.notes(C); v=[send(a,C,n,[],z=ZC,xout=[(x,100)]) for x in'tu']; return len(set(fields(v[0]))&set(fields(v[1])))>1
def foreign_record():
    (a,b,c),C=setup(1); x=C.x(500); Ax=copy.copy(c.A); Ax.ovk=a.A.ovk; t=join(Build(a.A,C,[],[],xin=[x],tot=2),Build(Ax,C,c.notes(C),[to(b,400,'planted')],lo=2,tot=2,truth=False)); a.sign(t); c.force(t,1)
    assert C.mine([t]); l=C.b[-1]['lv'][3]; foreign_record.out=bool(Out(a.A.ovk,l)); return bool(believe(a.A,C,l,[x]))
def skipped_record(): # a record in an output that the device does not check
    (a,b,c),C=setup(1); t=Build(a.A,C,a.notes(C),[to(b,5,'unseen')]); t['op'][1]=['skip']; a.sign(t); return bool(C.mine([t]) and believe(a.A,C,C.b[-1]['lv'][1]))
def hidden_record(): # the host spends a zero note that is not the account's dummy, so that a later scan does not believe an approved record
    (a,b,c),C=setup(1); d=lambda:dict(v=0,amt=0,mode=0,w=0,rho=rb(),rcm=rb(),bl=rb(),lam=rb()); t=send(a,C,[d(),d()],[to(b,5)],xin=[C.x(500)]); return bool(C.mine([t])) and not believe(a.A,C,C.b[-1]['lv'][1])
def payee_position():
    (a,b,c),C=setup(1); n=a.notes(C); k=collections.Counter();
    for _ in range(300): t=Build(a.A,C,n,[to(b,5)],m=3); k[[p[0] for p in t['op']].index('pay')]+=1
    payee_position.k=dict(k); return min(k.get(i,0) for i in(1,3,5))<60
def double_credit():
    (a,b,c),C=setup(1); t=send(a,C,a.notes(C),[to(b,50)]); C.mine([t]); v=bal(b.notes(C)); [C.mine() for _ in range(20)]; C.nf.clear()
    assert C.mine([dict(t,forged=1,h=len(C.b)-1,hb=C.b[-1]['h'])]); double_credit.own=len([n for n in scan(a.A,C) if not n['mode']]); return bal(b.notes(C))>v or double_credit.own>1
def silent_burn():
    (a,b,c),C=setup(1); n=a.notes(C)[0]; t=Build(a.A,C,[dict(n,amt=0)],[],xin=[C.x(50)]); r=a.sign(t); return bool(C.mine([t])) and r[2]==0 and n['lam'] not in[m['lam'] for m in a.notes(C)]
def understated_input(): # host understates an input on the screen
    (a,b,c),C=setup(1); n=a.notes(C)[0]; t=Build(a.A,C,[n],[],xout=[('t',900)]); i=[w['real'] for w in t['W']].index(True); r=a.sign(t,claim={i:dict(n,amt=100)}); return bool(C.mine([t])) and r[2]==100
def input_as_dummy():
    (a,b,c),C=setup(1); n=a.notes(C)[0]; t=Build(a.A,C,[n],[],xout=[('t',900)]); i=[w['real'] for w in t['W']].index(True); r=a.sign(t,claim={i:dummy(a.A,t['cells'][0]['N'],i)}); return bool(C.mine([t])) and r[2]==0
def stray(Z2): # the change goes, beside dummies, to a second reference that the wallet does not scan
    (a,b,c),C=setup(1); Z=Z2(a); t=join(Build(Acct(Z),C,[],[],tot=2,gift=900,truth=False),Build(a.A,C,a.notes(C),[to(b,50)],lo=2,tot=2,gift=-900)); t['sc']=[(0,3,*t['sc'][0][2:])]
    r=a.sign(t,more=[Z]); return bool(C.mine([t])) and r[1]>bal(a.notes(C))
def stray_descriptor(): return stray(lambda a:(*a.Z[:3],[(a.A.ak[0],rb())]))
def stray_index(): return stray(lambda a:mkZ(a.seeds,'single',77)[1])
def cache_pattern():
    (a,b,c),C=setup(2); C.mine()
    try:
        h=Host(a); h.view(C); h.view(C); C.mine(); h.view(C); h.view(C.fork(1)); Host(a).view(C); return False
    except AssertionError: return True
def salt_reuse():
    (a,b,c),C=setup(1); MUT.add('coins_no_ad'); fs=rb(); rho=rb(); o=[pay(a.A.ovk,1,rb(),rho,b.ad[0],5,'',fs) for _ in(0,1)]; return [f for f in('c','cm','out') if o[0][f]==o[1][f]] or False
for f,ms in((mint_opened,['salt_is_r+mu_from_r']),(mint_opened_ovk,['salt_is_r']),(mint_repeats,['Vm_no_h','Vm_no_h+mu_from_r']),(branch_loss,['no_did']),(account_overlap,['no_acc','no_acc+mu_from_r']),(spend_linked,['nf_no_bl']),(rest_unsigned,['rest_by_cs']),(public_out_repeat,['V_no_Xout']),(foreign_record,['believe_X']),(skipped_record,['skip_free']),(hidden_record,['dev_any_dummy']),(payee_position,['payees_first']),(double_credit,['scan_list','set_by_lam']),(silent_burn,['nf_no_amt','dev_any_dummy','nf_no_amt+dev_any_dummy']),(understated_input,['nf_no_amt']),(input_as_dummy,['dev_skip_dummy']),(stray_descriptor,['dev_ak_only','no_kept_bound','dev_ak_only+no_kept_bound']),(stray_index,['no_kept_bound']),(cache_pattern,['cache_hits_only']),(salt_reuse,['mu_from_r','mu_from_r+k_no_ad'])):
    r=[]
    for m in['']+ms: reset(m.split('+') if m else[],f.__name__); r.append((m or 'full',ok(f),dict(f.__dict__) or ''))
    print(f.__name__,r)
reset([],'c')
(s,b,c),C=setup(2,True); n=s.notes(C); N=rb(24); u=[send(s,C,n,[p],N=N) for p in(to(b,50),to(b,60),to(c,90))]; cc=lambda t,f:t['cells'][0][f]
print('limit, host reuses N: valid',[C.valid(t) for t in u],'label equal',leaf(u[0],1)['ad']==leaf(u[2],1)['ad'],'c equal same payee',cc(u[0],'c')==cc(u[1],'c'),'cm equal',cc(u[0],'cm')[1]==cc(u[1],'cm')[1],'pads reused',any(len(v)>1 for v in PADS.values()),'mined',len(C.fork(0).mine(u)))
t=u[0]; D=C.fork(0); D.mine(); f=dict(t,h=len(D.b)-1,hb=D.b[-1]['h']); E=D.fork(0); [E.mine() for _ in range(4)]
print('holder of witness and signature re-anchors: valid',D.valid(f),'phi',C.phi(t),'->',D.phi(f),'cap',t['sc'][0][3],'| past D',E.valid(dict(t,h=len(E.b)-1,hb=E.b[-1]['h'])))
(a,b,c),C=setup(1); o=C.mk(a.A,[to(b,5,'x'),to(c,5,'y')]); g=dict(o[1],cm=rb(),c=rb(64)); D=C.fork(0); D.mine((),[dict(o[0],mem=rb(M+16),out=rb(48)),g]); l=D.b[-1]['lv'][0]; n=In(b.A.ivk,l); E=C.fork(0); E.mine((),[dict(o[0],cm=rb())]); l2=E.b[-1]['lv'][0]; G=C.fork(0); G.mine(); G.mine((),o)
print('limit, mint lifted to another output: credited',bool(n),'memo',memo(n['k'],l),'| other cm: In',bool(In(b.A.ivk,l2)),'dtk hit',bool(Dec(did(1),b.A.ivk.dt,l2['c'],l2['ad'])),'| other height: In',bool(In(b.A.ivk,G.b[-1]['lv'][0])))
(a,b,c),C=setup(1); t=join(Build(c.A,C,c.notes(C),[],tot=2,gift=-900),Build(a.A,C,[],[to(b,5)],lo=2,tot=2,gift=900)); c.sign(t); r=a.sign(t,si=1); C.mine([t])
print('link-funded cell kept',r[1],'scan',bal(a.notes(C)),'truth',truth(a.A,C),'record believed',bool(believe(a.A,C,C.b[-1]['lv'][3])))
(a,b,c),C=setup(2); ts=[]
for n in c.notes(C): t=join(Build(c.A,C,[n],[],tot=2,gift=-900),Build(a.A,C,[],[to(b,5)],lo=2,tot=2,gift=900,z=ZC)); c.sign(t); a.sign(t,si=1); ts.append(t)
print('rootless cell, const z, two compositions: equal bytes',ts[0]['cells'][1]==ts[1]['cells'][1],'mined',len(C.mine(ts)))
(a,b,c),C=setup(1)
def tm(j,ad,nf,o,op):
    if j: o.update(c=b'MARK'*16,mem=rb(M+16))
t=send(a,C,a.notes(C),[],tamper=tm); print('limit, host marks own c, mem: mined',bool(C.mine([t])),'funds found',bal(a.notes(C))==truth(a.A,C))
(a,b,c),C=setup(1); t=send(a,C,a.notes(C),[to(b,50)]); D=C.fork(0); C.mine([t]); D.mine(); D.mine([dict(t,h=len(D.b)-1,hb=D.b[-1]['h'])]); nf=lambda u,X:{nfof(u.A.nk,u.A.pol,n) for n in u.notes(X) if not n['mode']}
print('reorg at other price: payee nf equal',nf(b,C)==nf(b,D),'change nf equal',nf(a,C)==nf(a,D))
for w,lim in((4,22),(8,22)):
    seen=set();k=rb();i=0
    while i<1<<lim:
        i+=1; x=hashlib.blake2s(k+i.to_bytes(8,'little'),digest_size=w).digest()
        if x in seen: break
        seen.add(x)
    print('fingerprint of',8*w,'bits:','collision at 2^%.1f'%math.log2(i) if i<1<<lim else 'none in 2^%d'%lim)
def decoy(mu):
    reset(mu,'x'); (a,v,m),C=setup(1); n=a.notes(C)+[]; N=rb(24); D=did(1); d=rb(16); sg=H('sg',m.A.ivk.dt,D,d); dec=(v.ad[0][0],D,d,sg,Addr(H('kem',m.A.ivk.dt,D),d))
    t1=send(a,C,n,[(dec,50,'x',1,m.A)],N=N,truth=False); l1=leaf(t1,1); mu=Dec(D,m.A.ivk.dt,l1['c'],l1['ad'])[1]
    t2=send(a,C,n,[to(v,60)],N=N); l=leaf(t2,1); return l['ad']==l1['ad'],bool(Open(kpay(mu,l['ad'],v.ad[0][2],v.ad[0][0],h0),v.ad[0][0],None,l))
print('decoy body, N replayed (label equal, opened): full',decoy([]),'| seed without au',decoy(['mu_no_au']))
def twin(mu,lim):
    reset(mu,'x'); (a,b,m),C=setup(1); D=did(1); pk=m.ad[0][0]; seen={}; sd=h0('kem',m.A.ivk.dt,D)
    for i in range(1,lim):
        d=rb(16); sg=h0('sg',m.A.ivk.dt,D,d); x=(pk,D,d,sg,Addr(sd,d)); u=fp(x); RULES.clear()
        if u in seen:
            ts=[Build(p.A,C,p.notes(C),[(y,50,'',1,m.A)],truth=False) for p,y in((a,x),(b,seen[u]))]; sc=[p.sign(t)[0][0][0] for p,t in zip((a,b),ts)]
            ds=[Dec(D,m.A.ivk.dt,leaf(t,1)['c'],leaf(t,1)['ad'])[0] for t in ts]; return 'tries 2^%.1f, screens equal %s, payee tells payers apart %s'%(math.log2(i),sc[0]==sc[1],ds[0]!=ds[1])
        seen[u]=x
    return 'none in 2^%d'%math.log2(lim)
print('twin bodies: fp 24 bits:',twin(['fp_short'],1<<15),'| fp 256 bits:',twin([],1<<15))
