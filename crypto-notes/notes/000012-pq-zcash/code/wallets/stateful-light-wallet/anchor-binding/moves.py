# Free-term model of action statements (V), authorization statements (S) and the recursion's moves. Ideal proofs: an object shows only its root.
# Question: can a party with a given view put a form of plan p on a chain that holds no released anchor / other (e, fee)?
# Views: vr view root, req device request, reply device reply, wit lent witness, z the plan's coin, bound a lent witness with signatures on the released items in place of the last group's planted key.
# bind B: signatures may be bound to the output anchor; Blive: the device's reply is such a signature. ground: first or last input.
# planted: a signing key planted in the first blind of each group. machine: what a reduction holds. ctl: one test or tie removed. locks: the witness and the reply, open once the party holds them.
import itertools
H=lambda t,*a:(t,)+a
def der(t,K):
    if t in K or isinstance(t,int): return True
    return isinstance(t,tuple) and t[0] not in('sig','atom') and all(der(x,K) for x in t[1:])
A=lambda n:('atom',n)
E=4
def anchors(): return [('an','T',l) for l in range(1,3)]+[('an',b,l) for b in'XY' for l in range(3,10)]
ep=lambda a:a[2]//E
def below(a0,a): return a0[2]<=a[2] and (a0[1]=='T' or a0[1]==a[1])
def lifts(a0,a,M): return (below(a0,a) or 'lift_any' in M) and 0<=ep(a)-ep(a0)<=1
class Plan:
    def __init__(s,kinds,clear,ground,planted):
        s.k=kinds; s.c=(len(kinds)+3)//4; s.clear=clear; s.planted=planted
        z,vr=A('z'),A('vr'); s.avk=A('avk'); ck=H('ck',H('hk',vr),z); co=lambda *i:H('co',ck,*i)
        s.tau=co(0); ins=[i for i,k in enumerate(kinds) if k=='s']; s.u=H('in',7) if clear else 0
        s.note={}
        for i in ins:
            b,nk=H('beta',vr,i),H('nk',vr,i); ak=H('ak',s.avk,b); rcm,psi=A(('rcm',i)),A(('psi',i))
            s.note[i]=dict(beta=b,nk=nk,ak=ak,rcm=rcm,psi=psi,cm=H('cm',H('k',rcm,H('pk',ak,H('hnk',nk))),psi,5))
        if clear: s.g=s.u; s.gj=0 if ground=='first' else s.c-1
        else: gi=ins[0] if ground=='first' else ins[-1]; s.g=s.note[gi]['cm']; s.gj=gi//4
        s.rho=H('rho',s.tau,s.g)
        for i,k in enumerate(kinds):
            if k=='o':
                sv=co(2,i); psi=H('pad',s.rho,sv); kk=A(('k',i)); b=co(3,i)
                s.note[i]=dict(beta=b,ak=H('ak',s.avk,b),s=sv,psi=psi,k=kk,cm=H('cm',kk,psi,5))
        s.lam={j:co(7,j) for j in range(s.c)}; s.kap={j:co(8,j) for j in range(s.c)}
        s.th={i:(H('l',H('m',s.lam[i//4]),s.kap[i//4]) if planted and i%4==0 else co(1,i)) for i in range(len(kinds))}
        s.kc=H('kchg',vr,co(4)); s.gam={j:co(5,j) for j in range(s.c)}; s.sig={j:co(6,j) for j in range(s.c)}
        s.p={j:(0 if (clear and ground=='first') else int(j<s.gj)) for j in range(s.c)}
        s.sl={j:[i for i in range(len(kinds)) if i//4==j] for j in range(s.c)}
        s.open={}
        for j in range(s.c):
            rk=H('rk',s.gam[j],*[s.note[i]['ak'] for i in s.sl[j]])
            B=H('acts',*[H('a'+kinds[i],s.th[i],s.note[i]['cm']) for i in s.sl[j]],H('fee',s.kc) if j==s.c-1 else 0)
            s.open[j]=(rk,B,s.rho,s.sig[j])
        s.D={j:H('desc',s.open[j][0],H('link',*s.open[j][1:],s.p[j])) for j in range(s.c)}
        s.tx=H('tx',*s.D.values())
    def body(s,e,fee):
        w=list(s.D.values())+[H('cm',s.kc,s.D[s.c-1],9-fee)]
        for i,k in enumerate(s.k):
            n=s.note[i]; w+= [H('nf',H('mk',n['nk'],n['ak'],n['rcm'],n['psi']),x) for x in(e,e+1)] if k=='s' else [n['cm'],n['psi']]
        return w
    def request(s):
        w=[s.rho,s.kc,*s.th.values(),*s.gam.values(),*s.sig.values()]
        for n in s.note.values(): w+=[n[f] for f in('beta','rcm','psi','k') if f in n]
        return w
    def witness(s,nolam=()):
        w=[s.rho,s.tau,s.kc,*s.th.values(),*s.gam.values(),*s.sig.values()]
        for n in s.note.values(): w+=[n[f] for f in('ak','nk','rcm','psi','k','s') if f in n]
        if s.planted:
            for j in range(s.c): w+=[s.kap[j],H('m',s.lam[j])]+([] if j in nolam else [s.lam[j]])
        return w
    def canV(s,j,K,M):   # modes in which group j's V has a derivable witness; bits new, shown are searched
        need=[*s.open[(j-1)%s.c],s.gam[j],s.rho,s.sig[j]]+([s.kc] if j==s.c-1 else [])
        for i in s.sl[j]:
            n=s.note[i]; need+=[n['ak'],s.th[i]]+([n['nk'],n['rcm'],n['psi']] if s.k[i]=='s' else [n['k']]+([] if 'no_pad' in M else [n['s']]))
        if not all(der(x,K) for x in need): return []
        pp=s.p[(j-1)%s.c]; ok=False
        for new,shown in itertools.product((0,1),(0,1)):
            if (j==0 and not new) or (new and pp) or s.p[j]!=int((new or pp) and not shown): continue
            if shown and not((der(s.tau,K) or 'no_tau' in M) and (s.g==s.u!=0 or s.g in[s.note[i]['cm'] for i in s.sl[j] if s.k[i]=='s'])): continue
            ok=True
        if not ok: return []
        if not s.planted: return ['own']
        if not(der(H('m',s.lam[j]),K) and der(s.kap[j],K)): return []
        return ['owe']+(['own'] if der(s.lam[j],K) else [])
def play(P,view,rel,bind,M,mach=None):
    # rel: released (e, fee, anchor). Returns (off-anchor win, other-terms win)
    K=set(); msg=lambda b:H('msg',P.tx,b)
    for e,f,a in rel: K|=set(P.body(e,f))
    if 'vr' in view: K|={A('vr'),P.avk}
    if 'req' in view: K|=set(P.request())
    if 'wit' in view: K|=set(P.witness())
    if 'bound' in view: K|=set(P.witness(nolam=(P.c-1,)))
    if 'z' in view: K|={A('z')}
    if 'reply' in view: K|={('sig',P.avk,msg(rel[0][2] if bind=='Blive' else 0))}
    it=lambda j,e,f:('V',j,e,f if j==P.c-1 else 0)
    F=set()
    if mach=='B':   # the reduction's machine: all provers' coins, only bound signatures
        K|={A('vr'),P.avk,A('z')}|set(P.request())|{('sig',P.avk,msg(a)) for _,_,a in rel}
    elif mach=='T' or 'bound' in view:
        if mach=='T': K|={A('vr'),P.avk,('sig',P.avk,msg(0))}|set(P.request())|set(P.witness(nolam=range(P.c)))
        K|={('sig',P.kap[j],H('it',it(j,e,f),a)) for j in range(P.c) for e,f,a in rel}
    elif mach=='E': K|={A('vr'),P.avk,A('z'),('sig',P.avk,msg(0))}|set(P.request())
    if not mach:
        for e,f,a in rel: F|={(it(j,e,f),a) for j in range(P.c)}|{(('S',j),0 if 'bare_S' in M else a) for j in range(P.c)}
    AN=anchors(); owe=set()
    for j in range(P.c):
        md=P.canV(j,K,M)
        for a in AN:
            for f in(1,2,3):
                if 'own' in md: F.add((it(j,ep(a),f),a))
                if 'owe' in md: owe.add((it(j,ep(a),f),a,j))
        if all(der(x,K) for x in[P.avk,P.gam[j],*P.open[j][1:]]+[P.note[i]['beta'] for i in P.sl[j]]):
            for a in AN:
                bs=[0]+([b for b in AN if b==a or 'b_untied' in M or (bind=='Blive' and lifts(b,a,M))] if bind in('B','Blive') else [])
                if any(('sig',P.avk,msg(b)) in K for b in bs): F.add((('S',j),a))
    for x,a0,j in owe:
        for a in AN:
            if lifts(a0,a,M) and ('no_sig' in M or ('sig',P.kap[j],H('it',x,a)) in K or
               ('sig_no_anchor' in M and any(('sig',P.kap[j],H('it',x,b)) in K for b in AN))): F.add((x,a))
    while True:
        G={(x,a) for x,a0 in F for a in AN if a0==0 or lifts(a0,a,M)}
        if 're' in M and 'vr' in view and 'req' in view:   # added move: keeps tau, s of the child, re-proves the rest
            G|={(it(x[1],ep(a),f),a) for x,_ in F if x[0]=='V' for a in AN for f in(1,2,3)}
        if G<=F: break
        F|=G
    off=terms=False; back=all(all((it(j,e,f),a) in F and (('S',j),a) in F for j in range(P.c)) for e,f,a in rel)
    for a in AN:
        for e in range(3):
            for f in(1,2,3):
                if e<=ep(a)<=e+1 and all((it(j,e,f),a) in F and (('S',j),a) in F for j in range(P.c)):
                    if not any(below(r[2],a) for r in rel): off=True
                    if not any(below(r[2],a) and r[:2]==(e,f) for r in rel): terms=True
    return off,terms,back
def plans(ground,planted):
    for n in range(1,10):
        for k in itertools.product('so',repeat=n):
            for clear in(0,1):
                if clear or 's' in k: yield Plan(k,clear,ground,planted)
RELS=[[(0,1,('an','X',3))],[(0,1,('an','X',5))],[(0,1,('an','X',3)),(1,2,('an','X',6))],[(1,1,('an','X',5)),(1,2,('an','Y',7))]]
def run(name,view,ground='last',planted=0,bind='',M=(),mach=None,step=7):
    n=o=t=b=0
    for q,P in enumerate(plans(ground,planted)):
        if len(P.k)>5 and q%step: continue
        for rel in RELS:
            x,y,z=play(P,set(view),rel,bind,set(M),mach); n+=1;o+=x;t+=y;b+=z
    print(f'{name:58s} plays {n} off-anchor {o} other e/fee/anchor {t} releases derivable {b}',flush=True)
run("stranger",[]); run("vr, req, reply",['vr','req','reply']); run('loan + vr + req, no reply',['wit','vr','req'])
run('both locks open (loan, vr, req, reply)',['wit','vr','req','reply'])
run("ctl vr req reply, ground first",['vr','req','reply'],ground='first'); run("ctl vr req reply, z known",['vr','req','reply','z'])
run("ctl vr req reply, tau untested",['vr','req','reply'],M=['no_tau']); run("ctl vr req reply, pad untested",['vr','req','reply'],M=['no_pad'])
run("ctl loan, S travels bare",['wit'],M=['bare_S']); run('ctl lifts untied',[],M=['lift_any'])
run("ctl added move, vr req reply",['vr','req','reply'],M=['re'])
run("extractor's machine, plain signature",[],mach='E'); run("bound signature: machine",[],bind='B',mach='B'); run("ctl bound signature, anchor untied",[],bind='B',mach='B',M=['b_untied'])
run("ctl bound-signature machine on plain rules",[],mach='B')
run("bound signature in use, all shown",['wit','vr','req','reply'],bind='Blive'); run("ctl bound signature in use, untied",['wit','vr','req','reply'],bind='Blive',M=['b_untied'])
run("planted key: machine",[],planted=1,mach='T',ground='first'); run("ctl planted key, no signature",[],planted=1,mach='T',M=['no_sig']); run("ctl planted key, anchor unsigned",[],planted=1,mach='T',M=['sig_no_anchor'])
run("planted key: vr req reply, ground first",['vr','req','reply'],planted=1,ground='first'); run("planted key: bound loan + vr req reply",['bound','vr','req','reply'],planted=1)
run("ctl planted key, plain loan + vr req reply",['wit','vr','req','reply'],planted=1)
run('ctl two added moves, both locks shut',['vr','req'],M=['re','bare_S']); run('both shut, vr req',['vr','req'])
