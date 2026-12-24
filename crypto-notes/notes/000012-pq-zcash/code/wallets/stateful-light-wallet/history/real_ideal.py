# Names-only real/ideal model of the history rules. A real wallet (keys, disk) runs against a keyless simulator fed only the listed leak, under the same adaptive adversary. Not a proof.
# Adversary: owns servers, mempool, miners, payers' timing, the wallet's view (index ahead/behind, deep forks, forged files), discovery lies, kills.
# ctl names a mode or a mode with one rule deleted: '' lean private reads, tight padded private reads, track notes tracked by lookups with marked stretches, loan lent plans; track-tight, tight-orphan and tight-dead add stretches, orphaned notes and reads of dead plans to tight.
# acc names accidents (wipe, roll, clone, mix); a trailing ! makes servers true. sched keeps stretches on the files that tight reads pad.
# DIFF: the two views differ. MATCH: an asked name shows in a form. BAD: a stated property fails. Other keys count events.
import random,sys,hashlib,copy
from collections import Counter,defaultdict
from multiprocessing import Pool
G=4
def cls(n,b=2):
    while b<n:b*=2
    return b
class View:
    def __init__(s): s.ev=[]; s.occ=defaultdict(list); s.full=set(); s.h=b''; s.fair=0; s.match=0; s.frm=set(); s.ask=set()
    def show(s,e,names,full):
        i=len(s.ev); old=tuple(sorted(tuple(s.occ[n]) for n in names if n in s.occ)); s.ev.append((e,old)); s.h=hashlib.sha256(s.h+repr((e,old)).encode()).digest()
        if e[0]=='form': s.frm|=set(names)
        if e[0]=='ask': s.ask|=set(names)
        for n in names: s.occ[n].append(i)
        if full: s.full|=set(names)
    def coin(s,seed,tag): return random.Random(hashlib.sha256(s.h+repr((seed,tag)).encode()).digest())
def serve(V,seed,t,a,names,R,ctl,files):
    "one ask of one file; adversary answers ok, refuses, spoils slot j, or plants a word it holds in full. returns set of bad names, hits"
    V.show(('ask',t,a['sess'],a['f'],len(names)),names,ctl=='fullword')
    c=V.coin(seed,'srv'); x=c.random(); j=c.randrange(len(names)); hits={n for n in names if n in files.get(a['f'],())}
    if V.fair: return set(),hits
    if x<.12: return set(names),set()
    if x<.3: return {names[j]},hits
    if x<.4 and names[j] in V.full: return set(),hits|{names[j]}   # forged file with a planted word
    return set(),hits
class Wal:   # real: keys and disk. sim: same public moves, no keys
    def __init__(s,real,ctl,R): s.real=real;s.ctl=ctl;s.R=R;s.z=None;s.asks=[];s.marks=set();s.A=set();s.rows={};s.n=0;s.passes=[];s.gone=set();s.seen=set();s.pre=set();s.zh=[];s.y=0;s.fake=set();s.on=set();s.known=set();s.gap={};s.req=set();s.us=set();s.rq=set();s.pause=0;s.id=R.random()
    def new(s,f,w,cells,sess,kind,who=None):
        s.n+=1; nm=[('n',)+c for c in cells]+[('d',s.id,s.n,i) for i in range(w-len(cells))]
        s.R.shuffle(nm)
        a=dict(f=f,names=nm,sess=sess,ver=None,kind=kind,who=who); s.asks.append(a); s.A|=set(cells); return a
    def run(s,V,seed,t,v,ver,files,kill):
        for a in s.asks:
            if a['f']>=v or a['ver']==ver[a['f']]: continue
            if s.ctl=='freshpad' and a.get('sent'): s.n+=1; a['names']=[n if n[0]=='n' else('d',s.id,s.n,i) for i,n in enumerate(a['names'])]
            a['sent']=1; bad,hits=serve(V,seed,t,a,a['names'],s.R,s.ctl,files)
            if kill: return True
            if s.ctl=='slotverdict': bad={n for n in bad if n[0]=='n'}
            if bad: continue
            fake=any(n not in files.get(a['f'],()) for n in hits); a['ver']='x' if fake else ver[a['f']]
            for n in a['names']:
                if n[0]=='n':
                    if n in hits: (s.fake if fake and s.ctl!='stickyhit' else s.gone).add(n[1]); V.show(('alarm',t),[],0)
                    elif not fake: s.rows[n[1:]]=ver[a['f']]
        for p in s.passes:
            if p['f']>=v or p['ver']==ver[p['f']]: continue
            V.show(('pass',t,p['f'],p['w']),[],0)
            if not V.fair and V.coin(seed,'pir').random()<.3: continue
            p['ver']=ver[p['f']]
            for c in p['cells']:
                if ('n',)+c not in files.get(p['f'],()): s.rows[c]=ver[p['f']]
                elif s.ctl=='passaudit': V.show(('alarm',t),[],0)
    def open_(s,kind,ver,who=None,t=0,lo=0,u=0): return any(a['kind']==kind and a['ver']!=ver[a['f']] and (who is None or a['who']&set(who)) and (kind!='main' or t-a['sess'][0]<3 or lo<=a['f']<u) for a in s.asks) or (kind=='main' and s.ctl!='tight-nowait' and any(p.get('pad') and p['ver']!=ver[p['f']] for p in s.passes))
def play(seed,ctl,acc,sched):
    true=bool(acc) and acc[-1]=='!'; acc=acc and acc.strip('!')
    tight=ctl.startswith('tight') or ctl.startswith('track-tight'); track=ctl.startswith('track')
    E=random.Random(seed); Vr,Vs=View(),View(); W=Wal(1,ctl,random.Random(seed+1)); S=Wal(0,ctl if ctl=='fullword' else '',random.Random(seed+2))
    e=3; ver=defaultdict(int); files=defaultdict(set); born={}; vis={}; forms=[]; mined={}; nk=0; twin={}
    I=dict(z=None,cov=set(),shown=set(),owed={},late=defaultdict(list)); bad=Counter(); snaps=[]; lostz=0; heal=-1; other=set()
    for k in range(E.randint(0,3)): born[nk]=E.randint(0,e); vis[nk]=0; nk+=1
    pend=None; deep=0; tv=0; me={}; ff={}; orph={}; lent=set()
    for t in range(1,60):
        c=Vr.coin(seed,('env',t)); fair=Vr.fair=Vs.fair=t>=50
        step=c.choice([0,0,0,1,1,2,c.randint(3,9)]) if not fair else 1
        for y in range(e,e+step+1):
            for X in forms:
                if not X.get('ghost') and X['e']<=y<=X['e']+1 and not any(k in mined for k in X['in']) and c.random()<.3:
                    for k in X['in']: mined[k]=y; me[k]=X['e']; files[y].add(('n',k,y))
                    for V in(Vr,Vs): V.show(('mined',t,X['id'],y),[],0)
            if E.random()<.3 and t<52: born[nk]=y; vis[nk]=t+(E.randint(1,1 if true else 9) if E.random()<.15 else 0); nk+=1
        e+=step; v=e; x=1 if true else c.random()
        if not fair and x<.06:   # deep fork: files from f0 change, spends unmined, births move, every key born at or after f0 gets a twin cm
            f0=max(0,e-c.randint(1,3)); deep=1
            for f in range(f0,e+9): ver[f]+=1; files[f]=set()
            mined={k:y for k,y in mined.items() if y<f0}
            for k in born:
                if born[k]>=f0: born[k]=E.randint(f0,e); twin[k]=twin.get(k,0)+1
            W.gone=set(); W.seen&=set(mined); e=c.randint(f0,e); v=e
            for k in born:
                if born[k]>e: born[k]=e
        elif not fair and x<.12: v=max(0,e-c.randint(1,2))
        elif not fair and x<.16: v=e+c.randint(1,2)
        vv=ver if v<=e else defaultdict(int,{f:(ver[f] if f<e else -t) for f in range(v+9)})   # forged files ahead
        lie=not fair and not true and c.random()<.3; kill=not fair and c.random()<.08
        if acc and E.random()<.06 and not fair:
            kind=acc if acc!='mix' else E.choice(['wipe','roll','clone'])
            lostz=max(lostz,W.z or 0); other|=W.marks
            if kind=='clone':
                cand=[k for k in born if k not in mined and born[k]<=e]
                if cand:
                    k=E.choice(cand); X=dict(id=len(forms),e=e,**{'in':[k]}); forms.append(X); other|={(k,e),(k,e+1)}
                    Vr.show(('form',t,e),[('n',k,e),('n',k,e+1)],1)
                    for f in range(max(born[k],e-2),e): Vr.show(('cloneask',t,f),[('n',k,f)],0)
            else:
                W=copy.deepcopy(E.choice(snaps)) if kind=='roll' and snaps else Wal(1,ctl,random.Random(seed+t)); W.id=E.random(); pend=None
            heal=max(heal,lostz,max([X['e']+2 for X in forms],default=0),e)
        if acc and t%4==0: snaps.append(copy.deepcopy(W))
        W.seen&=set(mined)   # a loaded disk's verdicts stand with their blocks
        if ctl!='stickyhit': W.gone&=set(mined)
        W.pre&=set(mined); W.seen|=W.pre; cv=v if fair else max(0,v-c.choice([0,0,0,1,2])); ans=fair or c.random()>.25; lie=lie or not ans   # cv: tables that answered payment sessions reached; pre: seen, not final
        kn=(lambda k:k in W.req or k in W.known and mined[k]>W.gap.get(k,-1)) if track else (lambda k:True); om={q[0] for q in W.marks}
        s0=W.seen|W.pre
        W.pre=set() if lie or cv<v else {k for k in mined if mined[k]==v and kn(k)}-W.seen
        if ctl!='noseenmark': W.marks|={(k,me[k]+d) for k in W.pre for d in(0,1)}-W.A
        if not lie: W.seen|={k for k in mined if mined[k]<cv and kn(k) and (ctl!='skipgap' or k in om or mined[k]>=v-1 or W.z is None or k in W.gone)}
        if cv<v and ctl!='nolower': cv=max(0,cv-1)   # cv one lower unless the payment tables are read to the tip
        if ans: tv=t
        elif ctl!='refusedmoves': cv=0
        sil=not fair and c.random()<.2
        if sil: cv=0
        else: W.us.add(v); I.setdefault('us',set()).add(v)
        newn=set()
        if track:
            fnd={k for k,b in born.items() if (vis[k]<=tv or fair) and b<=v}; newn=fnd-W.known
            if (W.seen|W.pre)-s0-om: W.pause=1
            if ans: W.known|={k for k in sorted(newn) if (fair or W.z is None or E.random()<.6) and k%4}
            for k in sorted(newn):
                if ans and W.z is not None and not fair and (not sched or born[k]>=W.z and all({f,f-1}&(W.on|(set() if sil else {v})) for f in range(born[k],v+2))) and (E.random()<.33 if k in W.known else k%4==0 and E.random()<.1):
                    W.known.add(k); W.gap[k]=v; bad['gaps']+=1; gc={(k,f) for f in range(born[k],v+(1 if ctl=='track-short' else 2))}
                    if ctl!='track-nogap': W.marks|=gc-W.A; I['shown']|=gc-I['cov']; forms.append(dict(id=len(forms),e=v,own=None,ghost=1,**{'in':[k]}))
            newn={k for k in newn if k%4 and k not in W.gap}
            if not newn and ans and cv==v: W.pause=0
            if W.z is None and newn: continue
            if W.pause and W.z is not None and ctl!='track-nopause': cv=0
        if W.z is None and (not ans or cv<v): continue   # no disk: wait till Sync has no need; the payment wallet's verdict, an input to both worlds
        held={k:b for k,b in born.items() if (vis[k]<=tv or fair) and b<=v and k not in W.seen and (ctl=='track-unchecked' or k in W.req or not(k in newn and b<v)) and (k%4 or k in W.known or ctl=='track-dust')}
        if ctl.startswith('tight-orphan') and not fair:
            for k in sorted(held):
                if held[k]==v and (k,v) in W.marks and k not in mined and k not in orph and c.random()<.3:
                    orph[k]=[v,t+c.randint(1,9)]; born[k]=c.choice([v+1,10**6]); vis[k]=t+c.randint(1,3); del held[k]; bad['orphans']+=1
                    for X in forms:
                        if k in X['in']: X['ghost']=1; X['own']=None
            for k,o in orph.items():
                if len(o)==2 and t>=o[1] and W.z>=o[0]+2:
                    o.append(1); bad['BAD dead read needs own pass']+=any((k,f) not in {q for p in W.passes if p.get('pad') for q in p['cells']} for f in(o[0],o[0]+1))
        if ctl=='tight-fakefin' and not fair:   # two liars show a held form as final for some ticks
            for X in forms:
                if c.random()<.1: ff.update({k:t+c.randint(1,5) for k in X['in'] if k not in mined})
            held={k:b for k,b in held.items() if ff.get(k,0)<t}
        # ---- ideal leak (reads the story, never the wallet's asks)
        if I['z'] is None: I['z']=min(list(held.values())+[cv])//G*G
        z0=I['z']; L=dict(first=z0,w={f:cls(sum(b<(f//G+1)*G for b in held.values())) for f in range(z0,cv)},late=[],owed={})
        zh=I.setdefault('zh',[z0,z0]); y0=I.setdefault('y',z0); y1=max(y0,min(zh[-2],cv)); L['echo']={}
        for f in range(y0,y1):
            cs={(k,f) for k,b in held.items() if b<=f}-I['cov']-I['shown']; L['echo'][f]=cls(len(cs)); I['cov']|=cs; bad['echoed']+=len(cs)
        I['y']=y1
        if ans: zh.append(max(z0,cv))
        left={(k,f) for k,b in held.items() for f in range(b,min(z0,cv))}-I['cov']-I['shown']; lk={k for k,f in left if f<y1 and t%3==0}; left={q for q in left if q[0] in lk}
        if left:
            L['late'].append((min(f for k,f in left)//G*G,min(z0,cv),cls(len(lk)))); I['cov']|=left
            for k in lk: I['late'][k].append((t,0))
        for k,b in sorted(held.items()):
            I['cov']|={(k,f) for f in range(max(b,z0),cv) if (k,f) not in I['shown']}
        I['z']=max(z0,cv)
        L['pad']={}
        if tight:
            for f in [g for g in range(z0,cv) if ({g,g-1} if ctl=='track-tight-two' else {g,g-1,g-2})&I.setdefault('on',set())]:
                cs=[(k,g) for (k,g) in I['shown'] if g==f and (k in held and held[k]<=f or k in orph and k not in W.seen and (ctl=='tight-orphan' or t>=orph[k][1]))]; L['pad'][f]=cls(len(cs)); bad['overflow']+=len(cs)>2
                for q in cs: I['owed'][q]=(t,f,'p')
            sil or I.setdefault('on',set()).add(v)
        want={(k,f) for k in pend['in'] for f in range(pend['e'])} if pend and 'e' in pend else set()
        want|={(k,f) for k,g in W.gap.items() if k not in W.req for f in range(g+2)}
        for (k,f) in sorted(I['shown']):
            dead=all(X['e']+2<=I['z'] for X in forms if k in X['in'])
            if k in held and held[k]<=f<min(v,I['z']) and (k,f) not in I['owed'] and (dead or (k,f) in want): L['owed'][f]=L['owed'].get(f,0)+1; I['owed'][(k,f)]=(t,f); bad['demand']+=1; bad['BAD demand with no deep fork']+=tight and not deep
        # ---- simulator
        if S.z is None: S.z=L['first']
        for f,w in L['echo'].items(): S.new(f,w,[],(t,'e'),'main')
        for i,(a,b,w) in enumerate(L['late']):
            for f in range(a,b): S.new(f,w,[],(t,'s',i),'late',{(t,i)})
        for f in range(S.z,cv): S.new(f,L['w'][f],[],(t,'m'),'main')
        S.z=max(S.z,cv)
        for f,w in sorted(L['pad'].items()): S.passes.append(dict(f=f,w=w,ver=None,cells=[],id=(t,f,'p'),pad=1))
        for f,n in sorted(L['owed'].items()): S.passes.append(dict(f=f,w=cls(n),ver=None,cells=[],id=(t,f)))
        S.run(Vs,seed,t,v,vv,files,kill)
        # ---- real wallet, history rules
        if fair or c.random()<.5: W.fake=set()   # the forged record is found off the chain
        H={k:b for k,b in held.items() if k not in W.gone and k not in W.fake}
        if ctl=='bycm': W.marks={c for c in W.marks if twin.get(c[0],0)==W.__dict__.setdefault('tw',{}).get(c,0)}
        if W.z is None: W.z=min(list(H.values())+[cv])//G*G
        keep=(list(W.asks),W.z,set(W.A))
        if not W.zh: W.zh=[W.z,W.z]; W.y=W.z
        y1=max(W.y,min(W.zh[-2],cv))
        for f in range(W.y,y1):
            cs=sorted({(k,f) for k,b in H.items() if b<=f}-W.A-(set() if ctl=='echomarked' else W.marks))
            if cs or ctl!='echoneed': W.new(f,cls(len(cs)),cs,(t,'e'),'main')
        W.y=y1
        if ans or ctl=='echocount': W.zh.append(max(W.z,cv))
        ms=[(k,f) for k,b in sorted(H.items()) for f in range(b,min(W.z,cv)) if (k,f) not in W.A and (k,f) not in W.marks]; lk={k for k,f in ms if f<W.y and t%3==0}
        if lk:
            m0=min(f for k,f in ms if k in lk)
            for f in range(m0 if ctl=='nogrid' else m0//G*G,min(W.z,cv)): W.new(f,cls(len(lk)),[q for q in ms if q[0] in lk and q[1]==f],(t,'m') if ctl=='latemain' else (t,'s',0),'late',lk)
        for f in range(W.z,cv):
            cells=[(k,f) for k,b in H.items() if b<=f and (k,f) not in W.marks]
            w=cls(sum(b<(f//G+1)*G for b in H.values()))
            if ctl=='nopad': w=max(1,len(cells))
            if ctl=='countfree': w=cls(len(cells))
            W.new(f,w,cells,(t,'m'),'main')
        if tight:
            for f in [g for g in range(W.z,cv) if ({g,g-1} if ctl=='track-tight-two' else {g,g-1,g-2})&W.on]:
                cs=[q for q in W.marks if q[1]==f and (q[0] in H and H[q[0]]<=f or q[0] in orph and q[0] not in W.seen and (ctl=='tight-orphan' or t>=orph[q[0]][1]))]; W.passes.append(dict(f=f,w=cls(len(cs)),ver=None,cells=cs,pad=1))
            W.on=(set() if ctl=='tight-last' else W.on)|(set() if sil else {v})
        W.z=max(W.z,cv); ow=defaultdict(list); done={c for p in W.passes for c in p['cells']}
        for (k,f) in sorted(W.marks):
            dead=max(g for (q,g) in W.marks if q==k)+1<=(v if ctl=='deadbyu' else W.z)
            if k in H and H[k]<=f<min(v,W.z) and (k,f) not in done and (dead or (k,f) in want or ctl=='earlyowed'): ow[f].append((k,f))
        for f,cs in sorted(ow.items()):
            bad['own pass for MINED form']+=any(q[0] in mined for q in cs)
            if ctl=='clearowed': W.new(f,cls(len(cs)),cs,(t,'o'),'owed'); W.A-=set(cs); W.passes.append(dict(f=10**9,w=0,ver=None,cells=cs))
            else: W.passes.append(dict(f=f,w=cls(len(cs)),ver=None,cells=cs))
        kr=W.run(Vr,seed,t,v,vv,files,kill)
        if kr and ctl=='nosave': W.asks,W.z,W.A=keep
        if acc:   # names-level check of the stated leak after accidents
            for a in W.asks:
                if a.get('chk') or not a.get('sent'): continue
                a['chk']=1
                for n in a['names']:
                    o=[Vr.ev[i][0] for i in Vr.occ[n]]; oth=[x for x in o if not(x[0]=='ask' and x[2]==a['sess'])]
                    if not oth: continue
                    bad['rep' if all(x[0]!='form' for x in oth) else 'match']+=1
                    if n[0]=='n' and n[1] in W.pre and a['sess'][0]==t and n[2] in(me[n[1]],me[n[1]]+1): bad['BAD seen spend asked']+=1
                    if true and n[0]=='n' and n[1] in mined and a['sess'][0]==t and n[2] in(me[n[1]],me[n[1]]+1): bad['BAD mined named, true servers']+=1
                    if n[0]=='n' and n[1] in mined and a['sess'][0]==t and n[2] in(me[n[1]],me[n[1]]+1): bad['MINED by '+a['sess'][1]]+=1
                    if n[0]=='d': bad['BAD decoy repeats']+=1
                    elif n[2]>=heal: bad['BAD past healing']+=1
                    elif any(x[0]=='form' for x in oth) and (n[1:] not in other or n[1:] in W.marks): bad['BAD match on own mark']+=1
        mk=W.req; unc={k for k,b in held.items() if k not in mk and (W.open_('late',vv,[k]) or any((k,f) not in W.A and W.rows.get((k,f))!=vv[f] for f in range(b,min(W.z,v))))}
        held={k:b for k,b in held.items() if k not in W.pre and (ctl=='latepick' or k not in unc)}
        # ---- user act; picks draw from 'held', from which the two lines above remove the notes that rule H2 bars and those already seen spent (W.pre)
        if fair: pend=None
        elif pend is None or E.random()<.2:
            pend=None; x=E.random(); mine=[X for X in forms if X.get('own')==W.id and v<=X['e']+2-X.get('up',0) and X['e']<=v and all(k in held for k in X['in'])]
            if x<.2 and mine: X=E.choice(mine); up=not X.get('up') and (v==X['e']+2 or v>X['e'] and E.random()<.5); bad['reproof']+=up; pend=dict(e=X['e']+up,up=up or X.get('up',0),**{'in':X['in']})
            elif x<.7 and held: pend={'in':E.sample(sorted(held),min(len(held),E.choice([1,2])))}
        if pend and (any(k not in held for k in pend['in']) or (pend.get('e') is not None and not pend['e']<=v<=pend['e']+1)): pend=None
        if pend and not kill and 'e' not in pend:   # request: guard, old inputs z >= e, mark; the index is kept
            cells=[(k,v+d) for k in pend['in'] for d in(0,1,2)]; old=min(held[k] for k in pend['in'])<v
            if (ctl=='track-tight-anyu' or v in I.get('us',())) and all(q in I.setdefault('rq',set()) for q in cells if q[1]<S.z) and not(old and S.z<v): Vs.show(('req',t),[],0)
            if (ctl=='noguard' or (not any(q in W.A for q in cells) if ctl=='cellguard' else all(q in (W.marks if ctl=='track-anymark' else W.rq) for q in cells if q[1]<W.z))) and (ctl=='track-tight-anyu' or v in W.us) and not(old and W.z<v):
                Vr.show(('req',t),[],0); W.req|=set(pend['in']); W.rq|=set(cells); I.setdefault('rq',set()).update(cells); pend['e']=v; pend['t']=t+E.choice([0,0,1,2])
                if ctl!='marklate':
                    I['shown']|=set(cells); forms.append(dict(id=len(forms),e=v+1,own=None,ghost=1,**{'in':pend['in']}))
                    for q in ([] if ctl=='nomark' else cells[::2] if ctl=='onemark' else cells): W.marks.add(q); W.__dict__.setdefault('tw',{})[q]=twin.get(q[0],0)
        if pend and not kill and 'e' in pend and pend.get('t',0)<=t:
            u=pend.get('e',v); cells=[(k,u+d) for k in pend['in'] for d in(0,1)]; lo=min(held[k] for k in pend['in']); old=lo<u   # lo is read only against files stalled 3 ticks
            # ideal: old bit, which late asks and passes the inputs stand behind, whether all cells were shown (link pattern)
            lw={x for k in pend['in'] for x in I['late'][k]}; need=[(k,f) for k in pend['in'] for f in range(held[k],u) if (k,f) in I['shown']]
            spent=any(('n',)+c in files[c[1]] for c in need)
            if set(pend['in'])&unc: bad['BAD form awaits an unplanned late note']+=1
            gap=any((k,f) not in I['cov'] and (k,f) not in I['shown'] for k in pend['in'] for f in range(held[k],u)); k2=E.random()<.05   # k2: killed between mark and send
            ln='loan' in ctl and pend.setdefault('ln',E.random()<.3)
            if ln: cells=cells+[(k,u+2) for k in pend['in']]
            go_s=not gap and not k2 and all(c in I['shown'] for c in cells if c[1]<S.z) and not(old and (S.z<u or S.open_('main',vv,None,t,lo,u) or S.open_('late',vv,lw))) and not spent and all(c in I['owed'] and any(p['id']==I['owed'][c] and p['ver']==vv[p['f']] for p in S.passes) for c in need)
            have=all(W.rows.get((k,f))==vv[f] for k in pend['in'] for f in range(held[k],u)) and all(k in H for k in pend['in'])
            go_r=have and (ctl=='noguard' or all(c in W.marks for c in cells if c[1]<W.z)) and (ctl=='needwait' or not(old and (W.z<u or W.open_('main',vv,None,t,lo,u) or W.open_('late',vv,pend['in']))))
            if ctl.startswith('tight-dead'):
                if 'dep' not in pend:
                    dd=[X for X in forms if X['e']<u and all(k in held and held[k]<=X['e'] and k not in pend['in'] for k in X['in'])]; pend['dep']=dd[-1] if dd and E.random()<.5 else 0; bad['deps']+=bool(pend['dep'])
                X=pend['dep']
                if X and X['in'][0] in held:
                    dc=[(X['in'][0],X['e']+d) for d in(0,1)]
                    go_s=go_s and S.z>=X['e']+2 and not S.open_('main',vv,None,t,lo,u) and not any(('n',)+q in files[q[1]] for q in dc)
                    go_r=go_r and all(W.rows.get(q)==vv[q[1]] for q in dc) and (ctl=='tight-dead-nowait' or not W.open_('main',vv,None,t,lo,u))
            if not acc and any(q not in W.marks for q in cells if q[1]<W.z): bad['BAD guard bars a pressed plan']+=1
            if go_s: Vs.show(('form',t,u),[('n',)+c for c in cells],1)
            if go_r:
                if ctl!='nomark':
                    for c in (cells[::2] if ctl=='onemark' else cells): W.marks.add(c); W.__dict__.setdefault('tw',{})[c]=twin.get(c[0],0)
                I['shown']|=set(cells)
                if k2 and ln: forms.append(dict(id=len(forms),e=u+1,own=None,ghost=1,**{'in':pend['in']}))
                if k2: forms.append(dict(id=len(forms),e=u,own=None,ghost=1,**{'in':pend['in']})); pend=None; continue
                Vr.show(('form',t,u),[('n',)+c for c in cells],1)
                if any(k in mined and mined[k]<u and v<=e for k in pend['in']): bad['BAD respend proved']+=1
                if v<=e: forms.append(dict(id=len(forms),e=u,own=W.id,up=pend.get('up',0),**{'in':pend['in']}))
                else: forms.append(dict(id=len(forms),e=u,own=None,**{'in':pend['in']}))
                if ln:
                    lent|=set(pend['in']); forms.append(dict(id=len(forms),e=u+1,own=None,**{'in':pend['in']})); bad['loans']+=1
                    if ctl=='loanlow' and max(held[k] for k in pend['in'])<u:
                        for V in(Vr,Vs): V.show(('form',t,u-1),[('n',k,u-1) for k in pend['in']],1)
                pend=None; bad['forms']+=1
        if W.A&W.marks and not acc: bad['BAD invariant']+=1
        if not acc and Vr.h!=Vs.h and not bad['DIFF']:
            bad['DIFF']=1; d=[(a,b) for a,b in zip(Vr.ev+[(('end',),0)],Vs.ev+[(('end',),0)]) if a!=b][0]; bad['first:'+(d[0][0][0]+'/'+d[1][0][0] if d[0][0]!=d[1][0] else 'names')]=1
    if not acc and Vr.frm&Vr.ask: bad['MATCH']=1
    # fair end: true view, time passes, one honest server; every unspent note gets all rows
    st=[k for k,b in born.items() if k%4 and k not in mined and any(W.rows.get((k,f))!=ver[f] for f in range(b,e))]
    if st: bad['BAD unspent note lacks a row at fair end']+=1
    bad['asks labelled by lent keys']=sum(any(n[0]=='n' and n[1] in lent for n in a['names']) for a in W.asks); bad['spent note still held at end']=sum(k in mined and mined[k]<e-2 for k in held)
    bad['asks']=len(W.asks); bad['passes']=len(W.passes); bad['late']=sum(a['kind']=='late' for a in W.asks)
    return bad
RULES=[('','',0),('','mix!',0),('','mix',0),('tight','',0),('tight','!',0),('track','',0),('track','wipe!',0),('track','roll!',0),('track','clone!',0),('track','mix',0),
       ('track-tight','',1),('track-tight','!',1),('loan','',0),('tight-orphan','!',0),('tight-dead','',0)]
OUTSIDE=[('track-tight','!',0),('tight-fakefin','!',0)]   # stretches off the schedule; two lying servers
CTLS=[(c,'',0) for c in 'nomark onemark marklate noguard cellguard nosave freshpad slotverdict nopad countfree nogrid latemain latepick needwait bycm earlyowed deadbyu clearowed fullword passaudit echoneed echomarked echocount loanlow tight-last tight-nowait tight-dead-nowait track-anymark'.split()]
CTLS+=[(c,'mix!',0) for c in 'nolower refusedmoves noseenmark skipgap track-nogap track-short track-unchecked track-dust track-nopause'.split()]
CTLS+=[('nomark','mix',0),('stickyhit','mix',0),('tight-orphan-late','!',0),('track-tight-two','!',1),('track-tight-anyu','!',1)]
if __name__=='__main__':   # arguments: runs a row, processes
    N=int(sys.argv[1]) if len(sys.argv)>1 else 100
    with Pool(int(sys.argv[2]) if len(sys.argv)>2 else 1) as P:
        for head,rows in(('rules',RULES),('outside the premises of tight reads',OUTSIDE),('one rule deleted',CTLS)):
            print(head)
            for ctl,acc,sched in rows:
                r=P.starmap(play,[(i*7,ctl,acc,sched) for i in range(N)],10); c=Counter(); tot=Counter()
                for b in r:
                    for k,x in b.items(): c[k]+=x>0; tot[k]+=x
                print('%-17s %-6s %-5s'%(ctl or 'lean',acc or 'intact','sched' if sched else ''),'runs of',N,{k:x for k,x in sorted(c.items()) if x and k not in('asks','forms','late','passes') and k[:6]!='first:'},'totals',{k:tot[k] for k in('asks','forms','passes')},flush=True)
