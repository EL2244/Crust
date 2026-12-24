# replay.py CHAIN : the verdict of ledger.py on every block of a chain file, beside the recorded one. Derive, node queries and seals read as passed
import sys,os,json; os.environ.pop('REAL',0); os.environ.pop('DUMP',0); CH=open(sys.argv[1],'rb'); import config as cfg; cfg.NET.update(json.loads(CH.readline())); NAMES=[b['bd'] for b in cfg.NET['BR']]
import proofs as pf,primitives as pr; L=pf.Lib; L.derive=L.apderive=L.verify=lambda *a:True; L.ns=6; n0=L.noderec; L.noderec=lambda s,x,c:n0(s,x,c,1); pr.OFF.add('vnode.twice')
from ledger import *
must(NAMES==[x.hex() for x in BD] and NET['pid']==PID.hex(),'record'); kat(); [lib(b[1]) for b in BR]; R=[]; kids=collections.Counter(); ST={Z32:Pruned()}; n=collections.Counter()
while x:=CH.read(4): raw=CH.read(num(x)); v=CH.read(CH.read(1)[0]).decode(); R.append((raw,v)); kids[raw[4:36]]+=1
for i,(raw,v) in enumerate(R):
    p=raw[4:36]; S=ST.get(p); kids[p]-=1
    if not S: n['no parent',v]+=1; continue
    S=copy.deepcopy(S) if kids[p] and not v else S
    try: B=S.add(raw); w=''; S.undo() if v else ST.update({B.hd:S})
    except Bad as e: w=str(e)
    n['same' if bool(w)==bool(v) else 'DIFFERS',not w]+=1; print(i,len(raw),w or 'taken','recorded',v or 'taken')
print(dict(n))
