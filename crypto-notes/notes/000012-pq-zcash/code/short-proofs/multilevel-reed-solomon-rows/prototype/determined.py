# determined.py OPS : are the auxiliary words of the commitment's verifier fixed by the circuit's rows? OPS is the list of steps that the
# program writes. Given are the proof, the statement, unused hash inputs, and the bits, tags and selectors of Merkle paths, which the planted
# faults test. A row fixes its unknown words if they stand in one term with independent coefficients. Controls drop one kind of row.
import sys
from collections import defaultdict
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1;a<<=1
        if a>>64: a^=1<<64|0x1b
    return r
def independent(vs):  # over GF(2^64), by fraction-free elimination
    vs=[list(v) for v in vs]
    for i,v in enumerate(vs):
        p=next((j for j in range(3) if v[j]),None)
        if p is None: return False
        for w in vs[i+1:]:
            if w[p]: w[:]=[mul(x,v[p])^mul(y,w[p]) for x,y in zip(w,v)]
    return True
T,LF,CUR,OUT,ALU,AUX=0,1,14,18,22,27
given={0x7fffffff};rows=[];calls=[];words=[];read=0;last=None;start=None
for l in open(sys.argv[1]):
    a=l.split()
    if last is not None and last&63>LF and not(a[0]=='lin' and ' %x:'%last in l): given.add(last)
    last=None
    if a[0]=='read': read=1
    elif a[0] in('set','new'):
        k=int(a[1],16)
        if read or a[0]=='new' and not calls: given.add(k)
        elif a[0]=='set': last=k
        else: words.append(k)
        read=0
    elif a[0]=='call': calls.append(int(a[1],16))
    else:
        if a[1]=='norm' and start is None: start=len(words)-3  # the commitment's first word
        rows.append((a[0],a[1],[{int(t.split(':')[0],16):[int(x,16) for x in t.split(':')[1].split(',')] for t in f.split()} for f in l.split(';')[1:]]))
nodes={w&~63 for _,n,F in rows if n=='cur' for w in F[0] if CUR<=w&63<OUT}
given|={b|i for b in nodes for i in(T,LF)}|{w for _,n,F in rows if n=='bit' and all(w&63>=AUX for w in F[0]) for w in F[0]}
given|=set(words[:start])
def free(drop):
    R=[r for r in rows if r[1]!=drop];known=set(given);by=defaultdict(list);todo=list(range(len(R)))
    for i,r in enumerate(R):
        for f in r[2]:
            for w in f: by[w].append(i)
    def learn(ws):
        for w in ws:
            if w not in known:
                known.add(w);todo.extend(by[w]);gates(w&~63)
    def gates(b):
        if b in called and all(b|i in known for i in range(CUR)): learn(b|i for i in range(OUT if b in nodes else CUR,ALU))
        if b|ALU in known and b|ALU+1 in known: learn(b|i for i in range(ALU+2,AUX))
    called=set(calls)
    for b in calls: gates(b)
    while todo:
        kind,name,F=R[todo.pop()];n=[i for i,f in enumerate(F) if not known.issuperset(f)]
        if len(n)==1 and (n[0]==2*(kind=='mul') or name in('inv','norm')):
            u=[w for w in F[n[0]] if w not in known]
            if independent(F[n[0]][w] for w in u): learn(u)
    return sum(w not in known for w in words[start:])
print('auxiliary words',len(words)-start,'free',free(None),'| free without',*('%s %d'%(x,free(x)) for x in 'norm inv conj bar gam stratum'.split()))
