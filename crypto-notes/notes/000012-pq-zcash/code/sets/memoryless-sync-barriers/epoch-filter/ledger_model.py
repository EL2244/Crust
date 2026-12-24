# model check of forward tags: words from records, child proofs (start, root chain), forks, mutants. Ideal hashes and proofs.
import hashlib
def ledger(E,G,lag,up,H,mut=None):
    e=lambda x:x//E; cl=lambda y:(y+1)*E+G-1; ad=lambda y:cl(y)+lag; sid=lambda y:int(y>=up)
    ent=lambda h:((sid(e(h)),e(h)),(sid(e(h)) if mut=='fwd_anchor_word' else sid(e(h)+1),e(h)+1))
    def walk(z,hx,h2,h1,t1,fork):          # reads under X at height hx; records closed after a fork below t1 lack spend 1
        ch=True
        while ch:
            ch=False
            for y in range(e(hx)+1):
                if ad(y)>hx or y+1<=z: continue
                b1,f1=ent(h1); on=not fork
                for s in {'ctx_word':[sid(e(h2))],'free_word':[0,1]}.get(mut,[sid(y)]):
                    u=on and e(h1)==y and b1==(s,y); p=u or (on and e(h1)==y-1 and f1==(s,y))
                    if y<=z+(mut=='free_kind') and not u: z=y+1; ch=True; break
                    if y%2==0 and y<=z+1 and not p: z=y+1; ch=True; break
        return z
    cnt=bad=rho=0
    for b in range(0,E+1,max(1,E//2)):
        for h1 in range(b,H):
            for h2 in range(b,H):
                z=e(b); kids=[]
                for hx in range(h2+1):
                    for s in range(e(h2)+1):
                        kids.append((s,walk(s,hx,h2,h1,h1+1,False)))
                        if mut=='orphan_root': kids.append((s,walk(s,hx,h2,h1,h1+1,True)))
                        if mut=='other_mk': kids.append((s,walk(s,hx,h2,10**6,0,False)))
                while True:                 # slot: any order of imports (nesting = repeated import) and reads
                    z2=walk(max([z]+[c for s,c in kids if s<=z+(mut=='start_plus1') or mut=='no_start']),h2,h2,h1,h1+1,False)
                    if z2==z: break
                    z=z2
                if z+1<e(h2) and mut!='no_pointer_test': continue
                (b1,f1),(b2,f2)=ent(h1),ent(h2); e1,e2=e(h1),e(h2)
                for t2 in range(max(h1,h2)+1,h2+G+1):
                    cnt+=1
                    c=(e1==e2 and f1==f2 and t2<=cl(e2+1)) or (e1+1==e2 and f1==b2 and t2<=cl(e2)) or (e1==e2+1 and b1==f2 and t2<=cl(e1-1))
                    bad+=not c; rho+=(b1==b2 and not c)
    return cnt,bad,rho
tot=0
for p in [(4,2,1,3,28),(4,2,2,3,28),(4,2,2,4,28),(3,1,1,2,24),(3,3,1,3,21),(5,2,3,2,30),(4,4,1,5,28)]:
    r=ledger(*p); tot+=r[0]; print('full rules',p,'(pairs, double spends, equal rho)',r)
print('total',tot)
for m in ['no_start','start_plus1','orphan_root','other_mk','ctx_word','free_word','fwd_anchor_word','free_kind','no_pointer_test']: print('mut',m,ledger(4,2,2,3,28,m)[:2])
# signed base tag: records of one txid (same tau_e) that share no probed point
E,G=4,2; A=[(h,t) for h in range(24) for t in range(h+1,h+G+1)]
print('same txid twice, signed base',sum(a[0]//E==b[0]//E and b[1]>(b[0]//E+2)*E+G-1 for a in A for b in A if a[1]<=b[1]))
# the plan of files that a session reads must cover its range and read no old U file
H=lambda *a:int.from_bytes(hashlib.sha256(repr(a).encode()).digest()[:8],'big')
def plan(a,b,rd):
    o=[]
    for y in range(60):
        if not a<rd(y)<=b: continue
        if y%2: o+=[] if rd(y+1)<=b else [('U',y)]
        else: o.append(('P',y) if rd(y-1)>a or rd(y+4)<=b else ('U',y))
    return o
rd=lambda y:(y+1)*8+6; gaps=0; cold=0
for a in range(0,200):
    for b in range(a,260):
        z=sum(rd(y)<=a for y in range(60))
        for k,y in plan(a,b,rd):
            if y<=z+(k=='P'): z=max(z,y+1)
            cold+=k=='U' and rd(y+4)<=b
        gaps+=z!=sum(rd(y)<=b for y in range(60)) or z+1<b//8
print('Plan: uncovered (a,b)',gaps,'cold U read',cold)
# filter hits under floods, forged records and withheld status. By the rules, a note that hits waits.
# A wallet that instead fetched a second file on a hit would show the server each session counted here.
def hits(notes,spent,nm,F,l): return [x for x in notes if x not in spent and H(nm,x)>>(64-l) in F]
c,n=12,256
for name,M,forge,hide in [('crowd',8,0,0),('flood',4096,0,0),('forged record',8,1,0),('status withheld',8,0,1)]:
    d=w=0
    for k in range(200):
        notes=[('o',M,k,i) for i in range(M)]; ent=[('e',k,i) for i in range(n-1)]+[notes[0]]
        if forge: ent[0]=notes[1]
        un=hits(notes,set() if hide else {notes[0]},k,{H(k,x)>>(56-c) for x in ent},8+c); d+=bool(un); w+=len(un)
    print('wallet',name,'(sessions of 200 with a filter hit, notes waiting)',(d,w))
# schedule at full parameters, and anchors (grid 8) around an epoch seam
E,G,fin=4096,64,128; cl=lambda y:(y+1)*E+G-1; ad=lambda y:(y+1)*E+1535; rd=lambda y:(y+1)*E+3072
assert all(cl(y)+fin<=ad(y) and ad(y)+fin<=rd(y)<=(y+2)*E for y in range(9))
V=[(h,t) for h in range(2*E-96,2*E+96,8) for t in range(h+11,h+65)]
bad=n=0
for (h1,t1) in V:
    assert t1<=cl(h1//E)
    for (h2,t2) in V:
        if t2<t1: continue
        e1,e2=h1//E,h2//E; n+=1
        bad+=not((e1==e2 and t2<=cl(e2+1)) or (e1+1==e2 and t2<=cl(e2)) or (e1==e2+1 and t2<=cl(e1-1)))
print('grid around a seam: pairs',n,'unprobed',bad)
