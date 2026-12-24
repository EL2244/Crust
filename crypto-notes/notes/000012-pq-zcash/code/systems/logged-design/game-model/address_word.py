# address_word.py > address_word.out: the script of privacy_marks.py on 3,000 settings, as it is and with the word sa deleted from the digest dg in Real and in the simulator.
# Counts settings by the payee's marks (dk open: View gives the viewing keys, which addresses share; sa open: Show gives the address string), by whether Pak or Tell gives pk, and by whether the views of Real and Ideal differ.
import os,sys,collections,multiprocessing as mp
import privacy_marks as M,ledger,device
full=device.kK
def cut(par,K1,ct,ek,pk,lb,sa): return full(par,K1,ct,ek,pk,lb,0)
def use(f):
    for m in list(sys.modules.values()):
        if getattr(m,'kK',None) in (full,cut): m.kK=f
def one(a):
    use((full,cut)[a[0]]); ledger.w.cnt=collections.Counter(); s=M.play(a[1]); x=next(iter(M._L.values()))[a[1]]; b=[x>>j&1 for j in range(M.NB)]
    return b[4],b[8],int(b[9] or b[15]),int(bool(s.win))
if __name__=='__main__':
    for d in (0,1):
        with mp.Pool(int(os.environ.get('PROCS',2))) as p: c=collections.Counter(p.map(one,[(d,i) for i in range(3000)],20))
        print(('dg reads sa','dg does not read sa')[d])
        for k in sorted(c): print('  dk %s, sa %s, pk %s: %d %s'%(*(('closed','open')[y] for y in k[:2]),('untold','told')[k[2]],c[k],('alike','differ')[k[3]]))
