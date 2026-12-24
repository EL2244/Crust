# run.py MODULE FROM TO [option=value | rule ...]: plays seeds FROM..TO-1 of a game; a rule name deletes that rule. Prints wins (events or mismatches) and counters.
import ast,os,sys,collections,multiprocessing as mp,importlib
M=importlib.import_module(sys.argv[1]); a,b=int(sys.argv[2]),int(sys.argv[3]); import ledger
for x in sys.argv[4:]:
    if '=' in x: ledger.OPT[x.split('=')[0]]=ast.literal_eval(x.split('=')[1])
    else: ledger.OFF.add(x)
def one(r):
    ledger.w.cnt=collections.Counter({'runs':0}); o=[]
    for sd in range(*r):
        s=M.play(sd); ledger.w.cnt['runs']+=1
        if s.win: o.append((sd,sorted(s.win),getattr(s,'why','')))
    return o,ledger.w.cnt
if __name__=='__main__':
    st=max(1,(b-a)//20)
    with mp.Pool(int(os.environ.get('PROCS',2))) as p: R=p.map(one,[(i,min(i+st,b)) for i in range(a,b,st)],1)
    c=collections.Counter(); W=[]
    for o,k in R: c+=k; W+=o
    print(*sys.argv[1:],'| wins',len(W),dict(sorted(collections.Counter(v for x in W for v in x[1]).items()))); print(dict(sorted(c.items())))
