# Checks the byte model of lookup_cost.py against the checked pass of sets/pruned-epoch-nonspend/reads, on the table shapes of one day's reads at ten payments a second.
import atexit,os,shutil,subprocess,sys,tempfile
sys.dont_write_bytecode=True
import lookup_cost as c
from light_wallet_reads import *
here=os.path.dirname(os.path.abspath(__file__)); src=here+'/../../sets/pruned-epoch-nonspend/reads'; tmp=tempfile.mkdtemp(); atexit.register(shutil.rmtree,tmp); exe=tmp+'/wire_test'
# the coding's work buffer is sized for entries of 25,600 bytes, and the model allows 32,768
coding=open(src+'/checked_coding.h').read(); assert coding.count('63 * 800')==1
open(tmp+'/checked_coding.h','w').write(coding.replace('63 * 800','63 * 1024'))
subprocess.run(['clang','-O3','-w','-march=native','-I'+tmp,'-I'+src,here+'/wire_test.c','-o',exe,'-lcrypto','-lm','-lpthread'],check=True)
r=10; n=r*76800
lookups('recursive',r,n,(128,2,4)); lookups('recursive',r,n,(64,0,2)); gaps('recursive',r)
NAME={'kv':'openings','look':'names','get':'rows','file':'gaps'}
print('read, asked | entries x bytes, blocks, passes | up, reply, mask, clear | sent | model | accepted, damaged accepted')
for (k,N,L,q,_),(by,_,_,s) in c.USED.items():
    assert s['chunks']==1
    up,re,ma,cl,ok,bad=map(int,subprocess.run([exe]+[str(s[x]) for x in('entries','used','entry','path','needs','passes')],capture_output=True,text=True,check=True).stdout.split())
    if k=='file': by-=8*min(runs(N,L,a)[0] for a in(1,2,3,4) if by>8*runs(N,L,a)[0] and table(f3(runs(N,L,a)[0]),*[runs(N,L,a)[1]]*2,s['needs'],s['passes'])[3]==s)   # the router of runs is a plain download
    t=up+re+ma+cl
    print(f"{NAME[k]}, {q} | {s['entries']} x {s['entry']}, {s['blocks']}, {s['passes']} | {up}, {re}, {ma}, {cl} | {t} | {by:.0f} | {ok}/{s['passes']}, {bad}/{s['passes']}",flush=True)
# every shape that light_wallet_reads.py uses, at every load, lies in the range of Lemma 10 of the page on pruned epochs
import io,contextlib,runpy
with contextlib.redirect_stdout(io.StringIO()): runpy.run_path(here+'/light_wallet_reads.py',run_name='__main__')
S=[x[3] for x in c.USED.values()]
print('shapes',len(S),'| entries from',min(s['entries'] for s in S),'to',max(s['entries'] for s in S),'(2^15 = 32768, 2^18.3 = %d) | blocks up to'%2**18.3,max(s['blocks'] for s in S),'| needs a pass up to',max(s['needs'] for s in S))
