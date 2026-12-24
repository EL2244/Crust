# sizes.py: one line a job: kB by tower_count.py (bytes only: leading terms in place of the sums), or modelled calls
import re,io,contextlib
import tower_count as tc
tc.Lam=lambda n,k,A,r,N,pb,lo,tgt:(tc.J(n,A,k)+.02 if lo==0 else -999);tc.LB=lambda n,A,d,v:(float(tc.lb(n,A,d,v)),'f');tc.GV=lambda *a:0
R={}
with open('towers.txt') as f:
    for ln in f:
        m=re.match(r'W 2\^([\d.]+) (.*?)T ([\d.]+): (\d+) (\w+), .*? s: (.*)',ln)
        if not m: continue
        tag=re.sub(r'(QN|EPS|WD|FN|TF|PR)=\S+ ','',m[2]);ty=''.join(re.findall(r'([A-Za-z]\d?)\(',m[6]))
        if m[5]=='calls': x=m[4]
        else:
            with contextlib.redirect_stdout(io.StringIO()): b,t,w=tc.run(float(m[1]),m[6],int(' mask=1' in ' '+tag),80*('salt=80' in tag),0)
            x='%.1f'%(b/1e3)+('!' if w<131.995 else '')+('+' if t>float(m[3])*1.005 else '')
        R.setdefault((float(m[1]),tag),[]).append(f'{m[3]}:{x}{ty}')
for k in sorted(R,key=lambda k:('circ' in k[1],k)): print(k[0],k[1],'|',' '.join(R[k]))
