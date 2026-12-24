import sys; from summary import *
# show.py [NAME..] levels|wake|trace|calls|rule..: a short text summary of results/NAME (0: too few samples; calls: TAG=calls run.sh .. trace adapters)
for cpu in [a for a in sys.argv[1:] if os.path.isdir(f'{HERE}/results/{a}')] or ('ice-lake','cascade-lake'):
    print('=====',cpu)
    if 'levels' in sys.argv:
        d=pooled(cpu,'levels',('stream','share','t_us'),('clock','rate'))
        for s,sh in sorted({k[:2] for k in d}):
            g=lambda t,c:d.get((s,sh,t),{c:(0,)})[c][0]
            ss=g(2500,'rate'); T=[t for t in range(0,3000,25) if g(t,'rate')>=.9*ss]; low=[t for t in range(0,6000,25) if 0<g(t,'clock')<.97]
            print(s,sh,'clock %.3f rate %.2f start %.2f full-rate at %s low %s..%s'%(g(2500,'clock'),ss,g(0,'rate')/ss if ss else 0,T[:1],low[:1],low[-1:]), 'seq',[round(g(t,'clock'),2) for t in (50,100,200,300,500,800,1200,3100,3400,3600,3700,3800,4200)])
    if 'wake' in sys.argv:
        d=pooled(cpu,'wake',('experiment','burst','us'),('q1','median','q3','share_over_20000'))
        for e,b in sorted({k[:2] for k in d}):
            print(e,b,' '.join('%g:%.0f/%.2f'%(k[2],v['median'][0]/1e3,v['share_over_20000'][0]) for k,v in sorted(d.items()) if k[:2]==(e,b)), 'n',min(v['n'] for k,v in d.items() if k[:2]==(e,b)))
    for nm in ('trace','calls'):
      if nm in sys.argv:
        d=weighted(cpu,nm,('action','kept_awake','t_us'),'share_low'); m=pooled(cpu,nm,('action','kept_awake','t_us'),('clock',),3)
        S=collections.defaultdict(list)
        for _,s in read(cpu,nm):
            for x in s:
              if float(x[2])>2: S[(x[0],float(x[1]))].append([float(y) for y in x[2:]])
        for a,w in sorted(S):
            low=[k[2] for k,v in sorted(d.items()) if k[:2]==(a,w) and v[0]>.5]; mx=max([v[0] for k,v in d.items() if k[:2]==(a,w) and v[1]>20] or [0]); mn=min([v['clock'][0] for k,v in m.items() if k[:2]==(a,w)] or [0])
            x=S[(a,w)]; print(a,int(w),'n',int(sum(y[0] for y in x)),'call %.1fk'%(st.median(y[2] for y in x)/1e3),'lost med %.0fk mean %.0fk'%(st.median(y[4] for y in x)/1e3,st.median(y[5] for y in x)/1e3),'low',low[:1],low[-1:],'max share %.2f min clock %.3f'%(mx,mn))
    for r in ('rule5','fine5','deep5','rule4','deep4','dirty'):
      if 'rule' in sys.argv:
        a=weighted(cpu,r,('mixture',),'share_stepped'); f=weighted(cpu,r,('mixture',),'share_stepped_fast','n_fast'); c=pooled(cpu,r,('mixture',),('cycles_per_loop_q1',))
        for k in a: print(k[0],'| %.1f %.2f %.2f n%d'%(c[k]['cycles_per_loop_q1'][0] if k in c else 0,a[k][0] or 0,f[k][0] or 0,a[k][1]))
