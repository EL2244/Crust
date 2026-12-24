# Draws the bands of the seven circuits and the ranks at which each travels (ranks.svg)
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
plt.rcParams.update({'svg.fonttype':'none','font.family':'sans-serif','font.size':10})
B=[('seal',20,20,(20,20),'block'),('walk',7,19,(7,16),'other lists'),('gather',6,18,(6,6),'2 to 4 narrow bundles'),('finish',1,13,(5,13),'one bundle'),('join',1,12,None,''),('sign',0,0,None,''),('pay',0,0,None,'')]
f,a=plt.subplots(figsize=(8.6,3.1))
for i,(n,lo,hi,t,s) in enumerate(B[::-1]):
    a.barh(i,hi-lo+.9,left=lo-.45,height=.62,color='#c9d3dc')
    if t:
        a.barh(i,t[1]-t[0]+.9,left=t[0]-.45,height=.62,color='#0072B2')
        if t[1]>t[0]: a.text((t[0]+t[1])/2,i,s,ha='center',va='center',color='w')
        else: a.text(t[0]-.7,i,s,ha='right',va='center',color='#0072B2')
a.text(18,5,"miner's",ha='center',va='center',color='#333')
a.set_yticks(range(7)); a.set_yticklabels([b[0] for b in B[::-1]]); a.set_xticks(range(21)); a.set_xlim(-.7,20.7); a.set_xlabel('rank'); a.set_ylabel('circuit')
t=a.secondary_xaxis('top'); t.set_xticks(range(5,17)); t.set_xticklabels(['1','4','8','16','32','64','128','256','512','1,024','1,800','3,600'],fontsize=8); t.set_xlabel('most narrow bundles in a stamp of this rank',fontsize=9)
a.set_title('Ranks each circuit may take (gray) and ranks at which it travels (blue)',loc='left',fontweight='bold',fontsize=11,pad=10)
for s in ('right',): a.spines[s].set_visible(False)
f.tight_layout(); f.savefig('ranks.svg',metadata={'Date':None,'Creator':None})
