# link.py par.json vec-outer.json out : rows of the link of the five-block hidden-key set; record = key words e, then s, g, mu; public word = w
import sys,os;src=open(os.path.dirname(os.path.abspath(__file__))+'/generator.py').read();vec=sys.argv[2];sys.argv=[0,sys.argv[1],'1',sys.argv[3]];exec(src[:src.index('class R:')])
rq=lambda o,c,t:[op('hv',op('~rd',0,o+8*i,8),t) for i in range(c)];pub=rq(40,4,'e');v=rq(72,22,'link');g,mv,e=es(v[4:14]),es(v[14:]),es(pub);nu=es(struct.unpack('<18Q',bytes.fromhex(json.load(open(vec))[0]['nu'])))
u=[X(a,b) for a,b in zip([y for j in range(5) for y in hc(C(adr(13,0,0,j)),v[:4],[])],fl(g+[ad(*[ad(ck(nu[i+j][0],g[i]),ck(nu[i+j][1],ez(g[i]))) for i in range(5)]) for j in range(5)]))]
v=u+v[14:]+fl([ad(g[j],e[j]) if j<2 else dot([(mv[j-2],e[0]),(mv[j-1],e[1])],g[j]) for j in range(5)]);wd=[C(y) for y in gid]
for i in range(0,38,8):wd=hc(C(adr(14,0,i//8)),wd,v[i:i+8])
for i in range(4):op('pub',i+1,wd[i])
open(sys.argv[3],'w').write('# 1 176\n'+'\n'.join(L)+'\n')
