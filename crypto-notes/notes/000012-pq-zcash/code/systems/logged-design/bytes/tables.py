# tables.py: bytes kept a payment, by stage, block size, merger size, fill, cuts and memos. Block header left out.
# Rows: Q is the first stage and N the second (capacity 256 epochs unless named); W is a variant that checks a signature inside the group proof.
# The recursive rows take that design's two block proofs, of 107,480 and 59,840 bytes, and 352 bytes a payment.
# 'direct on the rest' is always the baseline of N, also on W lines; W's own direct figures are lower (row 'W direct').
import os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../../../shared/logged-design')
from block_bytes import *
FB=[(16,31990),(32,31500),(64,30750),(80,31080),(128,31270),(256,33420),(512,34720),(912,35040),(1024,35900)]   # inputs: the flat design's smaller block proof, bytes by slots, at 1,769 calls an item
fb=lambda n:n//1024*35900+(next(b for a,b in FB if a>=n%1024) if n%1024 else 0)
r=np.array(Y)-X@co; print('seal fit: points',len(r),'rms %.0f max %.0f'%(r.std(),abs(r).max()))
NS=(1,2,5,16,75,300,910,4096); print('node log',round(N4,1),round(N1,1),'bundle of 2, 3, 4, 8, 16 actions',[round(form(n)) for n in(2,3,4,8,16)]); R={}
for k in('Q','N','W','Q128','N128','Q512','N512'):
    s=S[k]; R[k+' direct']=(s['f'],lambda n,s=s:direct(n,s))
    if not s['q']:
        for mu in('all',128,16,-16,4,'solo')[:6 if len(k)<2 else 1]: R[k+' %s'%mu]=(s['f'],lambda n,s=s,mu=mu:merged(n,s,mu))
        if len(k)<2: R[k+' all four']=(s['f'],lambda n,s=s:merged(n,s,'all','four'))
R['flat approval, seal']=(814,lambda n:direct(n,S['N'])); R['flat approval, small']=(814,lambda n:min(fb(n),direct(n,S['N']))); R['flat signed, small']=(637,lambda n:min(fb(n)-400*ceil(n/1024),direct(n,S['W'])))
for nm,b in(('recursive 128 KB',107480),('recursive 81 KB',59840)): R[nm]=(352,lambda n,b=b:b*ceil(n/500))
print('rows: direct, or groups a merger (all; 128, 16, 4; -16 one level only; solo own roots a node); payments a block',NS)
for k,(f,fn) in R.items(): print('%-22s'%k,*['%6d'%round(f+fn(n)/n) for n in NS],'| vary 3.75, 75, 910',*[round(vary(f,fn,n)) for n in(3.75,75,910)],'| memos at 910',round(vary(f+1702,fn,910)),'| hold 2, 4 MB at memos of 0, 56, 1222, 1702 B',[hold(f+m,fn,c) for c in(2e6,4e6) for m in(0,56,1222,1702)],flush=True)
print('recursive at 500',[round(352+b/500) for b in(107480,59840)])
for mu in('all',128,16,4,'solo'): print('merged loses to direct: first loss, last win',mu,[n for n in range(1,4096) if merged(n,S['N'],mu)>direct(n,S['N'])][:1],[n for n in range(1,1171) if merged(n,S['N'],mu)<=direct(n,S['N'])][-1:])
print('one-slot top shorter than four-slot: last size below 1700, bytes saved by size',[n for n in range(2,1700) if merged(n,S['N'],'all','one')<merged(n,S['N'],'all','four')][-1],[(n,round(merged(n,S['N'],'all','four')-merged(n,S['N'],'all','one'))) for n in(2,5,16,75,150,300,500,700,910)])
for n in NS: print('parts',n,'Q',round(direct(n,S['Q'])),'N',round(direct(n,S['N'])),[(mu,t,p,[round(x) for x in merged(n,S['N'],mu,t,p,-1)[1:]]) for mu in('all',16) for t in('four','one') for p in(0,1)],tree(n,'all')[1:],len(tree(n,'all')[0]))
for n in(910,75):
  for k in'NW':
    s=S[k];o=[]
    for mu in(4096,128,16):
      for p in(.9,.5,.125,.1):
        L=round(n*p);t=8;x=n;h=0
        while x>1: q=ceil(x/4) if x%4!=1 else x//4;h+=1;lv=1-(1-p)**min(4**h,n);lc=1-(1-p)**(4**(h-1)); t+=q*lv*N4+51*x*(lv-lc)+513*(ceil(n/mu)*(1-(1-p)**mu) if 4**h<2*mu+1 and mu<n else 1);x=ceil(x/4)
        o.append(round(s['f']+(t+min(merged(L,s,'all','four',part=2),413.4+merged(L,s,'all','one',part=2)))/L))
    print('live .9 .5 .125 .1; all, 128, 16',n,k,o,'direct on the rest',[round(847+direct(round(n*p),S['N'])/round(n*p)) for p in(.9,.5,.125,.1)])
for n in(910,75): print('third input: Q direct, N direct, all, 16 payments, 16 groups, 4 groups a merger',n,[round(form(3)-847+(f(2*n)-g(n))/n) for f,g in((R['Q direct'][1],)*2,(R['N direct'][1],)*2,(R['N all'][1],)*2,(lambda x:merged(x,S['N'],32),R['N 16'][1]),(lambda x:merged(x,S['N'],16),R['N 16'][1]),(R['N 4'][1],)*2)])
for m in(1,4,16,64,75,256,910): print('hand-off KB a payment, four top; one top; W',m,[round((b/m+hb+f+10+merged(m,S['N'],'all',t,part=1)/m)/1e3,2) for b,hb,f,t in((231891,310,847,'four'),(108915,310,847,'one'),(231891,10934,667,'four'))])
for g in(64,75,910): print('unpaid cover MB: 64 seals, g+256 nodes on own roots, 4 MB cap',g,round(min(sum(lst((g+i)//64,S['N']) for i in range(64))+(g+256)*(N4+513+102),4e6-847*g)/1e6,2))
Y=365.25*86400/75
for k in('Q direct','N all','N 128','N 16','N 4','W 128','flat approval, small'): f,fn=R[k]; print('year GB bare, memos hashed (+57), 1222, 1702; at 910, 75',k,[round((vary(f+m,fn,n))*n*Y/1e9) for n in(910,75) for m in(0,57,1222,1702)])
print('log: a four-slot proof',round(N4,1),'= header 20 + nonces; its eight roots with their depth',8*64+1,'; a cut slot: kind 1, weight 2, label 32, value 16 =',1+2+32+16,'; a head: key, ports, column root, nonce',32+2*64+64+64+4,'or more')
two=lambda f:form(3)+f(2*910)/910; three=lambda f:form(5,Rs=3)+f(3*910)/910
print('shared accounts at 910, Q direct, N all, N 4: two signers',[round(two(R[k][1])) for k in('Q direct','N all','N 4')],'a third adds',[round(three(R[k][1])-two(R[k][1])) for k in('Q direct','N all','N 4')])
n=hold(847+1702,R['Q direct'][1],4e6); print('4 MB with the largest memos:',n,'payments, block proofs',round(R['Q direct'][1](n)/1e3),'kB,',round(n/75,1),'payments a second')
print('light wallet at 910, N all and N 4: repeat (56 bytes of memo), and mean with one first contact (1,632 more) in five',[(round(847+56+R[k][1](910)/910),round(847+56+1632/5+R[k][1](910)/910)) for k in('N all','N 4')])
print('groups under one top (rule 6):',max(n for n in range(1000,2049) if len(tree(n,'all')[0])==1),'; a payment with its own block proof over its bundle alone, with and without the memo, first and second stage:',[round((847+m+R[k][1](1))/(847+m)) for k in('Q direct','N all') for m in(1702,0)])
