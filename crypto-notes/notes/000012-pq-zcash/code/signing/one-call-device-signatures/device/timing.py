# The length of a nonce search in a faulted run that sends nothing, when rnd repeats. Prints timing.out.
# One bit of a stored weight is flipped from a chosen moment of step 5 on. The host knows the clean message, guesses the trace bits that add the faulted weight, and compares the number of tries.
from rig import *; from reply import *; from faults import *; import random
t,std,ROT,CAP=23,0,{10:0,11:8,12:7},1024
def added(word,k):
  g=[1<<(l+ROT[k])%32 for l in range(32)]; a=b=0
  for l in range(0,32,2):
    if word>>l&1: a^=g[l]
    if (word>>l^word>>l+1)&1: b^=g[l]^g[l+1]
  return a,b
def key_from_end(x):
  """Runs the compression backwards from the state that slots 56 to 59 hold."""
  s=[0]*16; m=struct.unpack('<16I',M0(0)); S=[list(range(16))]
  for _ in range(6): S.append([S[-1][p] for p in P])
  for g,(d1,b1,d2,b2) in enumerate(x):
    for k,v in enumerate((d1^rol(d2,8),b2,b1^rol(b2,7),d2)): s[4*k+(g+k)%4]=v
  for h in range(14,0,-1):
    for g in range(4):
      p=[4*k+(g+k*(1-h%2))%4 for k in range(4)]; a,b,c,d=[s[i] for i in p]; o=2*g+8*(1-h%2); M=2**32
      b=rol(b,7)^c; c=(c-d)%M; d=rol(d,8)^a; a=(a-b-m[S[(h-1)//2][o+1]])%M; b=rol(b,12)^c; c=(c-d)%M; d=rol(d,16)^a; a=(a-b-m[S[(h-1)//2][o]])%M
      for i,v in zip(p,(a,b,c,d)): s[i]=v
  return struct.pack('<8I',*s[:8])
for trial in range(3):
  R=random.Random(trial); x=[R.randbytes(32) for _ in range(4)]; T=Bench(t,std,x,'"-DTRIES(n)=COUNT(n)"','n'); ask,_,ak=kernels.keys(std,x[0],x[1]); (edge,_),=T.at('A.s.edge')
  w,_,chain,_=read(t,std,ak,x[2],T.clean['out'])['msg'][15]; ph=phase(6,0); pc=min(a for a,_ in T.code('by_words') if T.count.get((ph,a))==26*32); known={}; faults=sent=0
  for stage in ([(16+g,12,3,None) for g in range(4)]+[(8+g,11,2,None) for g in range(4)],[(8+g,10,0,(11,2)) for g in range(4)]+[(16+g,10,1,(12,3)) for g in range(4)]):
    st={s:[32,[0]] for s in stage}   # the bits from position l on: candidates
    while todo:=[s for s in stage if st[s][0] or len(st[s][1])>1]:
      J=[]
      for s in todo:
        while st[s][0] and 2*len(st[s][1])<=CAP: st[s][0]-=1; st[s][1]=[c|b<<st[s][0] for c in st[s][1] for b in (0,1)]
        j=R.randrange(64); J.append((j%32,j//32)); J[-1]+=(job(mem(ph,pc,32*s[1]+st[s][0]+1,edge+16*s[0]+8*J[-1][1]+J[-1][0]//8,1<<J[-1][0]%8)),)
      for s,(j,h,_),r in zip(todo,J,T.run([j[2] for j in J])):
        faults+=1; sent+=len(r['out']); a0,b0=added(known[s[0]%4,s[3][1]],s[3][0]) if s[3] else (0,0)
        def fits(c): a,b=added(c,s[1]); v=list(w); v[h]^=(a^a0)<<j; v[2+h]^=(b^b0)<<j; return tries(chain.copy().step(v,0),3)==r['cnt'][15]
        st[s][1]=list(filter(fits,st[s][1]))
    for s in stage: known[s[0]%4,s[2]]=st[s][1][0]
  print('trial',trial,'faults',faults,'bits per fault %.1f'%(512/faults),'bytes sent by the faulted sessions',sent,'key recovered',key_from_end([[known[g,i] for i in range(4)] for g in range(4)])==ask,flush=True); T.close()
