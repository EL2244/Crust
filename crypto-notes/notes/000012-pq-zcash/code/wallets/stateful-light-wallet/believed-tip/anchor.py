# What a true anchor fixes, on a toy (E=8, lag=3, dI=4, dH=8; binary files in place of 4-ary ones), and ties of memos to blocks.
import hashlib, random
def H(*x): return hashlib.blake2s(repr(x).encode()).digest()
Z=b'\0'*32; E,lag,dI,dH=8,3,4,8
def tree(tag,d,l):
    if not l: return Z
    if d==0: return l[0]
    m=1<<(d-1); return H(tag,tree(tag,d-1,l[:m]),tree(tag,d-1,l[m:]))
def path(tag,d,l,i):
    if d==0: return []
    m=1<<(d-1)
    return path(tag,d-1,l[:m],i)+[(0,tree(tag,d-1,l[m:]))] if i<m else path(tag,d-1,l[m:],i-m)+[(1,tree(tag,d-1,l[:m]))]
def climb(tag,v,p):
    for b,s in p: v=H(tag,s,v) if b else H(tag,v,s)
    return v
X=lambda l:max(l-1-lag,0)//E
if __name__=='__main__':
  R=random.Random(3); c={}
  def rec(k,v): c.setdefault(k,[0,0]); c[k][0]+=bool(v); c[k][1]+=1
  for it in range(40):
      blocks=[];T={};anch=[H('a',0,Z,Z,Z)];notes=[];spent={}
      nf=lambda n,e:H('nf',n,e)
      for h in range(70):
          y=h//E; lv=[]
          if R.random()<.8:
              for _ in range(R.randrange(1,4)):
                  n=R.getrandbits(64); e=R.choice([e for e in (y-1,y) if 0<=e<=X(h)] or [X(h)]); p=(H('cm',n),H('psi',n)); lv.append(p[0]); T.setdefault(y,set()).add(p[y-e]); notes.append((n,h,len(lv)-1))
              for (n,hh,i) in notes:
                  if n not in spent and hh<h-1 and R.random()<.05 and len(lv)<15:
                      e=R.choice([e for e in range(0,X(h)+1) if h<=(e+2)*E-1]); lv.append(nf(n,e)); T.setdefault(y,set()).add(nf(n,y)); spent[n]=h
          blocks.append(lv); l=h+1; x=X(l)
          roots=[tree('n',dI,b) for b in blocks]; rt=tree('n',dH,roots); hist=Z
          for f in range(x): hist=H('rec',hist,f,tree('q',8,sorted(T.get(f,()))))
          Rx=lambda i:tree('s',4,[a for j,a in enumerate(anch) if X(j)==i])
          anch.append(H('a',x,rt,hist,H('s',Rx(x-1),Rx(x))))
          if h==40: old={n:path('n',dH,roots,hh) for n,hh,i in notes}; a=h+1
      rec('anchors distinct (length fixed, empty blocks in)',len(set(anch))==len(anch))
      rec('control: rt alone fixes length',len({tree('n',dH,roots[:k]) for k in range(1,71)})==70)
      pa=path('n',dH,roots,a); anc=[roots[a]]
      for st in pa: anc.append(climb('n',anc[-1],[st]))
      for n,hh,i in notes:
          lo=path('n',dI,blocks[hh],i)
          if n in old:
              k=(hh^a).bit_length()-1; up=old[n][:k]+[(0,anc[k])]+pa[k+1:]
              rec('one path at the old length renews every old path',climb('n',H('cm',n),lo+up)==rt)
              rec('control: old path unchanged',climb('n',H('cm',n),lo+old[n])==rt)
          closed=any(nf(n,f) in T.get(f,()) for f in range(hh//E,x))
          two=any(nf(n,h//E) in blocks[h] or nf(n,h//E-1) in blocks[h] for h in range(x*E,70))
          one=any(nf(n,h//E) in blocks[h] for h in range(x*E,70))
          rec('spent iff closed row or leaf nf_y, nf_(y-1)',(closed or two)==(n in spent))
          rec('control: closed rows only',closed==(n in spent)); rec('control: nf_y only',(closed or one)==(n in spent))
  # forks and the read cursor; off-chain memo with and without a tie (in this toy a leaf that hashes note and memo)
  for _ in range(200):
      def blk(h,memo): cm=H('cm',h); return [cm,H('tx',cm,memo)],memo
      ch=[blk(h,b'm') for h in range(20)]; ch[7]=blk(7,b'')     # 7: blank memo mined, entry served off chain
      roots=[tree('n',1,b[0]) for b in ch]; rt=tree('n',5,roots)
      op=lambda h,i,v:climb('n',v,path('n',1,ch[h][0],i)+path('n',5,roots,h))==rt
      rec('off-chain entry credited | path only',op(7,0,H('cm',7))); rec('off-chain entry credited | with a tie',op(7,1,H('tx',H('cm',7),b'm'))); rec('true entry credited',op(3,1,H('tx',H('cm',3),b'm')))
      q=R.randrange(8,19); old=roots[:]; lo=path('n',1,ch[q][0],0); ch[q:]=[blk(100+h,b'm') for h in range(q,22)]; roots=[tree('n',1,b[0]) for b in ch]; rt=tree('n',5,roots)
      rec('forked-out credit still shows',climb('n',H('cm',q),lo+path('n',5,roots,q))==rt)
      cur=min(h for h in range(20) if old[h]!=roots[h]); rec('cursor back at the fork',cur==q)
  for k,v in c.items(): print(k,v[0],'of',v[1])
