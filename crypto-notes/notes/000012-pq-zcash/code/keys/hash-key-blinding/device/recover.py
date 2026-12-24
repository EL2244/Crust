# Recovers the secret from replies whose masks repeat or are degenerate. Only bytes that left the device are read.
import struct,build as b
from prove import U
class Format:
  def __init__(s,name):
    s.name=name; s.fmt,prog,s.sh,s.cid=b.tables.select(name); s.V=s.fmt.V; s.P=b.prove.VB.load(prog); d,t,w,m,rho,_,_=s.sh
    s.H=t+1; s.K0=s.H+m; lr=s.V.lg(w); s.front=64+16*(s.K0+rho-1+56+2*lr+s.K0)+4*(33+lr); s.shake=name[:5]=='shake'; s.col=128 if s.shake else 16*(w+1); s.step=s.col+32*(7 if s.shake else d)
    s.val,_,s.unval=b.tables.bases(name)
  def openings(s,reply): return [reply[i:i+s.step] for i in range(s.front,len(reply)-s.step+1,s.step)]
  def row(s,o,i): return s.fmt.val(o[i//4*64+i%4:][:64:4]) if s.shake else s.V.fb(o[16*i:16*i+16])
  def places(s,msg,aux,reply):
    """The opened points, from the chain of the reply."""
    d,t,w,m,rho,gq,gx=s.sh; v,psi=aux[64:96],aux[96:128]; T=s.fmt(s.cid,msg+v+reply[:32]+psi); T.st=reply[32:64]; T.n=s.shake+t//2; at=64; blk=128 if s.shake else 64
    for n in [s.K0+rho-1]+[2]*23+[1]*7+[2]*s.V.lg(w)+[3,s.K0]:
      x=reply[at:at+16*n]; c,=U(reply[at+16*n:at+16*n+4]); at+=16*n+4
      for i in range(0,len(x),blk):
        k=c*(i+blk>=len(x))
        if s.shake: T.O=b.prove.VK.K_(T.st,x[i:i+blk],1,T.n,k); T.n+=1
        else: T.n+=1; T.O=b.prove.VB.HH(1,T.n,k,T.st,x[i:i+blk])
        T.st=T.O[:32]
    p=T.places(); return [(j<<d)+struct.unpack('<H',p[2*j:2*j+2])[0]%(1<<d) for j in range(t)]
  def top(s,msg,o,x):   # the node above an opening, in the SHAKE128 format
    K=b.prove.VK.K_; h=K(msg,o[:128],2,0,x)[:32]
    for l in(0,2): g=[h]+[o[128+48*l+32*i:][:32] for i in range(3)]; h=K(b'',b''.join(g[i^x>>l&3] for i in range(4)),3,l//2+1,x>>l+2)[:32]
    return h
  def locate(s,msg,aux,reply,clean):
    """The points that a faulty reply opens. In the SHAKE128 format they are found by hashing up to the tree of a clean reply; None marks a column that does not fit."""
    if len(reply)<s.front+s.step: return []
    if not s.shake: return s.places(msg,aux,reply)
    tops=set()
    for x,o in zip(s.places(msg,aux,clean),s.openings(clean)): tops|={s.top(msg,o,x),o[-32:]}
    return [next((x for x in range(32*j,32*j+32) if s.top(msg,o,x) in tops),None) for j,o in enumerate(s.openings(reply))]
  def solve(s,points,free,known,bits):
    """points: x -> value of one row. free: sets of coefficients that share one unknown element. known: coefficient -> element.
    bits: (coefficient, bit of its symbol) that are unknown. Returns coefficient -> these bits, if they are determined."""
    V=s.V; cs=sorted({c for c,_ in bits}); E=[]
    for x,y in points.items():
      N=V.Nall(x,s.K0)
      for c,k in known.items(): y^=V.mul(N[c],k)
      E.append([V.dot([1]*len(f),[N[c] for c in f]) for f in free]+[N[c] for c in cs]+[y])
    for i in range(len(free)):   # eliminate the free elements
      p=next((e for e in E if e[i]),None)
      if p: E.remove(p); q=V.inv(p[i]); p=[V.mul(q,a) for a in p]; E=[[a^V.mul(e[i],c) for a,c in zip(e,p)] if e[i] else e for e in E]
    if 128*len(E)<len(bits): return None
    pack=lambda l:sum(V.ti(a)<<128*i for i,a in enumerate(l)); f,rank=V.solver([pack(V.mul(e[len(free)+cs.index(c)],V.fi(s.val[k])) for e in E) for c,k in bits])
    z=f(pack(e[-1] for e in E)) if rank==len(bits) else None
    if z is None: return None
    o=dict.fromkeys(cs,0)
    for i,(c,k) in enumerate(bits): o[c]|=(z>>i&1)<<k
    return o
  def check(s,a,al,aux,reply): return a if b.prove.blind(al,b.prove.keymap(a),aux[64:96])==reply[:32] else None
  def host(s,runs,y,free=None,known={}):
    """The host knows alpha and y, and so the high half of every word. Row 0 then holds the first round of F(a). runs: (points, aux, reply) on one table."""
    pts={x:s.row(o,0) for p,_,r in runs for x,o in zip(p,s.openings(r)) if x is not None}; _,aux,r=runs[0]; P=s.P; m=s.sh[3]; lo=2**32-1
    w=b.prove.trace(P,[h<<32 for h in U(aux[:32]+y)],aux[64:96]+r[:32]); k=dict(known); k.update({s.H+c:s.fmt.val(struct.pack('<2Q',w[2*c]&~lo,w[2*c+1]&~lo)) for c in range(m)})
    z=s.solve(pts,[[c] for c in range(s.H)] if free is None else free,k,[(s.H+c,i) for c in range(m) for i in list(range(32))+list(range(64,96))])
    if not z: return None
    for c in range(m): w[2*c]=w[2*c]&~lo|z[s.H+c]&lo; w[2*c+1]=w[2*c+1]&~lo|z[s.H+c]>>64&lo
    return s.check(s.inputs(w,2*m),aux[:32],aux,r)
  def inputs(s,w,n,h=0):   # the low or high halves of the input words, from the rows among the first n that add one
    P=s.P; nd=P['NW']-16; a={}
    for c,row in enumerate(b.prove.rows(P)[:n]):
      x=[i for i,k in row if nd<=i<P['NW']]
      if x:
        v={13:0,14:0,15:0}
        for i,k in row:
          for f,r,mk,_,_ in P['kinds'][k]: v[f]^=b.prove.cc.rol(w[i],r)&mk if i!=x[0] else 0
        a.setdefault(x[0]-nd,((v[15]>>h)-(v[14]>>h))&2**32-1)
    return struct.pack('<16I',*(a[i] for i in range(16)))
  def public(s,runs,free=None,known={}):
    """An observer knows nothing of the witness, and solves for the row that holds the input words. free, known: what is assumed of its masks and pads."""
    n=s.P['NW']//2; m=s.sh[3]; i=(n-1)//m; pts={x:s.row(o,i) for p,_,r in runs for x,o in zip(p,s.openings(r))}; _,aux,r=runs[0]; cs=[s.H+j-i*m for j in range(n-8,n)]
    rest=[[s.H+c] for c in range(n-8-i*m)]; z=s.solve(pts,rest+([[c] for c in range(s.K0) if c<s.H or c>cs[-1]] if free is None else free),known,[(c,k) for c in cs for k in range(128)])
    if not z: return None
    w=U(b''.join(z[c].to_bytes(16,'little') for c in cs)); return s.check(struct.pack('<16I',*w[::2]),struct.pack('<8I',*w[1:16:2]),aux,r)
  def plan(s,runs,free):
    """An observer of replies on one blinded key: row 0 holds the same words in all of them. free: what is assumed of its masks."""
    P=s.P; m=s.sh[3]; _,aux,r=runs[0]; z=s.solve({x:s.row(o,0) for p,_,q in runs for x,o in zip(p,s.openings(q))},free,{},[(s.H+c,k) for c in range(m) for k in range(128)])
    if not z: return None
    w=[z[s.H+i//2]>>64*(i&1)&2**64-1 for i in range(2*m)]+[0]*(P['NW']-2*m)+b.prove.VK.words(aux[64:96]+r[:32])+P['consts']
    return s.check(s.inputs(w,2*m),s.inputs(w,2*m,32)[:32],aux,r)
  def constant(s):
    """Every mask call gives the same answer: one unknown for the low coefficients, pads of period 8 or 4, and the derived pads."""
    n=s.P['NW']//2; m=s.sh[3]; i=(n-1)//m; NS=(s.sh[2]+1)*m; L=1+2*s.V.lg(s.sh[2]); f={}
    for j in range(n,(i+1)*m): k=NS-1-L-j; f.setdefault(('d',k) if k==46 or k>=54 and k<61 else j%(8 if s.shake else 4),[]).append(s.H+j-i*m)
    return [list(range(s.H))]+list(f.values())
