# Key recovery without an emulator: programs that differ only in their first nonce, run on equal masks, and a mask generator that repeats one answer.
import random,build as b,recover
P=b.prove; R=random.Random(3)
for name in ('shake','blake'):
  f=recover.Format(name); fmt,prog,sh,cid=b.tables.select(name); a,k=R.randbytes(64),R.randbytes(64); al,om,msg,v,psi=(R.randbytes(32) for _ in range(5)); v,psi=v*f.shake,psi*f.shake
  aux=al+om+v+psi; y=P.keymap(a); u=P.blind(al,y,v); mask=(lambda i:P.VK.K_(k,om,5,0,i)) if v else lambda i:P.VB.HH(5,0,i,k[:32],k[32:]+om)
  def run(skip,mask):
    class Program(fmt):
      left=skip
      def send(s,m,g):   # passes over the first good nonces of the first message
        st,n=s.st,s.n; c,r=fmt.send(s,m,g)
        while s.left: s.left-=1; s.st,s.n,s.first=st,n,c+1; c,r=fmt.send(s,m,g)
        s.first=0; return c,r
    r=u+P.prove(Program,prog,sh,cid,v+u,msg,psi,P.inputs(a,al),mask); assert b.verify(name,msg,aux,r) is True; return f.places(msg,aux,r),aux,r
  r=[run(i,mask) for i in range(3)]
  for n in (1,2,3): print(name,n,'accepted proofs on equal masks: the host finds the key',f.host(r[:n],y)==a,'; any observer',f.public(r[:n])==a)
  print(name,'one accepted proof, every mask call alike: any observer',f.public([run(0,lambda i:mask(0))],f.constant())==a)
  low={fmt.coef((sh[2]+1)*sh[3],0,c)//(8 if v else 4) for c in range(f.H)}; r=[run(i,lambda j:bytes(168) if j in low else mask(j+1000*i)) for i in range(2)]
  print(name,'low coefficients left at zero: one proof',f.plan(r[:1],[])==a,'; two proofs, any observer',f.plan(r,[])==a)
