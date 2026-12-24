# python3 calls.py > calls.txt writes the input of WordProgramProof/KeyProofRun.lean: one line a proof, with the 168 input bytes of its steps, side call and opened columns.
# Besides honest proofs: proofs from a prover that cheats in one place and hashes honestly, so that only the arithmetic checks can refuse them.
import os,sys,struct,random
os.chdir(os.path.dirname(os.path.abspath(__file__))+'/../../../../code/keys/hash-key-blinding/row'); sys.path.insert(0,'.')
import prove,relation,rowfile,verify_keccak as VK
R=random.Random(1); K=VK.K_; shape=rowfile.SHAPE; relation.CHAIN=rowfile.chain_id(); cid=rowfile.cid(open('prog/ledger.row','rb').read())
def line(name,wrong=None,message=None):
    a,al,v,s,psi,key=(R.randbytes(n) for n in (64,32,32,32,32,160)); u=v+prove.blind(al,prove.keymap(a),v); x=prove.inputs(a,al)
    if wrong is not None: x[wrong]^=1
    class F(prove.Keccak):
        i=0
        def send(t,m,g):
            if F.i==message: m=bytes([m[0]^1])+m[1:]
            F.i+=1; r=super().send(m,g); sent.append(m); F.at=t.places(); return r
    log=[]; sent=[]
    def spy(cv,m,k,n,i=0):
        log.append((k,n,i,cv+m.ljust(160-len(cv),b'\0')+(i|k<<32|n<<40).to_bytes(7,'little')+b'\x9f')); return K(cv,m,k,n,i)
    VK.K_=spy; pf=prove.prove(F,'chain-ledger',shape,cid,u,s,psi,x,lambda i:K(key,b'',5,0,i)); VK.K_=K
    at=32
    for m in sent: pf=pf[:at]+m+pf[at+len(m):]; at+=len(m)+4
    opened={32*j+F.at[2*j]%32 for j in range(34)}
    last={(k,n,i*(k!=1)):z for k,n,i,z in log if k==1 or (k,n)==(4,0) or k==2 and i in opened}   # of a step, the nonce that passed
    print(name,'(verify_keccak.py: %s)'.replace(' ','_')%bool(VK.verify('chain-ledger',shape,u,s,pf,psi,cid)),*('%x'%w for w in struct.unpack('<%dQ'%(21*len(last)),b''.join(last.values()))))
for i in range(2): line('honest')
for w in (0,9): line('wrong-input-%d'%w,wrong=w)
for m in (0,1,12,16,20,26,32,34,35): line('changed-message-%d'%m,message=m)
