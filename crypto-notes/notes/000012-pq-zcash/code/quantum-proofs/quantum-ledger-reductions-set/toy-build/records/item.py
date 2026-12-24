# item.py K file tables : the list item recomputed in Python from (Rec | body).in
import os,sys,struct
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../shared/flat-oracles'))
import oracles
K=int(sys.argv[1]); nps=(struct.unpack_from('<Q',open(sys.argv[3],'rb').read(999),8*77)[0]+63)//64; z=624+64*K; WD,KR,MM,TQ,RT=(int(os.environ[k]) for k in 'WD KR MM TQ RT'.split()); d=open(sys.argv[2]+'.in','rb').read(z+2504); r=open(sys.argv[2],'rb').read(700)
n,=struct.unpack_from('<Q',d,z); sb=d[z+2056:z+2056+7*WD]; q=d[176:272]; lk=bytes(32); e=b''; o=b''
for i in range(7):
    e+=sb[WD*i:WD*i+WD]+bytes(63-WD)+bytes([i+1]); x=oracles.g('q',q+lk+e,65536); lk=x[32:64]
    o+=x[64:64+(16*MM+16,16*(480+nps),16,16,16,32,4*TQ)[i]]+x[192:192+(i==5)*(224 if RT>1 else 32*KR)]
H=oracles.g_long
same=(H(b'pq-block-G-items',o+lk+sb+H(b'pq-block-G-roots',d[624:z])+d[:624]+d[z+8:z+8+n]+struct.pack('<2I',K,n))==r[624:656]); print(same); sys.exit(not same)
