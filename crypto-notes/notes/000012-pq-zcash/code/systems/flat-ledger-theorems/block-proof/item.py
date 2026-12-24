# item.py K file tables : the list item of the first record, recomputed in Python
import os,sys,struct
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared/flat-oracles'))
import oracles
K=int(sys.argv[1]); t=struct.unpack('<78Q',open(sys.argv[3],'rb').read(624)); nps=(t[77]+63)//64; sd,nx=(7,256) if t[72]==128 else (8,604); be=13+K//32; z=592+64*K; d=open(sys.argv[2]+'.in','rb').read(z+2376); r=open(sys.argv[2],'rb').read(600)
n,=struct.unpack_from('<Q',d,z); sb=d[z+2056:z+2368]; q=d[176:272]; lk=bytes(32); e=b''; o=b''
for i in range(6):
    e+=sb[52*i:52*i+52]+bytes(11)+bytes([i+1]); x=oracles.g('q',q+lk+e,65536); lk=x[32:64]
    o+=x[64:64+16*(480+nps)]+x[16448:16448+128*sd*(be+1)] if i==0 else x[64:64+(nx if i==5 else 32 if i==4 else 16)]
H=oracles.g_long
same=H(b'pq-block-G-items',o+lk+sb+H(b'pq-block-G-roots',d[592:z])+d[:592]+d[z+8:z+8+n]+struct.pack('<2I',K,n))==r[560:592]
print('list item of the first record, recomputed in Python: same',same)
sys.exit(not same)
