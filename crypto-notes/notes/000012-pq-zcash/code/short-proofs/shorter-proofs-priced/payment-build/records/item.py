# item.py K file tables : nr, the digest of the tops and the list item of the first record, recomputed in Python
import os,sys,struct
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../shared/flat-oracles'))
import oracles
K=int(sys.argv[1]); nps=(struct.unpack_from('<Q',open(sys.argv[3],'rb').read(999),8*76)[0]+63)//64; WD,MD,RL,z=59,int(os.environ['MM']),2746,688
d=open(sys.argv[2]+'.in','rb').read(z+2504); r=open(sys.argv[2],'rb').read(700); t=open(sys.argv[2]+'.tops','rb').read()
live=[t[8*RL*f:8*RL*f+80+64*t[8*RL*f+72]+16384*t[8*RL*f+73]] for f in range(len(t)//(8*RL))]; nr=bytes(32)
for x in live: nr=oracles.g('nr',nr+x)
n,=struct.unpack_from('<Q',d,z); sb=d[z+2056:z+2056+7*WD]; q=d[176:272]; lk=bytes(32); e=b''; x=[]
for i in range(7): e+=sb[WD*i:WD*i+WD]+bytes(63-WD)+bytes([i+1]); x.append(oracles.g('q',q+lk+e,65536)); lk=x[i][32:64]
o=x[0][64:64+32*MD]+x[1][64:64+16*(480+nps)]+x[5][512:512+16*MD]+x[2][64:80]+x[3][64:80]+x[4][64:80]+x[5][64:96]+x[5][192:224]+x[6][64:320]
item=o+lk+sb+oracles.g_long(b'pq-block-G-roots',b''.join(live)+struct.pack('<Q',len(live)))+d[:z]+d[z+8:z+8+n]+struct.pack('<2I',K,n)
ok=nr==d[240:272],oracles.g_long(b'pq-block-G-items',item)==r[624:656]; print('nr',ok[0],'item',ok[1],'bytes hashed, less the transaction',len(item)-n); sys.exit(not all(ok))
