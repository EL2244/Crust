# params.py: parameters, pid (the ledger's fixed identifier) and the matrix. RT= OM= LK= NS= python params.py [dir] writes pid.bin (32 B), mu.bin (128 B)
import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../shared/flat-oracles'))
import oracles
le=lambda x,n=8:x.to_bytes(n,'little')
def Gr(role,d,n=32): return oracles.g(role,d,n)
def G(role,*a,n=32): a=[le(x) if type(x) is int else x.encode() if type(x) is str else x for x in a]; return Gr(role,b''.join(le(len(x),4)+x for x in a),n)      # fields carry their lengths
tags=lambda RT:'vk kd ak nk %s ow cm k1 k2 nf dm nm B D %s tx en ch pd w1 w2 st nd fl fn pl'%(('pk','fe'),('cv','pn'))[RT-1]
DN,DT,DF,E,LAG,LA,J,ROOM,NPF=29,10,28,16,2,4,3,1<<14,8; ALG='SLH-DSA-SHAKE-128f'; JS=8; KEM=b'ML-KEM-768'      # JS: throwaway keys that a host tries
PERS='pq-block-G-items pq-block-G-roots pq-chain-G-words pq-chain-G-block pq-chain-G-files'
pid=lambda RT,OM,LK,NS=0:G('pd','net toy','TurboSHAKE256 1F',OM,tags(RT),'format',RT,LK,ROOM,NPF,PERS,('ke 32, st 1','G mx, tower 64, LE, 72 32 32')[RT-1],DN,DT,DF,E,LAG,LA,ALG,JS,KEM,'ChaCha20-Poly1305',J,*['seed memo']*NS)[:31]
if __name__=='__main__': p=pid(*[int(os.environ.get(k,0)) for k in('RT','OM','LK','NS')])+b'\0'; d=(sys.argv+['.'])[1]; open(d+'/pid.bin','wb').write(p); open(d+'/mu.bin','wb').write(Gr('mx',p,128)); print(p.hex())
