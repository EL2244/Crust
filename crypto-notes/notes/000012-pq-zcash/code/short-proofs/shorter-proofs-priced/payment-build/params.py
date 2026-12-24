# params.py: parameters and pid (the parameter identifier). OM= SALT= LK= python params.py [dir] writes pid.bin (32 B)
import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared/flat-oracles'))
import oracles
le=lambda x,n=8:x.to_bytes(n,'little')
def Gr(role,d,n=32): return oracles.g(role,d,n)
def G(role,*a,n=32): a=[le(x) if type(x) is int else x.encode() if type(x) is str else x for x in a]; return Gr(role,b''.join(le(len(x),4)+x for x in a),n)      # fields carry their lengths
# tags have five bits: the ledger's count up from 1, the proof's (column, node, digest) follow; 0 marks signers on h and 31, the last value, the key of a file
TAGS='vk kd ak nk pk ow cm k1 k2 nf dm nm B D fe tx en ch pd w1 w2 st nd fl fn pl'
DN,DT,DF,E,LAG,LA,J,ROOM,NPF=29,10,28,16,2,4,3,1<<14,8; ALG='SLH-DSA-SHAKE-128f'; KEM=b'ML-KEM-768'
PERS='pq-block-G-items pq-block-G-roots pq-chain-G-words pq-chain-G-block pq-chain-G-files'
pid=lambda OM,SALT,LK:G('pd','net toy','TurboSHAKE256 1F',OM,TAGS,'format, names 255',SALT,LK,ROOM,NPF,PERS,'ke 32, st 1',DN,DT,DF,E,LAG,LA,ALG,KEM,'ChaCha20-Poly1305',J,*['searched: n18 w4 v70 sum105 z4 ctr<2^24 13x5 a8, In A x A y w, T 10, 4, digest vk 64 R m']*(os.environ.get('SG')=='3'),*['pooled: n16 w4 v64 d72 |S-9i/8|<=8 ctr<2^24 13x5 a8, In A x 0 A y 0 w, leaf 1+8']*(os.environ.get('SG')=='2'),*[k+os.environ[k] for k in('FA','NW_','TN_','FL_','SG','FK','SS','ZF') if int(os.environ.get(k,0))])[:31]
if __name__=='__main__': p=pid(*[int(os.environ.get(k,0)) for k in('OM','SALT','LK')])+b'\0'; d=(sys.argv+['.'])[1]; t='%s/pid.%d'%(d,os.getpid()); open(t,'wb').write(p); os.replace(t,d+'/pid.bin'); print(p.hex())   # runs that share the folder never see a partial file
