# chain_id.py: parameter id and matrix for the tests of this folder. python3 chain_id.py [dir] writes pid.bin (32 B), mu.bin (192 B)
import os,sys
import hashlib as _h,struct as _s
def GO(a,role,d,n=32):      # whole one-block BLAKE2b-512 calls, tag 8 | role or link 40 | data 80
    B=lambda t,j,c,x:_h.blake2b((t+_s.pack('<I',j)+c+x).ljust(128,b'\0')).digest(); k=max(len(d)-1,0)//80; r=len(d)-80*k; c=(b'pq logged G '+role).ljust(40); assert len(c)==40; f=1; x=d[:r]
    for i in range(k): c=B(bytes([a,f,r*f,0]),i,c,x)[:40]; f=0; x=d[r+80*i:r+80*i+80]
    return b''.join(B(bytes([a,f+2,r*f,0]),j,c,x) for j in range(-(-n//64)))[:n]
le=lambda x,n=8:x.to_bytes(n,'little')
def Gr(role,d,n=32): return GO(1,role.encode(),d,n)
def G(role,*a,n=32): a=[le(x) if type(x) is int else x.encode() if type(x) is str else x for x in a]; return Gr(role,b''.join(le(len(x),4)+x for x in a),n)      # fields carry their lengths
pid=lambda:G('pd','net toy','pq logged payment tests')[:31]
if __name__=='__main__': p=pid()+b'\0'; d=(sys.argv+['.'])[1]; open(d+'/pid.bin','wb').write(p); open(d+'/mu.bin','wb').write(GO(3,b'hm',p,192)); print(p.hex())
