# appendix_vectors.py FMT g DIR VEC OUT : runs the laid text on a test vector and recomputes every appendix round with the blake3 library
import sys,json,ctypes as c,os,struct,blake3
fmt,g=int(sys.argv[1]),int(sys.argv[2]);d=os.path.abspath(sys.argv[3]);V=[x for x in json.load(open(sys.argv[4])) if x['fmt']==fmt and x['net']=='00'*32];H=bytes.fromhex
e=c.CDLL(d+'/libwitness.so');o=(c.c_uint64*3)();assert e.e_open(d.encode(),o);W=(c.c_uint64*o[2])();x=V[0];r=(b'\1'+bytes(7)+H(x['m'])+H(x['pk'])+H(x['sig'])).ljust(72+o[1],b'\0')*g;assert e.e_wit(r,W,0)==0
nw=34;B=[W[i*nw:i*nw+22] for i in range(o[2]//nw)];pk=lambda v:struct.pack('<%dQ'%len(v),*v);out=[];st=H(x['gid']);by={}
for b in B:by.setdefault(pk(b[10:14]),[]).append(b)
src=open(os.path.dirname(os.path.abspath(__file__))+'/generator.py').read();exec(src[src.index('IV=[0xBB'):src.index('def Hw(')])
for role in('appabs','app'):
  t=('LS-AES P %d %s %d'%(fmt,role,g)).encode().ljust(64,b'\0')
  for b in by.get(pk(mid(list(struct.unpack('<8Q',t)))),[]):
    q=[(b,b'')]
    while q:
      b,m=q.pop();n,f=b[1]&255,b[1]>>32&255;m+=pk(b[2:10])[:n]
      if f==0:q+=[(y,m) for y in by[pk(b[18:22])]]
      else:s=blake3.blake3(t+m).digest(32,seek=64*b[0]);assert f==10 and s==pk(b[18:22]);out.append(dict(role=role,block=b[0],input=m.hex(),digest=s.hex()))
json.dump(dict(fmt=fmt,g=g,rows='first vector of vec.json with net 0, g times',points=sorted(out,key=lambda y:y['block'])),open(sys.argv[5],'w'));print(fmt,g,len(out),'points equal the library')
