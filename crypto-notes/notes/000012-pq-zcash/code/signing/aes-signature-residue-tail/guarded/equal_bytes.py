# IMG=build/plain python3 equal_bytes.py n : bytes against the reference signer with bid = BLAKE3 of the image ranges; work and latency statistics (the work figure includes an assumed 320,000 cycles)
from driver import *
import reference as lsk,blake3
bid=blake3.blake3(b''.join(BIN.ljust(1<<18,b'\xff')[a-0x8000000:b-0x8000000] for a,b in JS['hash'])).digest()
def one(i):
  g=random.Random(1000+i);b=lambda:g.randbytes(32);s,m,q,z=b(),b(),b(),b();R=go(job(s,[(lsk.NET,m,q,0,z,PRESS)],[],Z,0,i<10));r=R.r[0];C=r.c[1:r.nc];o=[c for c in C if nm(c)=='Out'][0];return tx(r)[:6620]==lsk.sign(s,bid,m,q,z),o.t0-r.pt+320000+r.end-r.ttx,r.ttx-r.pt,r.late,sum(c.end==15 for c in C),sum(c.w for c in C),sum(map(bool,W(bytes(R.ram)[:RS]))),min(c.minsp for c in C if c.minsp>0x20001000),tuple((nm(c),c.h0,c.h1) for c in C)
L=mp.Pool().map(one,range(int(sys.argv[1])));n=len(L);print(MD,'equal',sum(x[0] for x in L),n,'work mean %.2f'%(sum(x[1] for x in L)/n/1e6),'latency mean %.2f min %.2f max %.2f'%(sum(x[2] for x in L)/n/1e6,min(x[2] for x in L)/1e6,max(x[2] for x in L)/1e6),'late',sum(x[3] for x in L),'cut',sum(x[4] for x in L),'slow + %.1f'%(sum(x[5] for x in L[:10])/1e7),'nonzero RAM words at the end (two return frames)',max(x[6] for x in L),hex(min(x[7] for x in L[:10])))
c=collections.defaultdict(set);[c[a].add((b,d)) for x in L[:10] for a,b,d in x[8]];print('traces over 10 keys',{k:len(v) for k,v in c.items() if len(v)>1})
