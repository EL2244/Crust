# emulated.py : the whole device on the emulated Cortex-M4 (parser, rebuild, tests, screen, signer; a second implementation of Approve). One branch an image; n <= 8, price 1, no clear input
from make_image import *
import tempfile
BID=open(IMG+'/bid','rb').read(); Y_=0x3c96a55a
def m4(seed,q):
    E_=dict(os.environ,CK=CK,PID=(P0+BD[0]).hex()); E_.pop('TR',0)
    with tempfile.TemporaryDirectory() as t: open(t+'/i','wb').write(z(seed+struct.pack('<3I',Y_,Y_,len(q)))+q); o=sp.check_output([IMG+'/emulator',IMG+'/f',open(IMG+'/ent').read(),t+'/i',t+'/o'],env=E_,text=True).splitlines(); w=open(t+'/o','rb').read()
    n=int([l for l in o if l[:5]=='count'][0][6:]); s=w[0x12000:0x12800].rstrip(b'\0').decode(); a=None
    if n>=SENT: b=bytes.fromhex(sp.run([IMG+'/tables','c']+S_.split(),input=z(Z+bytes.fromhex(s[-64:])+bytes(96)+bytes([dec(q)[0]['g']]),480).hex()+' '+w[:40000].hex(),env=E_,capture_output=True,text=True).stdout); a=[b[-180:],b[:32]+b[144:-180]]
    m4.sent,m4.stack=n,int(o[[l[:5] for l in o].index('stack')][6:]); return a,s,num(w[0x11040:0x11044]),int([l for l in o if l[:7]=='mark 99'][0].split()[2])
class Emu(Device):
    bid=lambda s,P:BID; say=lambda s,*a:0
    def approve(s,raw):
        s.say('press starts'); a,v,e,c=m4(s.seed,raw); must(not e,'m4 %x'%e); r=enc([a or False,b'']); s.log.append(v); s.say('reply',G('x',r).hex()[:8],len(J(a or[])),'B',c,'cycles; request',len(raw),'B; equals the reference',s.same(r,raw)); return r
    def same(s,r,raw):
        try: return r==s.ref(raw)
        except (Bad,IndexError): return False
    def ref(s,raw): d=Device(s.seed); d.bid=s.bid; return d.approve(raw)
