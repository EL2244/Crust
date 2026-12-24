# header.py : header 28 -> 9 B as a re-encoding. 72 bits = flags 2 | vbal<>0 1 | zero 1 | class 2 | l mod 2^15 | fee 51; vbal 7 B if not 0. Branch, memo length and block height t come from the node; l = the largest value <= t with that residue
import struct,random,collections
def pack(b,br,ml,t):
    n,fl,vb,r,m,l,fee=struct.unpack_from('<BBqIHIQ',b); assert n in(2,4,8,16) and (r,m)==(br,ml) and fl<4 and 0<=t-l<2**15 and fee<2**51 and abs(vb)<2**51
    return (fl|(vb!=0)<<2|n.bit_length()-2<<4|l%2**15<<6|fee<<21).to_bytes(9,'little')+(vb.to_bytes(7,'little',signed=True) if vb else b'')+b[28:]
def unpack(w,br,ml,t):
    if len(w)<16: return None
    h=int.from_bytes(w[:9],'little'); vb=int.from_bytes(w[9:16],'little',signed=True) if h&4 else 0; l=t-(t-(h>>6))%2**15
    if l>=0 and not h&8 and (vb!=0)==(h>>2&1) and abs(vb)<2**51: return struct.pack('<BBqIHIQ',2<<(h>>4&3),h&3,vb,br,ml,l,h>>21)+w[9+7*(vb!=0):]
if __name__=='__main__':
    random.seed(1); c=collections.Counter()
    for _ in range(200):
        ml,l=24,random.getrandbits(24); b=struct.pack('<BBqIHIQ',2<<random.randrange(4),random.randrange(4),random.choice((0,0,1,-1))*random.getrandbits(50),1,ml,l,random.getrandbits(14))+random.randbytes(64)
        for fee,d in ((None,0),(1,1),(2**40,2**14),(2**51-1,2**15-1)):
            y=b if fee is None else b[:20]+struct.pack('<Q',fee)+b[28:]; t=l+d; w=pack(y,1,ml,t); c['back',unpack(w,1,ml,t)==y]+=1
            if fee is None: c['header',28+len(w)-len(y)]+=1
            for i in range(128): z=bytearray(w); z[i//8]^=1<<i%8; u=unpack(bytes(z),1,ml,t); c['flip','refused' if u is None else 'SAME' if u==y else 'other form' if pack(u,1,ml,t)==z else 'NOT CANONICAL']+=1
    print(dict(c))
