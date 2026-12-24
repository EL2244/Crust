"""Python bindings for libread.so: tables of 1,638-byte records, read by position."""
import ctypes as C,os,hashlib,struct
L=C.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'libread.so')); V,I,P=C.c_void_p,C.c_long,C.c_char_p
for f,r,a in (('gt_new',V,[P,I,C.c_int]),('gt_put',C.c_int,[V,C.c_int,C.c_int,P,I,P]),('gt_pub',None,[V,P]),('gt_up',I,[I,C.c_int]),('gt_down',I,[]),('gt_shared',I,[]),
 ('gt_query',None,[P,I,C.c_int,C.c_int,I,P,P]),('gt_answer',None,[V,P,C.c_int,P,V,C.c_int]),('gt_decode',None,[P,I,C.c_int,I,P,P,P,P,P])):
    getattr(L,f).restype=r; getattr(L,f).argtypes=a
H=lambda *x:hashlib.blake2b(b''.join(struct.pack('<Q',len(y))+y for y in x),digest_size=32).digest()
B=C.create_string_buffer; PAR=H(b'par'); RW=1638
class Get:
    def __init__(s,R,id=0): s.R,s.t,s.salts=R,L.gt_new(PAR,R,id),[]
    def put(s,b0,recs,salts):
        while not L.gt_put(s.t,b0,len(salts),recs,len(recs)//RW,b''.join(salts)): salts=[H(x) for x in salts]
        s.salts[b0:b0+len(salts)]=salts; a=B(L.gt_shared()); L.gt_pub(s.t,a); s.offer=(s.R,list(s.salts),a.raw)
    def answer(s,up,cover=None):   # cover = the public list of blocks read; default all
        c=cover or range(len(s.salts)); k=len(up)//L.gt_up(s.R,len(s.salts)); o=B(k*L.gt_down()); L.gt_answer(s.t,up,k,o,(C.c_int*len(c))(*c),len(c)); return o.raw
fit=lambda x,n:x[:n]+bytes(max(0,n-len(x)))
