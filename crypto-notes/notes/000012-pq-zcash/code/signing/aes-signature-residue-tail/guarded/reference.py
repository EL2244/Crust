# the reference signer of format 85 and key recovery from replies
import ctypes as ct,os,struct
NET=bytes(range(1,33));W=ct.CDLL('build/reference.so');LEN=W.init(85,NET);l=26;RW=W.rows();CB=8*RW;ZW=17;PK=32
def full(s):o=ct.create_string_buffer(1024);W.key(s,o);KW[o.raw[PK:PK+32]]=o.raw;return o.raw
KW={};key=lambda s:full(s)[PK:PK+32]
ver=lambda k,m,o:k in KW and len(o)>=LEN and not any(o[LEN:]) and W.ver(KW[k][32:64],m,o,LEN)==1
def sign(s,bid,m,rq,no):o=ct.create_string_buffer(16384);W.sg(s,bid,m,rq,no,o);return o.raw[:LEN]
def cols(k,m,o):
  J=(ct.c_int*64)();o=o.ljust(LEN,b'\0');p=W.getj(KW[k][32:64],m,o,J);return {J[i]:o[p+CB*i:p+CB*(i+1)] for i in range(l)} if p else {}
def rec(k,C,z0=0,z1=0):C=list(C);return W.rec(len(C),(ct.c_int*109)(*[c[0] for c in C]),b''.join(c[1] for c in C),z0,z1,KW[k][128:])
def pair(k,m,a,m2,b):  # wire words read from two replies on shared cells
  A,B=cols(k,m,a),cols(k,m2,b);n=[x for x in B.items() if x[0] not in A];return max(rec(k,[*A.items(),*n]),rec(k,[*A.items(),*n[::-1]]),rec(k,[*n,*A.items()]))
def solo(k,m,a):A=cols(k,m,a).items();return max(rec(k,A,z,z+ZW) for z in range(ZW-1,max(l+1,ZW)))
if __name__=='__main__':
  s=bytes(range(32));k=key(s);a=sign(s,s,s,s,s);print(LEN,ver(k,s,a),pair(k,s,a,s,sign(s,k,s,s,s)),solo(k,s,a))
