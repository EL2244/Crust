# The bound on decoding an honest reply wrongly (Lemma 15 of notes/sets/pruned-epoch-nonspend.md): log2 of 2 n exp(-t^2 / 2 var) at the worst number N of columns, from the norm limits that a block must pass.
from math import sqrt,log,log2,ceil
phi,q=2048,2**32-12287; k=2**32/q
def byte(a,n2,n3,r0):   # a: bits of the mask; n2, n3: squared row norms of the key terms; r0: row norm of the dropped digits
    u,t=2**(32-a),2**(a-9)-2**(a-11)-.1
    var=max((6100*N*(k*k+4**(8-ceil(log2(N//phi)/2)))+(k*k+1)*n2+k*k*n3)/u**2+(k*r0/u+sqrt(190))**2 for N in range(phi,2**16+1,phi))/4
    return 1-t*t/2/var/log(2)
b=byte(16,8e10,2*phi*1025**2,sqrt(2.9e10)+512*sqrt(phi)); print('record form: byte 2^%.1f, read 2^%.1f'%(b,b+log2(3*phi+1638)))
b=byte(18,1.1e11,0,sqrt(9e11)); print('short form: byte 2^%.1f, look-up 2^%.1f, entry 2^%.1f'%(b,b+log2(4608+10+8),b+log2(4608+240+192)))
