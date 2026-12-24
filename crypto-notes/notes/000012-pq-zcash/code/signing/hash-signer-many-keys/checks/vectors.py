# vectors.py: one test vector for each set, with K1 | K2 | P = the bytes 0..95, m = 32 zero bytes and sg = 0.
# Also the mean length of P0's reply, which omits the five fill bytes of each value that is a chain end.
import hashlib; from second import S,SETS
print('set, signature bytes, root, first 16 bytes of SHA-256 of the signature')
for nm in SETS:
    o=S(nm); vk=o.gen(bytes(range(96))); m=bytes(32); g=o.sign(m); assert o.vf(vk,m,g)
    print(nm,len(g),vk[32:].hex(),hashlib.sha256(g).hexdigest()[:32],flush=True)
f=[1]   # f[c] = number of digests with checksum c
for _ in range(64): f=[sum(f[max(c-3,0):c+1]) for c in range(len(f)+3)]
ends=16+sum(x*sum(c>>2*j&3==3 for j in range(4)) for c,x in enumerate(f))/4**64
print('P0: mean reply %.0f bytes'%(23808-13*5*ends))
