# Keyed BLAKE2b, Merkle trees with position tags, and named dependences that a test can switch off.
import hashlib
Z=bytes(32); MUT=set()
class Reject(Exception): pass
def need(c,name):
    if not c: raise Reject(name)
def u(x,n=32): return x.to_bytes(n,'big')
def _hash(tag,parts,out):
    return hashlib.blake2b(b''.join(parts),key=tag.encode(),digest_size=out).digest()
def h(tag,*parts): return _hash(tag,parts,32)
def wide(tag,*parts): return _hash(tag,parts,64)
class Tree:
    "complete binary tree; L[0] are the leaves, padded with Z"
    def __init__(s,tag,depth,leaves):
        s.depth=depth; s.L=[list(leaves)+[Z]*(2**depth-len(leaves))]
        for l in range(depth):
            c=s.L[-1]; s.L.append([h('%s/%d/%d'%(tag,l,i//2),c[i],c[i+1]) for i in range(0,len(c),2)])
        s.root=s.L[-1][0]
    def path(s,i): return [s.L[l][(i>>l)^1] for l in range(s.depth)]
def climb(tag,x,i,path):
    for l,y in enumerate(path): x=h('%s/%d/%d'%(tag,l,i>>l+1),*((y,x) if i>>l&1 else (x,y)))
    return x
