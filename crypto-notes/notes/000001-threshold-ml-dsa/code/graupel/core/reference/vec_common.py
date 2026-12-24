"""Forms of the two READMEs. No module named vec_* opens a vector file."""
import hashlib, numpy as np
from params import QS, Q
sh = lambda b, n: hashlib.shake_256(b).digest(n)
dg = lambda b: sh(b, 32).hex()
i8 = lambda a: np.ascontiguousarray(a, dtype='<i8').tobytes()
r4 = lambda a: np.ascontiguousarray(a, dtype='<u4').tobytes()
f16 = lambda v: b''.join(int(x).to_bytes(16, 'little') for x in v)
nums = lambda a: ' '.join(str(int(x)) for x in a)
tf = lambda *b: ' '.join('true' if x else 'false' for x in b)
seed = lambda lab, n, i=0: sh(b'harness/seed' + i.to_bytes(8, 'little') + lab.encode(), n)
values = lambda lab, M, n: (np.frombuffer(sh(lab.encode(), 8 * n), dtype='<u8') % np.uint64(M)).astype(np.int64)
def fractions(res):
    """fhe/README.md, the line 'fractions'. res: residues (6, n)."""
    out = [0] * res.shape[1]
    for k, p in enumerate(QS[:6]):
        h = (2**128 - 1) // p; l = 2**64 * (2**128 - p * h) // p; inv = pow(Q // p, -1, p)
        for t, x in enumerate(res[k]): y = int(x) * inv % p; out[t] = (out[t] + y * h + (y * l >> 64)) % 2**128
    return out
