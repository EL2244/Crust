"""SP 800-185 encodings, Graupel's hash functions (section 2), streams, packing."""
import hashlib
from Cryptodome.Hash import cSHAKE256 as _cs

PREFIX = b'graupel/'

def left_encode(x):
    n = max(1, (x.bit_length() + 7) // 8)
    return bytes([n]) + x.to_bytes(n, 'big')

def right_encode(x):
    n = max(1, (x.bit_length() + 7) // 8)
    return x.to_bytes(n, 'big') + bytes([n])

def encode_string(s):
    s = bytes(s)
    return left_encode(8 * len(s)) + s

def bytepad(x, w):
    z = left_encode(w) + x
    return z + b'\0' * ((-len(z)) % w)

def num(x, nbytes=2):
    """A number inside a hash input takes two bytes (little-endian)."""
    return int(x).to_bytes(nbytes, 'little')

def _arg(x):
    if isinstance(x, int):
        return num(x)
    if isinstance(x, str):
        return x.encode('ascii')
    return bytes(x)

def enc_args(args):
    return b''.join(encode_string(_arg(a)) for a in args)

def label_bytes(label):
    return PREFIX + label.encode('ascii')

class Stream:
    """A stream read from the front."""
    def __init__(self, xof):
        self._x = xof
        self.pos = 0
    def read(self, n):
        self.pos += n
        return self._x.read(n)

def cshake256_xof(X, N=b'', S=b''):
    if N == b'':
        return _cs.new(data=X, custom=S)
    return _cs._new(X, S, N)

def G(label, *args):
    """cSHAKE256 of enc(x1)||..., empty function name, label as customization string."""
    return Stream(cshake256_xof(enc_args(args), b'', label_bytes(label)))

def kmacxof256(K, X, S):
    newX = bytepad(encode_string(K), 136) + X + right_encode(0)
    return cshake256_xof(newX, b'KMAC', S)

def PRF(key, label, *args):
    return Stream(kmacxof256(bytes(key), enc_args(args), label_bytes(label)))

def Hash(label, *args):
    return hashlib.sha3_512(encode_string(label_bytes(label)) + enc_args(args)).digest()

class _Shake:
    def __init__(self, h):
        self.h = h; self.buf = b''; self.n = 0
    def read(self, k):
        need = self.n + k
        if need > len(self.buf):
            self.buf = self.h.digest(max(need, 2 * len(self.buf), 1024))
        out = self.buf[self.n:need]; self.n = need
        return out

def Xof(data):
    return Stream(_Shake(hashlib.shake_128(data)))

def H(data, n):
    return hashlib.shake_256(data).digest(n)

def nbits(M):
    return (M - 1).bit_length()      # ceil(log2 M)

def capped(read, keep, n, cap=256):
    """n values; read() gives one word, keep(word) a value or None. After cap dropped reads in a row the value is 0 (section 2)."""
    out = []; dropped = 0
    while len(out) < n:
        v = keep(read())
        if v is None:
            dropped += 1
            if dropped < cap: continue
            v = 0
        out.append(v); dropped = 0
    return out

def Uniform(stream, M, n):
    b = nbits(M); nb = (b + 7) // 8; mask = (1 << b) - 1
    return capped(lambda: int.from_bytes(stream.read(nb), 'little') & mask, lambda v: v if v < M else None, n)
Uniform_exact = Uniform

def pack(vals, M):
    b = nbits(M); acc = 0; sh = 0
    for v in vals:
        v = int(v)
        assert 0 <= v < M
        acc |= v << sh; sh += b
    return acc.to_bytes((sh + 7) // 8, 'little')

def unpack(data, M, n):
    """Refuses another length, a value not below M and a set filling bit."""
    b = nbits(M)
    if len(data) != (n * b + 7) // 8: raise ValueError('length')
    acc = int.from_bytes(data, 'little')
    if acc >> (n * b): raise ValueError('filling bit')
    mask = (1 << b) - 1
    out = [(acc >> (b * i)) & mask for i in range(n)]
    if any(v >= M for v in out): raise ValueError('value')
    return out
