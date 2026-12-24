# The host's side of forms X and Y: the derivations of the page's Section 1, the expected reply and the check of a reply
# against a leaf word.
import os, sys, struct, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
ML = HERE + '/../../../shared/mldsa-signer'
sys.path[:0] = [ML, HERE + '/../../../shared/device-kit']
from blake3 import blake3
from Crypto.Hash import KMAC256
from mldsa import *
from kit import *

CTX = b'pq-ml\4'
SALT, KX, KY, KZ = 201, 1090, 1091, 1092
MASK = [0x700000, 0xFFF, 0x7FFF00] * 2 + [0x700000, 0x700FFF]
kmac = lambda k, m, n, c: KMAC256.new(key=k, data=m, mac_len=n, custom=c).digest()


def encode(Y):
    """Exp: the matrix in bit planes."""
    N = np.array(MASK)[:, None]
    x = ((Y + N) % Q ^ N).reshape(8, 8, 64, 4).swapaxes(2, 3)
    return np.packbits((x[:, :, :, None] >> np.arange(23)[:, None] & 1).astype(np.uint8), bitorder='little').tobytes()


def decode(E):
    """The reading of Exp that the circuit uses."""
    b = np.unpackbits(np.frombuffer(E, np.uint8), bitorder='little').reshape(8, 8, 4, 23, 64).astype(np.int64)
    N = np.array(MASK)[:, None]
    return (((b << np.arange(23)[:, None]).sum(3).swapaxes(2, 3).reshape(8, 8, 256) ^ N) - N) % Q


class Account:
    def __init__(a, form, n=87, network=1, chain=bytes(32), kind=0, label=bytes(32)):
        a.form, a.s, a.net, a.chain, a.kind, a.label = form, Set(n), network, chain, kind, label

    def prefix(a, t):
        return b'pq-hash\0' + struct.pack('<3Q', 0, t, a.net) + a.chain

    def H(a, t, *x):
        return blake3(a.prefix(t) + b''.join(x)).digest()

    def derive(a, seed, child, use, n, c):
        k = hashlib.sha256(struct.pack('<Q24xQ24x', child, a.net) + seed).digest()
        return kmac(
            k, struct.pack('<Q', use) + a.chain + struct.pack('<QQ', a.kind, 2 + (a.form == 'Y')) + a.label, n, c
        )

    def keys(a, seed):
        return a.s.keygen(a.derive(seed, 308, 0, 32, b'pq ml'))

    def salt(a, seed):
        return a.H(SALT, a.derive(seed, 307, 0, 64, b'pq eo'))

    def rnd(a, seed, m, image, noise):
        return kmac(a.derive(seed, 308, 1, 32, b'pq ml'), m + image + noise, 32, b'pq ml r')

    def digest(a, pk):
        tr, Y = a.s.expand(pk)
        return a.H(KX, tr) if a.form == 'X' else a.H(KY, tr, encode(Y))

    def leaf_word(a, seed):
        return a.H(KZ, a.salt(seed), a.digest(a.keys(seed)[0]))

    def reply(a, seed, m, noise, image):
        pk, sk = a.keys(seed)
        g, n = a.s.sign(sk, m, CTX, a.rnd(seed, m, image, noise))
        return a.salt(seed) + pk + g, n

    def parts(a, r):
        return r[:32], r[32 : 32 + a.s.pk], r[32 + a.s.pk :]

    def accepts(a, lw, m, r):
        salt, pk, g = a.parts(r)
        return len(pk) == a.s.pk and a.H(KZ, salt, a.digest(pk)) == lw and a.s.verify(pk, m, CTX, g)

    def request(a, mode, seed, m=bytes(32), noise=bytes(32), image=bytes(32)):
        return (
            struct.pack('<II', mode, 0) + seed + m + noise + image + a.prefix(0) + struct.pack('<I', a.kind) + a.label
        )


KERNELS = [KIT + '/' + f for f in ('shake.c', 'ntt_asm.s', 'mac_asm.s', 'sparse_asm.s', 'sha2.c', 'sha256.s')]
flags = lambda form, check, kat, n: '-DFORM=%d -DCHECK=%d -DKAT=%d -DSET=%d ' % (ord(form), check, kat, n)


def image(form, check, n=87, more='', source=HERE + '/form.c', name=''):
    """The signer in frame.c."""
    return link(
        'build/%s%d-%d%s.elf' % (form, n, check, name),
        [source, HERE + '/frame.c'] + KERNELS,
        flags(form, check, 1, n) + more,
    )


def wallet(form, check, kat, n=87, more=''):
    """The signer in the wallet shell, in 16 kB of RAM. The request's aux is empty."""
    sys.path.insert(0, HERE + '/../../../shared/device-shell')
    import shell

    return shell.build(
        'build/w%s%d-%d%d.elf' % (form, n, check, kat),
        [HERE + '/form.c'] + KERNELS,
        flags(form, check, kat, n) + '-DSIGNER_ACCOUNT -DMEASURE ' + more,
        lane=(shell.LANE_SLH[0], shell.LANE_SLH[1] + ' -DLANE_AT=4640'),
    )
