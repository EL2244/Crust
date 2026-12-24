"""Calls for the differential tests: honest keys, keys with values out of range, wrong lengths, changed signatures."""
from impl import *
from malformed import variants
def calls(I, N, tag='corpus'):
    R = Rng(tag); S = ('sign', 'quick')
    for i in range(N):
        xi = R(32); yield 'keygen', E, E, E, xi
        pk, sk = keygen(I, xi); M, rnd, u = R((0, 2, 71, 64, 66, 72, 768, 1888, 301)[i % 9]), (bytes(32), R(32))[i % 2], R(64)
        odd = [sk[:128] + R(LOW - 128) + sk[LOW:], sk[:LOW] + R(416 * F.K), sk[:LOW] + bytes([(0, 255)[i % 2]]) * 416 * F.K, sk[:128] + bytes([(0, 0x88, 255)[i % 3]]) * (LOW - 128) + sk[LOW:],
               R(128) + sk[128:], sk[:128] + bytes(x & 0x99 for x in R(LOW - 128)) + sk[LOW:]][i % 6]
        for e in S:
            yield e, E, M, sk, rnd; yield e + '_mu', E, u, sk, rnd; yield e, E, M, odd, rnd
            yield e + '_mu', E, R((0, 63, 65, 128)[i % 4]), sk, rnd; yield e + ('', '_mu')[i % 2], E, u, (E, sk[:-1], sk + b'\0')[i % 3], rnd
        s = sign(I, sk, M or b'\0\0', rnd)
        for p, x in [(pk, s), (pk, sign(I, odd, M, rnd)), (pk, sign(I, sk, mu(pk, M), rnd, 'sign_mu'))] + variants(pk, s, R): yield 'verify', p, M, x, E
    M = R(1); yield 'sign', E, M, sk, rnd; yield 'verify', pk, M, sign(I, sk, M, rnd), E
