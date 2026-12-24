# python3 -B mismatch.py
"""Ticket KEM without its main rule: a wallet that decrypts outputs without checking validity gives away s0.

The attacker holds only the entry, and sees only whether the wallet accepts. N = 64, main variant.
"""
from multiprocessing import Pool
import numpy as np
from prototype import *

ONE, SHIFT, RECORDS = 1 << 22, 3 << 18, 11  # the decoder's unit; a shift of 3/16 of it for each unit of s0


def forge(e, ch, rid, i, V):
    """An output that passes Chk(k) for the chosen 4k + h = V. It needs only the entry."""
    pp, k, h = e.pp, V >> 2 & 15, V & 3
    rho, v, hint = bytes(32), bytes(8), (V & 3, syn(k))
    u, tau, key = e.ticket(rho, 0)
    ctx = (rid, i, hint, xor(rho + b'\0' + v, HK(k, rid, i, hint)), bytes(32), b'')
    a = ((64 * tau // pp.q0 - 4 * k - h) % 64, pp.omega(e.path_values(i, ch)), ch.phi(u), ch.vp, pp.note(e.pk, v, G0(rho)[0])[0], ctx)
    return ctx, pp.tag(key, a)


def attack(seed):
    pp = Params(64, 256, 0, [64, 256])
    w = Wallet(pp, seed)
    e, ch = w.entry, Challenge(bytes(32), pp.m0)

    def record(r, shift):
        """A record of the attacker's own tickets, each shifted in one element j: for each j, its slots and their expected pads."""
        tk = [e.ticket(H('coin', seed, r, i), 0) for i in range(pp.N)]
        tickets = np.array([t[0] for t in tk])
        for i in range(pp.N): tickets[i, (r * pp.N + i) % pp.m0, 0] += shift * pp.q0 >> 26
        tickets %= pp.q0
        salt = H('Hs', tickets)
        xs, _, U = pp.pack_tree(tickets, salt)
        rec, out = (salt, bytes(32), bytes(32), U), [[] for _ in range(pp.m0)]
        for i in range(pp.N):
            base = tk[i][1] * ((1 << 26) // pp.q0) - 2 * dot(e.key_path(i), pp.path(xs, i))[i & 3::4]
            out[(r * pp.N + i) % pp.m0].append((rec, H('Hid', *rec), i, base % (1 << 26)))
        return out
    slots = [sum(x, []) for x in zip(*(record(r, SHIFT) for r in range(RECORDS)))]
    far = record(RECORDS, 2 * ONE)
    s, calls = np.zeros((pp.m0, 64), I64), 0

    def pushed_over(j, t, sign, rank):
        """Put position t just inside the decoder's limit, on the side of sign, and the others near their centers."""
        nonlocal calls
        aim = sign * (ONE - SHIFT // 2)
        rec, rid, i, base = sorted(slots[j], key=lambda x: abs(cen(int(x[3][t]) - aim, 1 << 20)))[rank]
        V = (base + SHIFT * s[j] + (1 << 19)) >> 20
        V[t] = (base[t] - aim + (1 << 19)) >> 20
        calls += 1
        return w.dec(rec, ch, *forge(e, ch, rid, i, V)) is None

    def guess(j, t, rank): return 1 if pushed_over(j, t, 1, rank) else -1 if pushed_over(j, t, -1, rank) else 0
    for j in range(pp.m0):
        for t in range(64): s[j, t] = guess(j, t, 0)
    first, wrong = calls, int((s != w.s0).sum())

    def confirmed(j):
        """With a shift of two units, the wallet accepts only if all 64 guesses for element j are right."""
        nonlocal calls
        rec, rid, i, base = far[j][0]
        calls += 1
        return w.dec(rec, ch, *forge(e, ch, rid, i, (base + 2 * ONE * s[j] + (1 << 19)) >> 20)) is not None
    for j in range(pp.m0):
        rank, ok = 0, confirmed(j)
        while not ok:  # test again on the next ticket, and let a third settle each disagreement
            rank += 1
            for t in range(64):
                if ok or guess(j, t, rank) == s[j, t]: continue
                g = guess(j, t, rank + 1)
                if g != s[j, t]:
                    s[j, t] = g
                    ok = confirmed(j)
    return first, wrong, calls, np.array_equal(s, w.s0)


if __name__ == '__main__':
    with Pool() as pool: out = pool.map(attack, range(20), chunksize=1)
    for n, (first, wrong, calls, ok) in enumerate(out):
        print(f'wallet {n}: first pass {first} outputs, {wrong} of 1408 coefficients wrong; s0 {"recovered" if ok else "not recovered"} after {calls} outputs')
    print(f'outputs: least {min(o[2] for o in out)}, mean {sum(o[2] for o in out) / len(out):.0f}, most {max(o[2] for o in out)}')
