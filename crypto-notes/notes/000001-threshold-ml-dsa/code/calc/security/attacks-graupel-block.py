"""Graupel, signers that take a block from the coordinator: its ciphertexts give the opening key or the signing key.

Run: python3 attacks-graupel-block.py   (about a minute)
Parties: those of _graupel.py at 2 of 3, on the ring and with the read-out weights of the specification. Nobody is corrupt.
Duty dropped: a party forms shares only of ciphertexts that it computed itself (specs/graupel.md, section 13). All honest
signers take the block, and the coordinator reads the sum. A second honest signer that keeps the duty is the control.
Move: the eight ciphertexts of x are (0, theta), or theta times the signing-key row, for elements theta free of X that turn
the weights of Appendix A into a chosen sum of components. Heads and strands are zero, so the lock opens on the true v,
and z shows this sum above the dither. A ciphertext has room for four chosen polynomials, so attempts 0 and 3 serve.
"""
import importlib

from _graupel_builds import *

appendix = importlib.import_module("appendix")
S, MESSAGE = [1, 2], b"approved"


class Taken(StandIn):
    """The evaluator of a party that takes its blocks. The strands of Gamma stay those of Load."""

    def __init__(self, own, given):
        self.__dict__.update(own.__dict__, blocks=Memo(16), values=Memo(64), given=given)

    def _evaluate(self, name):
        x, zero = self.given, [dict(x=np.zeros((11, 256), dtype=np.int64))] * 7
        bounds = struct.pack("<14d", *self.bounds) * 7
        digest = Hash("ciphertexts", b"".join(ct_hash(self.R, c) for c in x), bounds)
        return dict(name=name, attempts=zero, x=x, heads=np.zeros(256, dtype=object), hot=np.zeros(256, dtype=np.int64), bounds=bounds, hash=digest)

    def read_out(self, shares, k):
        joined = [np.concatenate(shares[4 * c:4 * c + 4], axis=1) for c in range(2)]
        out = [np.einsum("r,pra->pa", appendix.Weights(k, j), joined[block.place(k, j)[0] // 2]) % MODS[:, 0] for j in range(11)]
        return crt(np.concatenate(out, axis=1))


def factors(R, k, wanted):
    """The four elements theta, in evaluation form, under which polynomial j < 4 of attempt k reads sum wanted[j][b] phase[b]."""
    rows = np.vstack([np.einsum("ar,rtb->bat", appendix.Weights(k, j).reshape(4, 60), SHAPE).reshape(60, 240) for j in range(4)])
    theta = np.zeros((4, 6, 60, 256), dtype=np.int64)
    for p in CHAIN:
        rank, _, x = solve(rows, np.array([w % QS[p] for line in wanted for w in line]), QS[p])
        assert rank == 240
        theta[:, p, :, 0] = x.reshape(4, 60)
    return [R.ev(t) for t in theta]


def taken(deal, given, takers, n):
    """One batch on a given block. Gives the first four polynomials of z in attempts 0 and 3, or None if the signers differ."""
    loaded = copy.copy(deal.loaded)
    loaded.ev, loaded.products = Taken(deal.loaded.ev, given), Memo(16)
    parties = {i: deal.party(i, loaded=loaded if i in takers else deal.loaded, source=Source(f"{i}, {n}")) for i in S}
    co = Coordinator(deal.group)
    names = {i: m[:64] for i, m in prepare(co, parties)[2].items()}
    try:
        one = {i: p.R1(names[i] + co.request([0, 3], b"", MESSAGE)[64:], b"", MESSAGE) for i, p in parties.items()}
        sent = each(parties, "R3", co.values(co.after_R2(each(parties, "R2", co.after_R1(one)))))
    except Refuse as stop:
        print(f"signers {takers} take the block: the batches have two names, the gate stays shut, and a signer stops at {stop}")
        return None
    read = lambda j: (lambda lock, z: co.unmask(j, z, decode(lock, 2)))(*co.sums(j, sent))[:4]
    return np.vstack([read(0), read(3)])


def opening_key(deal, takers):
    R, step, ok = deal.ring, q // 27, np.zeros((72, 256), dtype=np.int64)
    for n in range(3):
        at = lambda line: 24 * n + 3 * line
        wanted = [[Q // q * step * 3**(b - at(line)) if 0 <= b - at(line) < 3 else 0 for b in range(60)] for line in range(8)]
        theta = factors(R, 0, wanted[:4]) + factors(R, 3, wanted[4:])
        z = taken(deal, [(0 * t, t) for t in theta], takers, n)
        if z is None:
            return None
        x = np.rint(z / step).astype(np.int64)
        for digit in range(3):
            ok[24 * n + digit:24 * n + 24:3] = centred(x, 3)
            x = (x - centred(x, 3)) // 3
    return s1_from_ok(deal.loaded, ok[:60])


def signing_key(deal, takers):
    R, step, row = deal.ring, q // 9, deal.loaded.rows["signing-key"][0]
    wanted = [[step * (b == line) for b in range(60)] for line in range(8)]
    z = taken(deal, [tuple(R.mul(t, h) for h in row) for t in factors(R, 0, wanted[:4]) + factors(R, 3, wanted[4:])], takers, 3)
    return None if z is None else np.rint(z[:5] / step).astype(np.int64)


deal = Deal(2, 3, "block")
SHAPE = structure(deal.ring).astype(np.int64)
for takers, kind in (([], "control"), ([1], "control"), ([1, 2], "play")):
    report(kind, f"signers {takers} take the block: ok from six attempts, then a forgery", forges(deal.pk, opening_key(deal, takers)))
    report(kind, f"signers {takers} take the block: s1 from two attempts, then a forgery", forges(deal.pk, signing_key(deal, takers)))
