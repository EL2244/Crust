#!/usr/bin/env python3
"""What the signatures of Rime give away: several come from one session, and each shows where it was made.
Run: python3 attacks-rime-signatures.py      (it imports code/rime/reference; about three minutes on four cores)

Signers run the reference of suite 1 under all rules, and approve one Reveal for each session. The coordinator combines
each attempt that all signers accepted and keeps all signatures that the verifier of the package cryptography accepts.
Corrupt signers accept every attempt. Stock signatures come from the signer of FIPS 204 in the reference."""
from itertools import combinations
from math import exp, sqrt
from multiprocessing import Pool

from _rime_play import *

ROWS = [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]


class Eager(sign.Signer):
    def set_flags(self, s, nonces):
        super().set_flags(s, nonces)
        s.flags[list(nonces)] = 1
        return core.pack(s.flags, 1)


def once():
    """An application that approves one Reveal."""
    left = [True]
    return lambda *_: left.pop() if left else False


def signatures(job, words=None):
    """The number of attempts that all accepted in one session, and the signatures from them."""
    T, N, corrupt, n = job
    key = born(1, T, N)
    signers = {i: (Eager if i > T - corrupt else sign.Signer)(key.shares[i]) for i in range(1, T + 1)}
    words = words or {i: once() for i in signers}
    co = sign.Session(key.g, {i: x.offer(fresh(f"{job}/offer/{i}", 48)) for i, x in signers.items()})
    co.take_commitments({i: signers[i].commit(b, fresh(f"{job}/next/{i}", 48)) for i, b in co.commit_requests({i: fresh(f"{job}/salt/{i}") for i in signers}).items()})
    asks = co.sign_requests({i: signers[i].reveal(b, words[i]) for i, b in co.reveal_requests(b"", b"m").items()})
    z = [responses(key.P, signers[i].sign(b)) for i, b in asks.items()]
    ks = [k for k in z[0] if all(k in x for x in z)]
    sigs = [core.combine(key.g, co.picks[k], (co.picks[k].offset + sum(x[k] for x in z)) % q) for k in ks]
    return len(ks), {s for s in sigs if s and verifies(key.g, b"m", s)}


def twice():
    """Two sessions at 2 of 3 on one word of party 1, beside a corrupt party 2."""
    words = {1: once(), 2: yes}
    first = len(signatures((2, 3, 1, "first"), words)[1])
    try:
        return first, len(signatures((2, 3, 1, "second"), words)[1])
    except Abort as e:
        return first, str(e)


def square(sig): return float(np.mean((2**19 - core.unpack(sig[48:48 + 3200], 20)).astype(float)**2))      # the mean of z^2
def variance(T, N): return 32 * T * suites.params(suites.suite_of(1), T, N).places[0].V


if __name__ == "__main__":
    jobs = [(T, N, f, n) for T, N, f, count in ((5, 5, 0, 4), (4, 4, 0, 4), (3, 5, 0, 6), (3, 5, 2, 4), (3, 3, 0, 6), (2, 3, 0, 16), (2, 3, 1, 16), (2, 2, 0, 6)) for n in range(count)]
    out = dict(zip(jobs, Pool(4).map(signatures, jobs, 1)))
    print("Signatures on the approved message from one session")
    print("T of N | corrupt | sessions | accepted by all, mean | K / M^(T - f) | distinct signatures, mean | least and most")
    for T, N, f in ((2, 3, 0), (2, 3, 1), (3, 5, 0), (3, 5, 2), (5, 5, 0)):
        P, got = suites.params(suites.suite_of(1), T, N), [v for k, v in out.items() if k[:3] == (T, N, f)]
        expected, counts = P.K * exp(-P.places[0].lnMZ / P.places[0].Z * (T - f)), [len(s) for _, s in got]
        print(f"{T} of {N} | {f} | {len(got)} | {np.mean([a for a, _ in got]):.1f} | {expected:.1f} | {np.mean(counts):.1f} | {min(counts)}, {max(counts)}")
        assert 0.7 < np.mean([a for a, _ in got]) / expected < 1.3 and np.mean(counts) > 3
    first, second = twice()
    print(f"control, two sessions on one word at 2 of 3 beside one corrupt signer: {first} signatures from the first; the second ends ({second})")
    assert first > 1 and second == "not approved"

    made = {row: sorted(s for k, (_, sigs) in out.items() if k[:3] == (*row, 0) for s in sigs) for row in ((2, 2), (2, 3), (3, 3), (3, 5), (4, 4), (5, 5))}
    pk, sk = fips.keygen(65, fresh("stock key"))
    stock = [fips.sign(sk, b"", b"m", fresh(f"stock/{n}")) for n in range(20)]
    assert all(verifies(Record(pk=pk, P=born(1, 2, 2).P), b"m", s) for s in stock)
    line = 2**38 / 6
    print("\nOne signature: it is called Rime's if the mean of z^2 lies under 2^38 / 6, half of a stock signer's")
    print("Rime's signatures so called:", sum(square(s) < line for x in made.values() for s in x), "of", sum(map(len, made.values())))
    print("control, stock signatures so called:", sum(square(s) < line for s in stock), "of", len(stock))
    assert all(square(s) < line for x in made.values() for s in x) and not any(square(s) < line for s in stock)

    print("\nThe row: the mean of z^2 against 32 T V")
    print("T of N | signatures | mean / 10^10 | 32 T V / 10^10 | rows, of ten, within three deviations of this mean")
    spread, unit = [], sqrt(2 / 1280)
    for row, sigs in made.items():
        v = np.array([square(s) for s in sigs])
        spread += list(v / v.mean() - 1)
        near = [r for r in ROWS if abs(v.mean() / variance(*r) - 1) < 3 * unit / sqrt(len(v))]
        print(f"{row[0]} of {row[1]} | {len(v)} | {v.mean() / 1e10:.3f} | {variance(*row) / 1e10:.3f} |", ", ".join("%d of %d" % r for r in near))
        assert row in near and len(near) <= 3
    print(f"relative deviation of one signature's mean: {np.std(spread):.3f}, by the rule sqrt(2 / 1280): {unit:.3f}")
    assert 0.8 < np.std(spread) / unit < 1.2
    need = {pair: (6 * unit / (variance(*pair[1]) / variance(*pair[0]) - 1))**2 for pair in combinations(sorted(ROWS, key=lambda r: variance(*r)), 2)}
    print("scaled by this rule, pairs of rows, of 45, whose variances lie six deviations apart within 10, 100 and 1,000 signatures:",
          *(sum(n <= cap for n in need.values()) for cap in (10, 100, 1000)))
    assert sum(n <= 100 for n in need.values()) > 45 / 2
    print("the others:", "; ".join(f"{a[0]} of {a[1]} and {b[0]} of {b[1]}, 2^{np.log2(n):.0f}" for (a, b), n in need.items() if n > 1000))
