"""Helped Gyre with certificates (ideas/across/certificates.md): parties take messages and make the tests whose outcomes are the certificates and debts that proofs/certificates.md defines.

Run: python3 certificates_inputs.py   (about three minutes)
The lines A to D play moves against the groups of rules A to D of ideas/across/certificates.md (task and names, preprocessing, loading and signing, the judge). The lines "rule" play further moves.
Each play runs under all rules, where it must fail, and with the named rules dropped. The lines "no play found" are moves that fail in both cases.
Real: tasks, names, run keys, dealings with pads, salts and hashes, roots, echoes, coins, the test of degree, step 4, kept shows, hand-off, corrections, lock, ask, replay, load, bindings, four rounds and the judge.
Ideal: key generation, message signatures, the circuit (a function of the helpers' seeds, with all of row 2 public in a void slot) and the batch check, which tests the shows on the points of honest helpers.
Simplifications: a joint sharing is the sum of all dealings, all dealings and lists of hashes leave in one round, a dealer's own point travels under a pad from its seed, a coin opens one sharing,
the test of degree has two rows over F_q, digests are flat lists of leaves, and a party owes a message if the coordinator waits for it or has refused its last one.
Honest runs at full size, and one play on the approval, sign for OpenSSL's verifier. The other plays run on four NTT indices and two polynomials, with two rows of MACs, the same modulus, a hash for the public test and an ideal verifier.
"""
import sys
from functools import partial as P

from _cert_plays_prep import *
from _cert_plays_sign import *

bad, count = [], dict(signed=0, released=0, attempts=0)
MOVED = {"two seeds": "A", "fresh key seed": "A", "locks of helpers": "B", "locks at the coordinator": "B", "salts from seed": "B", "pad for each tag": "B", "tag share for each tag": "B"}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def honest(net, N, T, k, S, Hs=None, n=None, ring="small", silent=(), **kw):
    """Two batches with a restart between them, three messages in each. Parties in silent make no test. Each signature must verify."""
    net.void, ok, made = {1}, True, 0
    g = Group(net, N, T, k, bad=silent, ring=ring, **kw)
    for i in range(2):
        r = g.run(S, Hs, n or 12 // k * k)
        r.ready()
        for u in range(3):
            M = b"message %d %d" % (i, u)
            out = r.go(lambda _: r.sign(M))
            ok &= r.end is None and all(RINGS[ring].verify(net, g.file["pub"], M, x) for x in (out or {}).values())
            made += bool(out)
            if ring == "full" and out:
                count.update(released=count["released"] + 1, signed=count["signed"] + RINGS[ring].verify(net, g.file["pub"], M, out[S[0]]))
        count["attempts"] += len(r.b.started) * (ring == "full")
        g.restart()
    return ok and made > 0 and not net.refused


def hints():
    """At full size, the hints against w1 on each accepted attempt of 40, for the true row 4 and for one value moved by 1."""
    R = RINGS["full"]
    key, pub = R.keygen(np.random.default_rng(0))
    X, D = R.circuit(pub, b"hints", (40,))
    out = []
    for i in range(40):
        w1 = R.w1(D[i], X[1][i])
        c = R.challenge(pub, b"m", w1)[1]
        psi = (X[2][i] + 8 * (c * key % Q).ravel()) % Q
        if R.test(pub, w1, c, psi, X[3][i]):
            out.append([int(R.response(pub, w1, c, psi, m)[1].sum()) for m in (X[4][i], X[4][i] ^ (np.arange(640) == 0))])
    return np.array(out).T


if __name__ == "__main__":
    runs = [P(honest, N=3, T=2, k=1, S=[1, 3]), P(honest, N=4, T=2, k=1, S=[1, 4], Hs=[2, 3, 4], width=1), P(honest, N=7, T=3, k=2, S=[2, 4, 7], echo="lists"),
            P(honest, N=6, T=2, k=2, S=[3, 4], Hs=[1, 2, 4, 5, 6], silent=[4]), P(honest, N=9, T=3, k=3, S=[1, 2, 9], width=1, silent=[1, 5]),
            P(honest, N=7, T=3, k=2, S=[1, 2, 3], ring="full"), P(honest, N=4, T=2, k=1, S=[1, 4], Hs=[2, 3, 4], ring="full", width=2), P(honest, N=9, T=3, k=3, S=[2, 5, 8], ring="full", width=1)]
    ruled = lambda part, rows: [(r, "%s: without %s; %s" % (part, r, text), plays) for r, text, plays in rows]
    late = lambda part: ruled(part, [x for x in TABLE_C if MOVED.get(x[0], "C") == part])
    tables = [TABLE_A + late("A"), TABLE_B + late("B"), late("C"), TABLE_D1 + ruled("D", TABLE_D2)]
    rules = sorted(RULES_PREP + RULES_SIGN, key=lambda x: int(x[1].split()[1][:-1]))
    controls(check, sum(tables, []) + rules, IDLE_PREP + IDLE_SIGN, runs + HONEST_PREP + HONEST_SIGN, World)
    check("full size: %(attempts)d attempts, %(released)d released, %(signed)d accepted by OpenSSL" % count, count["released"] == count["signed"] > 0)
    true, false = hints()
    check("full size: %d accepted attempts need %d to %d hints, and %d to %d with one false value in row 4, of at most 55" % (len(true), min(true), max(true), min(false), max(false)), max(true) <= 55 < min(false))
    print("plays: %d for the tables, %d for further rules" % (sum(len(x[2]) for x in sum(tables, [])), sum(len(x[2]) for x in rules)))
    print("rows: %d in A, %d in B, %d in C, %d in D; idle %d; runs %d, lies %d" % (*map(len, tables), len(IDLE_PREP + IDLE_SIGN), len(runs), len(HONEST_PREP + HONEST_SIGN)))
    print("all pass" if not bad else "FAILED")
    sys.exit(bool(bad))
