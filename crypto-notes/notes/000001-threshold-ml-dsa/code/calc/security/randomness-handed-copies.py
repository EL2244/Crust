"""Nonces handed on (ideas/test-hidden/handed-nonces.md, Limitations): a signer that is restored with its memory, and an active party that is copied before it commits (step 7 of the model).

Run: python3 randomness-handed-copies.py   (about a minute on four cores)

The parties run at the sizes of ML-DSA-65, on stock teams, in three rounds and under all rules. Key generation, the set-up and the batches of kits are ideal,
and floats stand for the integer programs. A copy is a deep copy of a party's memory, and its application approves a list again or is restored with it.
The coordinator reads messages and the stores of the cheaters, and a judge reads the key. A forgery must pass OpenSSL's verifier.
"""
import copy
import importlib
import multiprocessing
import sys
from pathlib import Path

import numpy as np

from _mldsa65 import GAMMA1, apply, challenge, expand_a, finish, high, report, solve, unpack, zmul

sys.path.insert(1, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_handed_plays")).items() if not k.startswith("_")})

NEVER = b"never approved"


def twin(n, j): return copy.deepcopy(n.p[j], {id(n): n, id(n.R): n.R})
def centred(x, m): return (x + m // 2) % m - m // 2


def forges(n, kid, s1):
    """Signs from s1 and the public key alone."""
    pk, rng, s1 = n.key[kid]["pk"], np.random.default_rng(0), s1.reshape(5, 256)
    A, t1 = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(6, 256)
    for _ in range(300 * bool(abs(s1).max() < 5000)):
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (5, 256)) // 2
        w1 = high(apply(A, y))
        ct, c = challenge(message_hash(pk, b"", NEVER), w1)
        if sig := finish(A, t1, w1, ct, c, y + zmul(c, s1)):
            return n.R.verify(n.key[kid], b"", NEVER, sig)
    return False


def two_sets(seed, restore):
    """3 of 4, where two signer sets meet in the cheater 1 and in party 3. After lists for the first set, party 3 is restored once, and the released attempts are listed for the second."""
    n = World(seed)
    st = Stock(n, four(n, True), 16)
    old, first = twin(n, 3), [(x, st.sign((1, 2, 3), [x])) for x in st.free]
    n.p[3] = old if restore else n.p[3]
    for x, a in first:
        for (_, z, c, _), (_, y, d, _) in [(u, v) for u in a.opened for v in st.sign((1, 3, 4), [x]).opened]:
            return forges(n, st.kid, n.R.solve(z - y, c - d).astype(np.int64))
    return False


def replays(seed, j, restore=True, passed=True):
    """5 of 7 beside the cheaters 1 and 2. After one list, party j alone gets the list again, each time with another false coin and so another challenge.
    It answers under keys that the release has shown. Gives the number of replays after which linear algebra modulo p1 found the key, or 0."""
    n = World(seed).start(7, (1, 2), "5 of 7, 3 stock teams", True)
    kid, S, A, R = n.born(5, 2, ((1, 4, 7), (2, 5), (3, 6))), (1, 2, 3, 4, 5), (3, 4, 5), n.R
    st = Stock(n, kid, 16, A)
    for x in st.free:
        old, r = twin(n, j), st.sign(S, [x], run=0)
        r.start(), r.go(1), r.go(0)
        if bool(r.opened) == passed:
            break
        r.settle()
    assert bool(r.opened) == passed
    su, pid, lanes, size, q = n.p[1].beside[kid], x[0], 3, 8 * -(-R.n1 // 3), R.p1
    chain = Hs("chain", r.d1, j, sum(o["xi"][j][0] for o in r.got["next"].values()) % P0)
    chain = Hs("chain", chain, list(r.keep[j])) if j in r.keep else chain
    known = {U: sum(R.crt("share", k, su, U, pid, i) for i in A if i not in U) % q for U, k in n.su[su]["known"].items()}
    scale = lambda U, t: weight(tuple(-1 - u for u in range(lanes) if u != t), -1 - t, j, q) * weight(U, -1 - t, j, q) % q
    packed = lambda v, U: sum(scale(U, t) * np.concatenate([v % q, 0 * v[:lanes]])[t::lanes][:size // 8] % q for t in range(lanes)) % q
    first, c0, rows, sides = np.frombuffer(r.early[0][j], np.int64) % R.pp, r.pk[0]["c"], [], []
    for count in range(1, 6):
        p = n.p[j] = copy.deepcopy(old, {id(n): n, id(R): R}) if restore else n.p[j]
        kappa = [count, 0]
        pick = choose(R, r.rec, r.mu, n.item[x]["w"], kappa, r.d1, 0, None)
        if not (p.list(**r.sent["list"][j]) and p.next(lid=r.d1, n=2, reply=kappa, count=1)):
            return 0
        body = p.next(lid=r.d1, n=3, reply=[0], count=0)["body"][0]
        d = Hs("step", Hs("step", r.d1, kappa, 1, [(pick["ct"], pick["plus"])]), [0], 0, [])
        text = xor(body, Hs("body", d, 0, chain, size=32 * len(S) + size + 8)[:len(body)])
        point = np.frombuffer(xor(text[32 * len(S):], Hs("lock", d, 0, j, r.key[0][j], size=size + 8)[:size]), np.int64) % R.pp
        moved = pick["c"] - c0
        rows.append(packed(np.kron(np.eye(5, dtype=np.int64), R.circ(moved)), (1, 2)))
        sides.append(point - first - sum(packed(R.times(moved, v), U) for U, v in known.items() if j not in U))
        hidden = solve(np.concatenate(rows), np.concatenate(sides), q)[0] if count >= lanes else None
        if hidden is not None:
            s1 = centred(n.item[x]["hat"] + hidden + sum(known.values()), q)
            return count * bool((s1 == n.key[kid]["s"]).all() and forges(n, kid, s1))
    return 0


def copied(same):
    """3 of 4 with nobody corrupt. Party 2 and one copy from before step 7 run steps 7 and 8 on a pool of 64 attempts. The residues give the difference of the first parts of two nonces, and the cells that
    of the second parts up to a cell. The common latent cancels, so the differences are thin along the rest. Gives, by count of attempts, the median and the least cosine with the rest over all roots.
    In the control the judge hands over exact differences to the nonce of another attempt, which has another latent."""
    n = World(2)
    kid, R, K = four(n, True, ()), n.R, 64
    P = Pool(n, kid, (1, 2), K).run("ready")
    pid, other, both = P.pid[2], twin(n, 2), []
    P.commit()
    for p, out in ((n.p[2], P.got["commit"][2]), (other, other.commit(pid=pid))):
        sd = p.open(**P.bound(2) | dict(cms={1: b"", 2: out["cm"]}, flags={1: [0] * K, 2: out["flags"]}))["sd"]
        both.append((out["Y"], (out["cells"] - draw(2**R.cell, R.n2 * K, "commit", pid, 2, sd, "pad").reshape(K, -1)) % 2**R.cell))
    (Y, cells), (Z, more), scale, seen = *both, np.sqrt(R.var0 + 256), []
    for k in range(K):
        d1 = centred((Z[k] - Y[k]) * R.p1 * pow(R.p1, -1, R.p2), R.pp)
        d = np.concatenate([d1, centred((more[k] - cells[k]) * ((Q - 1) >> R.cell) - R.image(n.key[kid]["rho"], d1 % Q), Q)])
        seen.append(R.fft((d if same else n.truth[pid, k, 2][0] - n.truth[pid, (k + 1) % K, 2][1]).reshape(11, 256)) / scale)
    rest, out = n.p[2].part(kid, (1, 2))["x"] / scale, []
    for count in (16, 32, 64):
        v = np.array(seen[:count])
        least = np.linalg.eigh(np.einsum("akr,alr->rkl", v, v.conj()))[1][:, :, 0]
        cos = abs((least.T.conj() * rest).sum(0)) / np.sqrt((abs(rest)**2).sum(0))
        out.append((count, float(np.median(cos)), float(cos.min())))
    return out, n.p[2].commit(pid=pid) is None


if __name__ == "__main__":
    with multiprocessing.Pool(4) as work:
        cases = [(5, 5), (4, 3), (6, 3), (7, 4), (5, 5, False), (5, 5, True, False)]
        first, got, spans = work.starmap(two_sets, [(1, True), (1, False)]), work.starmap(replays, cases, 1), work.map(copied, (True, False))
    report("event", "3 of 4, party 3 restored once between lists for two signer sets", first[0], ("a forgery", "nothing"))
    report("control", "the same with no restore", first[1], ("a forgery", "nothing"))
    for (_, j), count in zip(cases[:4], got):
        report("event", "5 of 7 with f = 2, party %d (%s) restored after a release: %d replays and linear algebra" % (j, "a keeper" if j == 3 else "no keeper", count), count == 3, ("the key and a forgery", "nothing"))
    report("control", "the same with no restore, where the list is refused", got[4], ("the key", "nothing"))
    report("control", "restored to before a list that did not pass, so that the key of its lock has not shown", got[5], ("the key", "nothing"))
    for (rows, _), what in zip(spans, ("one copy before step 7", "nonces on two latents")):
        print("%s, cosine with the scaled rest, median and least over the roots:" % what, ", ".join("%d attempts %.3f, %.3f" % x for x in rows))
    report("event", "one copy, 64 attempts, no release", spans[0][0][-1][2] > 0.95, ("the span of the rest at each root", "nothing"))
    report("control", "differences of nonces on two latents", spans[1][0][-1][1] > 0.6, ("the span of the rest", "nothing"))
    report("control", "no copy: step 7 runs again", not spans[0][1], ("a second nonce", "refused"))
