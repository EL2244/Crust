"""Frazil on ML-DSA-44 and ML-DSA-87 under one copied signer (proofs/other-sets-frazil.md, section 5).

Run:  python3 randomness-frazil-other-sets.py   (under a minute)

Four holders, of which three sign and holder 1 cheats. An attempt passes on the signers 1, 2 and 3, and the adversary holds a copy of holder 2 from before this list, in the first play from after its approval.
In the first play the copy answers the same list alone, on a false coin. The keys that have shown open its body, and T - f such bodies give s1, on one approved message and one release.
In the second the copy signs another approved message with 1 and 4, who still holds the attempt as free, and two responses on one nonce give s1.
The key must sign a new message under the stock verifier of the set. In the controls holder 2 is the one process, which refuses even on a new approval.
The play runs on the parties of ../variants/sets_frazil_inputs.py, whose head names the ideal parts.
"""
import copy
import importlib
import sys
from pathlib import Path

import cryptography  # noqa: F401 (the toy needs these)
import mpmath  # noqa: F401
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_sets_frazil_desk")).items() if not k.startswith("_")})
F, BASE = importlib.import_module("_fips204"), importlib.import_module("_moulin_tables")


def over(v, c):
    by = np.array([pow(int(x), Q - 2, Q) for x in F.ntt(c)])
    return centre(F.intt(F.ntt(v.reshape(-1, 256)) * by % Q), Q).ravel()


def forges(W, s1):
    """Whether this s1 signs a new message, with hints from public values."""
    S, pub, rng = W.C.S, W.pub, np.random.default_rng(5)
    mu = pub.mu(b"", b"never approved")
    for _ in range(2000 if abs(s1).max() <= S.ETA else 0):
        y = rng.integers(1 - S.G1, S.G1, len(s1))
        w1 = S.high_bits(pub.mul(y))
        ct = S.challenge(mu, w1)
        c = S.sample_in_ball(ct)
        z = y + times(c, s1)
        h = S.high_bits((pub.mul(z) - times_q(c, pub.t1 << 13)) % Q) != w1
        if h.sum() <= S.OMEGA and abs(z).max() < S.G1 - S.BETA and pub.verify(b"", b"never approved", S.sig_encode(ct, z, h.reshape(-1, 256))):
            return True
    return False


def listed(c, msg, coin, pos, S):
    R = c.start(msg, coin, pos, S)
    return R if R and c.step(R, 1) and (c.C.form == 2 or c.step(R, 0)) and c.open(R, 0) else R and False


def point(C, d, body, chain, keeper, key, j):
    """The point of the response in a body of the first position."""
    data = xor(body, flow(len(body), "body", d, 0, flow(C.D, "keeper", chain, keeper) if keeper else chain))
    size = len(points(np.zeros(C.size[0] // 2, np.int64)))
    return unpoints(xor(data[-size:], flow(size, "lock", d, 0, j, key)))


def false_coin(col, form, seed, copied):
    """Gives the resumptions of one copy after which s1 signs, or what ended the play."""
    W = World(Net(seed), profile(col, form))
    c, C, S = Desk(W), W.C, (1, 2, 3)
    while True:
        (a,), kits, (coin,) = c.batch(1, 1, 1)
        keep, pos = {id(x): x for x in (W, W.net, W.pub, W.p[2].C)}, [(a, kits[0] if kits else None)]
        W.p[2].approve(ctx=b"", msg=b"one")
        snap = copy.deepcopy(W.p[2], dict(keep))
        W.p[2].ok.pop()      # the start below hands the true process this approval
        R = c.start(b"one", coin, pos, S)
        c.step(R, 1)
        told = R["next"]
        C.form == 2 or c.step(R, 0)
        opens = R["ch"][2], R["bodies"][0]["more"].get(2)
        if c.open(R, 0):
            break
        [p.forget() for p in W.p.values()]
    base, rows, right = point(C, R["d"], R["bodies"][0]["of"][2], *opens, R["keys"][0][2], 2), [], []
    for used in range(1, 5):
        p, kappa = copy.deepcopy(snap, dict(keep)) if copied else W.p[2], [used, 7]
        copied or p.approve(ctx=b"", msg=b"one")
        if p.start(S=S, coin=coin, pos=pos) is None:
            return "refused"
        pick, out = c.pick(R, 0, kappa), p.more(coin=coin, reply=kappa, count=1)
        d = flow(C.D, "step", R["d1"], kappa, 1, [(pick[2], pick[5])])
        if C.form == 3:
            out, d = p.more(coin=coin, reply=told, count=0), flow(C.D, "step", d, told, 0, [])
        gap, by, m = base - point(C, d, out["body"][0], *opens, R["keys"][0][2], 2), c.pick(R, 0)[3] - pick[3], 0
        for t, at in enumerate(C.lanes):
            w = lag(at, tuple(C.lanes), Q, 2)
            gap = (gap - w * times_q(by, lag(1, (at, 1), Q, 2) * W.p[1].disk["lanes"][t] % Q)[t::2]) % Q
            m = (m + w * lag(at, (at, 1), Q, 2) % Q * (BASE.rotations(by)[t::2] % Q)) % Q
        rows.append(m), right.append(gap.reshape(-1, 128).T)
        if used > 1 and forges(W, centre(BASE.solve(np.concatenate(rows[-2:]), np.concatenate(right[-2:])).T.ravel(), Q)):
            return used


def second_set(col, form, seed, copied):
    """Each batch leaves a copy. Gives the copies that are resumed until s1 signs, or what ended the play."""
    W = World(Net(seed), profile(col, form))
    c, used = Desk(W), 0
    for _ in range(40):
        (a,), kits, coins = c.batch(1, 2, 2)
        keep = {id(x): x for x in (W, W.net, W.pub, W.p[2].C)}
        twin, kit = copy.deepcopy(W.p[2], keep), lambda i: kits[i] if kits else None
        first = listed(c, b"one", coins[0], [(a, kit(0))], (1, 2, 3))
        if first:
            true, W.p[2], used = W.p[2], twin if copied else W.p[2], used + 1
            second = listed(c, b"two", coins[1], [(a, kit(1))], (1, 2, 4))
            W.p[2] = true
            if second is None:
                return "refused"
            if second and forges(W, over((first["core"][0] - second["core"][0]) % Q, c.pick(first, 0)[3] - c.pick(second, 0)[3])):
                return used
        [p.forget() for p in W.p.values()]


ok = []
for play, text in ((false_coin, "A false coin: resumptions of one copy"), (second_set, "A second signer set: copies that are resumed once each")):
    print(text + " until s1 signs, in three runs | with no copy")
    for col in COLS:
        for form in COLS[col][1] if COLS[col][0][0] != 65 else ():
            a, b = ([play(col, form, i, copied) for i in range(3)] for copied in (1, 0))
            ok.append((a == [2] * 3 if play is false_coin else all(type(x) is int and x < 9 for x in a)) and b == ["refused"] * 3)
            print(f"{'ok  ' if ok[-1] else 'FAIL'} ML-DSA-{COLS[col][0][0]}, {profile(col, form)['sizes']} sizes, {form} rounds: {a} | {b}", flush=True)
sys.exit(0 if all(ok) else 1)
