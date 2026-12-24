#!/usr/bin/env python3
# python3 attacks-pingo-split-open.py            (about five minutes on four cores)
# The last two rows of Table 4 of proofs/pingo-coin.md. The engine is that of variants/_shared_coin.py, with the field
# of its check cut from 32 bytes to 3 or 4, and with one more rule that can be left out: the last digest in the labels
# of Verdict, which then read the digest before Open. The coordinator flips the top bit of one d. With f cheaters it
# sends each honest signer another x at Open, in pairs that keep the hidden part of Y out of the sum, and searches by
# a tree of lists (Wagner, 2002) for values under which the hidden piece of each blind cancels. The search is measured
# at two sizes, and its rule is carried to 256 bits. Part 2 counts the bits that fix Y.
import copy
import types
from math import log2
from multiprocessing import Pool
from pathlib import Path

import numpy as np

SOURCE = (Path(__file__).resolve().parent.parent / "variants" / "_shared_coin.py").read_text()
TAILS = {3: "{0: 3, 1: 1}", 4: "{0: 7, 1: 1, 3: 1}", 32: "{0: 4, 1: 2, 3: 1}"}  # the low terms of an irreducible polynomial over GF(2^8)


def engine(D):
    text = SOURCE
    for old, new in (
        ("TAIL = {0: 4, 1: 2, 3: 1}", f"D, TAIL = {D}, {TAILS[D]}"), ("np.eye(1, 32,", "np.eye(1, D,"), ("(63,) if", "(2 * D - 1,) if"),
        ("+ (63,)", "+ (2 * D - 1,)"), ("range(32):", "range(D):"), ("i:i + 32] ^= xor(p.reshape(-1, 32))", "i:i + D] ^= xor(p.reshape(-1, D))"),
        ("range(62, 31, -1)", "range(2 * D - 2, D - 1, -1)"), ("k - 32 + d", "k - D + d"), ("out[..., :32]", "out[..., :D]"),
        ("size=32 * n), np.uint8).reshape(n, 32)", "size=D * n), np.uint8).reshape(n, D)"),
        ('(x[:2].tobytes(), x[2:]))(field(n + 2, "chain", *label))', '(x[:32].tobytes(), x[32:32 + n]))(field(n + 32, "chain", *label))'),
        ("reshape(-1, K, 32)", "reshape(-1, K, D)"), ("len(v), 32), np.uint8)]).reshape(L, size, 32)", "len(v), D), np.uint8)]).reshape(L, size, D)"),
        ("    x = yield MUL[key.L[j], X[0]]", "    log.update(X=X[0], Y=Y[0], Z=Z, before=g)\n    x = yield MUL[key.L[j], X[0]]"),
        ("    name = lambda v, rule:", '    label = log["before"] if "digest" in drop else g\n    name = lambda v, rule:'),
        ('field(1, *a)[0], g, "blind"', 'field(1, *a)[0], label, "blind"'), ('"verdict", g, name', '"verdict", label, name'),
    ):
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    e = types.ModuleType("engine")
    exec(text, vars(e))
    z = np.eye(D, dtype=np.uint8)[1]  # Z to the power 256^D is Z, and Z lies in no smaller field
    assert (e.power(z, 256**D) == z).all() and all((e.power(z, 256**k) != z).any() for k in range(1, D) if D % k == 0)
    assert D != 4 or all(e.power(z ^ e.MUL[c, e.ONE], 256**4 - 1)[0] == 1 for c in range(256)) and e.power(e.power(z, 256**2) ^ z, 256**4 - 1)[0] == 1
    return e


def tree(lists, bits, size):
    """One index for each list such that the values add to zero, or None. Each level but the last clears log2(size) more bits."""
    lists, step, done = [(v, [np.arange(len(v))]) for v in lists], int(log2(size)), 0
    while len(lists) > 1:
        done, out = bits if len(lists) == 2 else done + step, []
        for (a, ia), (b, ib) in zip(lists[::2], lists[1::2]):
            order, low = np.argsort(b % 2**done), a % 2**done
            lo, hi = np.searchsorted(b[order] % 2**done, low), np.searchsorted(b[order] % 2**done, low, "right")
            x = np.repeat(np.arange(len(a)), hi - lo)
            y = order[np.arange(len(x)) - np.repeat(np.cumsum(hi - lo) - (hi - lo), hi - lo) + lo[x]]
            out.append((a[x] ^ b[y], [i[x] for i in ia] + [i[y] for i in ib]))
        lists = out
    return [int(i[0]) for i in lists[0][1]] if len(lists[0][0]) else None


def play(D, f, seed, size, drop):
    """Gives whether the search found values, whether all honest signers pass with a false d and unequal digests, and the calls."""
    e, calls = engine(D), {}
    T, MUL, INV, times, xor = 2 * f + 1, e.MUL, e.INV, e.times, e.xor
    C, honest, shape = tuple(range(1, f + 1)), range(f + 1, T + 1), (1, ((T, 1, 2),), 12, 21)
    key = e.Key(T, f, seed)
    known = copy.copy(key)  # all that the cheaters hold
    known.sets, known.pairs = {U: s for U, s in key.sets.items() if U != C}, {p: s for p, s in key.pairs.items() if set(p) & set(C)}
    parts = {j: {} for j in (0, *honest)}  # the known part of each honest point and of the value
    shadow = {j: e.signer(known, j, ("pool", False), *shape, drop=("pads", "length"), log=parts[j]) for j in parts}
    [next(p) for p in shadow.values()]
    phi, L, at = {j: key.phi[C, j] for j in honest}, key.L, {}

    def move(r, reply, sent, logs):
        if r == e.ROUNDS:
            reply.update({j: x ^ 1 for j, x in reply.items()})
        if r == "verdict" and at:
            label = lambda j: at["before"] if drop else at["digest"][j]
            blind = lambda j, v: known.point(j, lambda *a: e.field(1, *a)[0], label(j), "blind", v)
            pads = lambda v: xor([known.pad(j, lambda *a: e.field(1, *a)[0], "verdict", label(j), v, peers=C) for j in honest])
            fixed = lambda v: xor([MUL[L[j], times(blind(j, v), at["rest"][j])] for j in honest])
            slope = lambda v: xor([MUL[MUL[L[j], phi[j]], times(blind(j, v), at["moved"][j])] for j in honest])
            hidden = times(xor([sent[j][1] for j in honest]) ^ pads(1) ^ fixed(1), e.power(slope(1), 256**e.D - 2))  # from the sum toward cheater 1
            for v in honest:
                reply[v] = fixed(v) ^ times(slope(v), hidden) ^ pads(v) ^ xor([sent[j][v] for j in honest if j != v])
        elif r != "verdict" and "X" in parts[0]:  # Open: the true x is X, and the error of the claim is public
            X, g, error = reply[T], parts[0]["before"], parts[0]["weight"][-1, 0]
            for blocks, zeta in parts[0]["coins"]:
                error = times(error, e.basis(2 * blocks - 1, zeta)[0])
            part, lines = parts, e.field(-(-size // 255), "tries", seed)  # whole lines over GF(2^8), so that one call serves all signers
            s = MUL[np.arange(1, 256)[:, None, None], lines].reshape(-1, e.D)
            coin = lambda x: calls[x.tobytes()] if x.tobytes() in calls else calls.setdefault(x.tobytes(), e.link(1, "open", g, x)[1][0])
            spare = error ^ times(X, part[0]["Y"]) ^ part[0]["Z"]

            def row(j, s):
                moved = MUL[INV[MUL[L[j], MUL[phi[j], phi[j]]]], s]
                gamma = np.array([coin(x) for x in X ^ moved])
                rest = times(gamma, part[j]["X"] ^ MUL[phi[j], X ^ part[0]["X"]] ^ X ^ moved) ^ times(X ^ moved, part[j]["Y"][None]) ^ part[j]["Z"] ^ MUL[phi[j], spare]
                return moved, rest
            rows = {j: row(j, s) for j in honest}
            number = lambda v: v.astype(np.int64) @ 256**np.arange(e.D)
            pair = lambda j: number(MUL[MUL[L[j], phi[j]], rows[j][1]] ^ MUL[MUL[L[j + 1], phi[j + 1]], rows[j + 1][1]])
            found = tree([pair(j) for j in honest[::2]], 8 * e.D, len(s) / 1.3)
            if found:
                n = {j: found[(j - f - 1) // 2] for j in honest}
                reply.update({j: X ^ rows[j][0][n[j]] for j in honest})
                at.update(moved={j: rows[j][0][n[j]] for j in honest}, rest={j: rows[j][1][n[j]] for j in honest}, before=g,
                          digest={j: e.link(1, "open", g, reply[j])[0] for j in honest})
        elif r != "verdict":
            [p.send(reply[T]) for p in shadow.values()]
    out = e.run(key, "pool", *shape, drop=("digest",) * drop, move=move)[0]
    true = sum(int(x[0]) << name[1] for name, x in e.clear(key, "pool", *shape)[0].items() if name[0] == "s")
    return bool(at), all(out[j][0] and out[j][1][0] != true for j in honest) and len({out[j][2] for j in honest}) > 1, len(calls)


print("1. The labels of Verdict lack the last digest. Pairs of honest signers give 2^a lists, each of 2^(bits / (a + 1)) values")
size = lambda f, D: round(1.5 * 2**(8 * D / log2(f + 1)))
cases = ((7, 3, 3), (7, 4, 3), (3, 3, 8), (3, 4, 4))
runs = [(D, f, seed, size(f, D), drop) for f, D, n in cases for drop in (True, False) for seed in range(n if drop else 2)]
runs += [(4, 7, seed, size(7, 4) // 8, True) for seed in range(2)] + [(3, 3, seed, size(3, 3) // 8, True) for seed in range(8)]
with Pool(4) as pool:
    ends = dict(zip(runs, pool.starmap(play, runs, 1)))
for f, D, n in cases:
    out, under = ([ends[D, f, seed, size(f, D), drop] for seed in range(n if drop else 2)] for drop in (True, False))
    print(f"   {f + 1} honest signers, {8 * D} bits, 2^{log2(out[0][2]):.1f} calls: found in {sum(x[0] for x in out)} of {n} runs, all pass with a false d"
          f" and unequal digests in {sum(x[1] for x in out)}; under the rule found in {sum(x[0] for x in under)} of 2, pass in {sum(x[1] for x in under)}")
    assert all(x[0] == x[1] for x in out) and any(x[0] for x in under) and not any(x[1] for x in under)
print(f"   control, shorter lists: found in {sum(ends[r][0] for r in runs[-10:-8])} of 2 runs with eight honest signers at 32 bits and 2^{log2(ends[runs[-9]][2]):.1f} calls,"
      f" and in {sum(ends[r][0] for r in runs[-8:])} of 8 with four at 24 bits and 2^{log2(ends[runs[-1]][2]):.1f} calls")
for honest, a in ((4, 1), (8, 2)):
    print(f"   at 256 bits and {honest} honest signers: 2^{256 / (a + 1):.0f} calls, each used at all {honest} signers (scaled)")

print("2. A guess of Y in a pool of one attempt with one honest active signer: the right factors of all products, given d")
e = engine(32)
for chain, far in ((12, 21), (14, 22)):
    first, K = [47 * t + 4 + s for t in range(2) for s in (0, 8, 16, 25, 34)] + [94], 2**11  # the first bits of the ten blocks and of the chain
    classes = []
    for seed in range(10):
        fair = np.tile(e.bits((94 + chain, 1), "setting", seed) * (seed > 0), K) if seed < 9 else e.bits((94 + chain, K), "all")
        fair[first] = np.arange(K) >> np.arange(11)[:, None] & 1

        def right(honest):
            key = types.SimpleNamespace(T=3, point=lambda *a, without, sets: (np.broadcast_to(honest if without == 3 else 77 * without, K) >> np.arange(13)[:, None] & 1).astype(np.uint8))
            w, shown, out = e.inputs(key, 0, 0, K, ((1, 2, 3),), chain, fair=fair), [], []
            for r in range(1, e.ROUNDS + 1):
                for name, products, linear, masked in e.circuit(w, r, ((1, 2, 3),), chain, far, shown):
                    w[name] = e.xor([e.MUL[x, y] for x, y in products] + [linear])
                    shown += [] if masked else [w[name]]
                    out += [y for _, y in products]
            return sum(b.astype(int) << l for l, b in enumerate(shown)), np.array(out)
        d, Y = right((999 - right(0)[0]) % 8192)  # the honest mask that gives d = 999
        assert (d == 999).all()
        classes.append(np.unique(Y, axis=1, return_counts=True)[1].max())
    direct = [n for n, row in enumerate(fair) if (Y == row).all(axis=1).any()]  # in the last setting all bits vary
    assert len(direct) == 81 + chain and not set(direct) & set(first) and all(len(set(thr)) == 16 for thr, *_ in e.TABLES)
    print(f"   n_E = {chain}: {len(direct)} fair bits are right factors, and the thresholds fix two more; with these all zero, {classes[0]} of the 2^11 values"
          f" of the others share one list of right factors, and no more in ten settings: a guess has the chance 2^-{94 + chain - log2(max(classes)):.0f}")
    assert classes[0] == max(classes) == 2**10  # the first bit of the chain always shows in E_8 to E_11, since far / 256 is not 16
