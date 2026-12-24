#!/usr/bin/env python3
"""Serac beside second committees: a model of the host and the terms of proofs/second-committees-seeds.md.

Command: python3 calc/security/second-committees-serac.py   (from code/; exit code 0 if each case ends as wanted)

Part 1 searches all schedules of a dealt key K at 2 of 3. Holders 0 and 1 are honest, holder 2 is corrupt and knows the group.
A holder may store the sound set-up, a form that a false dealer plants under its own name, and a set-up with two lines of the adversary. X is an impostor's record under the same public key.
shown:  a true share stands beside keys that the adversary knows.
joined: a false share stands under the true kid beside the true keys.
forged: both holders can prepare, and one signs under K, for which nobody gives an approval.
Part 2 gives the terms, in base-2 logarithms.
"""
import sys
from collections import deque
from itertools import combinations
from math import ceil, log2

ok = True


def want(name, got, wanted):
    global ok
    ok &= got == wanted
    print(f"{name}: {got} {'ok' if got == wanted else 'WRONG'}")


RULES = ("dealer in kid", "erases after reports", "kid kept for life", "link key goes", "approval by kid", "approval goes with its record",
         "one record", "name in admit", "origin in admit", "digest fixes list", "dealer waits")


def search(*off):
    on = lambda r: r not in off
    # host: forms, records (kid, true share, admitted form), kids seen, approvals; then the name in the deal, reports, the dealer's fall
    start = ((frozenset(), frozenset(), frozenset(), frozenset()),) * 2 + (None, frozenset(), False)
    name = lambda h, f: {"sound": "n", "planted": "p", "stranger": f"m{h}"}[f]

    files = lambda kid: kid if on("approval by kid") else "tr"

    def steps(s):
        deal, reports, fell = s[2:]
        put = lambda h, x, *rest: tuple(x if i == h else s[i] for i in (0, 1)) + (rest or s[2:])
        for n in ("n", "p", "m0", "m1") if deal is None else ():
            if all(any(name(h, f) == n and f != "planted" for f in s[h][0]) for h in (0, 1)) or not on("dealer waits"):
                yield f"deal({n})", s[:2] + (n, reports, fell)
        if (reports == {0, 1} or deal and not on("erases after reports")) and not fell:
            yield "dealer falls", s[:2] + (deal, reports, "erased" if reports == {0, 1} and on("link key goes") else "with its key")
        for h in (0, 1):
            forms, recs, seen, appr = s[h]
            for f in ("sound", "planted", "stranger"):
                if f not in forms:
                    yield f"{h} stores {f}", put(h, (forms | {f}, recs, seen, appr))
            if deal is None:
                continue
            offers = [("K", True)] * (not fell) + [("K", False)] * (fell == "with its key" or not on("dealer in kid")) + [("X", False)]
            for kid, true in offers if not recs or not on("one record") else ():
                if kid not in (seen if on("kid kept for life") else {r[0] for r in recs}):
                    yield f"{h} takes {kid},{'true' if true else 'false'}", put(h, (forms, recs | {(kid, true, None)}, seen | {kid}, appr))
            for r in recs:
                for f in sorted(forms) if r[2] is None else ():
                    named = name(h, f) == deal or not on("name in admit") or r[0] == "X"
                    origin = f != "planted" or not on("origin in admit") or r[0] == "X"
                    digest = f != "stranger" or not on("digest fixes list") or r[0] == "X"
                    if named and origin and digest:
                        yield f"{h} admits {f} for {r[0]}", put(h, (forms, recs - {r} | {(r[0], r[1], f)}, seen, appr))
                if r[0] == "K" and r[2] and h not in reports:
                    yield f"{h} reports", put(h, s[h], deal, reports | {h}, fell)
                if r[0] == "K" and h in reports:
                    yield f"{h} loses its share", put(h, (forms, recs - {r}, seen, appr))
                if r[0] == "X" and r[2] == "stranger":
                    yield f"{h} approves for the stranger", put(h, (forms, recs, seen, appr | {files("X")}))
                if r[0] == "X":
                    yield f"{h} erases X", put(h, (forms, recs - {r}, seen, appr - {files("X")} if on("approval goes with its record") else appr))
                if r == ("K", True, "sound") and files("K") in appr:
                    yield f"{h} signs under K", put(h, (forms, recs, seen, appr | {"signed"}))

    def fails(s):
        out = [k for h in (0, 1) for kid, true, f in s[h][1] for k in (["shown"] * (true and f in ("planted", "stranger")) + ["joined"] * (kid == "K" and not true and f == "sound"))]
        if all(("K", True, "sound") in s[h][1] for h in (0, 1)) and any("signed" in s[h][3] for h in (0, 1)):
            out.append("forged")
        return out

    seen, todo, found = {start}, deque([(start, ())]), {}
    while todo:
        s, path = todo.popleft()
        for k in fails(s):
            found.setdefault(k, path)
        for step, t in steps(s):
            if t not in seen:
                seen.add(t)
                todo.append((t, path + (step,)))
    return len(seen), found


print("1. A model of the host")
FAILS = {("dealer in kid",): "joined", ("erases after reports",): "joined", ("kid kept for life", "link key goes"): "joined",
         ("approval by kid", "approval goes with its record"): "forged", ("approval by kid", "one record"): "forged",
         ("name in admit", "origin in admit"): "shown", ("name in admit", "digest fixes list"): "shown",
         ("origin in admit", "dealer waits"): "shown", ("digest fixes list", "dealer waits"): "shown"}
idle = 0
for off in [(), *combinations(RULES, 1), *combinations(RULES[2:], 2)]:
    n, found = search(*off)
    if len(off) == 2 and not found and off not in FAILS:
        idle += 1
        continue
    want(f"without {' and '.join(off) or 'nothing'}, {n} states, fails", sorted(found), [FAILS[off]] if off in FAILS else [])
    for k in sorted(found):
        print(f"    {k}: {'; '.join(found[k])}")
want("other pairs of the last nine rules, none of which fails", idle, 29)

q, P, DEL = 8380417, 330 * 2**17 * 8380417 + 1, -512.0
LQ, N_, NB, NS, QT, W, NU, A, T = log2(q), 100, 62, 67, 76, 2**20, 2**16, 67, log2(25)


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


root = lambda x, e: 2 * add(x, e / 2)
up = lambda x: "%.1f" % (ceil(min(0, x) * 10 - 1e-9) / 10)
theta = lambda Q, D: 2 * add(1 + (D + Q) / 2, N_ / 2)
col = lambda Q, D: 2 + 2 * add(1.5 + (D + Q) / 2, N_ / 2) + add(Q, N_) + DEL


def hc(eps, Q, D):
    s = add(Q, N_)
    g, lam = add(eps / 2, (log2(W * NU + 2) + s + DEL) / 2), (log2(NU + 1) + s + DEL) / 2
    a = add(1 + g + (D + Q) / 2, N_ + lam)
    one = 2 * add(a, add(N_ + eps, 1 + a + (N_ + eps) / 2) / 2)
    return min(one, 2 * add(log2(8 / 3) + 1 + g + (D + Q) / 2, 1 + log2(W + 3) / 2 + add(N_ + 2 * lam, N_ + eps) / 2))


def serac(a, enc, D, Q=128, outer=-1e9, drawn=False):
    """All oracle terms on quantum queries, for the count a, 2^enc ciphertexts and 2^outer processes of strangers."""
    s, th = add(Q, N_), theta(Q, D)
    call = log2(14) + add(-256, log2(3) - 256, -11 * LQ, -6 * log2(P))
    sw = s + NS + DEL
    luck = root(sw / 2, add(hc(call, Q, D), hc(-255, Q, D), hc(add(-11 * LQ, -256), Q, D), N_ + NS + DEL, sw))
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    kem = add(1.5 + u + enc / 2, 0.5 + v + enc / 2) if drawn else add(2 + u, 0.5 + add(1 + enc, outer + log2(24)) + v)
    x = add(kem, 1 + (D + Q - 11 * LQ) / 2)
    link = add(-9 * LQ, log2(q + 1) + 43 - 256)
    rest = add(col(Q, D), col(Q, D), th + DEL, QT - 251.9, log2(1.02) + NB + link, log2(a) + th - 256, T + A + th - 384, add(log2(5) + N_, 2 * enc, 1 + s + enc if drawn else -1e9) - 256)
    return add(luck, root(x, rest))


print("2. Terms among 25 holders, at 2^128 queries")
want("control, the printed figures at depth 2^40 and 2^64", [up(serac(5, log2(600), D)) for D in (40, 64)], ["-78.1", "-54.1"])
want("control, with no term for keys of 32 bytes the figure still fits", up(serac(1e-9, 0, 64)) == "-54.1", False)
for D in (40, 64):
    row = [up(serac(5 + 2 * 2**k * (k >= 0), 20.6, D)) for k in (-1, 0, 10, 20)]
    first = next(k for k in range(60) if serac(5 + 2 * 2**k, 20.6, D) > D + 128 - 225)
    print(f"   depth 2^{D}, 2^20.6 ciphertexts: keys of the first kind none, 1, 2^10, 2^20: {row}; past the search among challenges from 2^{first}")
for a, name in ((5, "second kind"), (5 + 2**11, "first kind, 2^10 keys"), (5 + 2**21, "first kind, 2^20 keys")):
    print(f"   depth 2^64, {name}: beside 2^32 and 2^64 outer processes {up(serac(a, 20.6, 64, outer=32))}, {up(min(0, serac(a, 20.6, 64, outer=64)))}; second form {up(serac(a, 20.6, 64, drawn=True))}")
print("   classical, 2^128 calls: a kind of key of 32 bytes", up(128 - 256), "; with a union over 2^20 keys in place of addresses", up(128 - 256 + 20))
print("   far end, 2Q 2^-167 for each key: one key", up(68 - 167 + 0.01), "; 2^10 keys", up(78 - 167 + 0.01), "; 2^20 keys", up(88 - 167 + 0.01))
print("   stops after the message under falls, Q_h 2^-250: summed over keys", up(128 - 250), "; with the index as a factor, 2^20 keys", up(148 - 250))
sys.exit(0 if ok else 1)
