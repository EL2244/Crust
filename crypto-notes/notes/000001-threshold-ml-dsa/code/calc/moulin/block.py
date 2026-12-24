#!/usr/bin/env python3
"""Layout, conditions and bytes of one block per session on the ring of 164 bits (specs/moulin-block.md).

Run: python3 block.py
Part 1 lays the block slot by slot and bounds the norm of B from both sides in exact arithmetic. Part 2 tests each
condition of proofs/moulin-unaided-engine.md that reads the caps, the norm or a changed constant. Part 3 counts bytes. Each part
has a control on the batch of 32 attempts, and Parts 1 and 2 have plants that must fail. Logarithms are base 2. MB is 10^6 bytes.
"""
import hashlib
import re
from fractions import Fraction
from math import comb
from pathlib import Path

import mpmath as mp
import numpy as np

import costs
from _moulin import VOID
from counts import SIGNS, batch_openings
from engine_figures import L2, constants, sm, weights, width

N = 16384
POINTS, LINES, BLOCK = 97 * 193**2, 670400, 238


def tries(name):
    """Attempts for a signature by the number of signers, as variants/block_attempts.py finds them: lines, centred or 35 directions."""
    text = (Path(__file__).resolve().parent.parent / "variants" / "block_attempts.out").read_text()
    return {int(t): float(a) for t, a in re.findall(r"(\d+) ([\d.]+)", re.search(f"attempts, {name}: (.*)", text)[1])}


def layout(attempts, group, plain, sources, layers=1):
    """The rule of section 5.3 with one triple of copies for each group of full stacks, and so many twins of BySign a coordinate."""
    full, rows = (attempts + 2) // 12 + 1, [(np.arange(2946), 8838)]
    taken = np.zeros(N * (full + 2 + 429 * attempts // N), bool)
    starts = [N * ((a + 3) // 12) + 1363 * ((a + 3) % 12) for a in range(attempts)]
    for s in starts:
        rows += [(np.arange(s, s + 1067), 3201), (np.arange(s + 1067, s + 1107), 120), (np.arange(s + 1107, s + 1363), 768)]
    for places, _ in rows:
        taken[places] = True
    rows.append((np.flatnonzero(~taken)[:982], 2946))
    taken[rows[-1][0]] = True
    covers = np.flatnonzero(~taken)[:429 * attempts]
    taken[covers] = True
    wd = np.array([3] * full + [1] * max(0, covers[-1] // N + 1 - full))
    base = np.concatenate([[0], np.cumsum(3 + wd)])
    key = lambda p, l: N * (base[p // N] + l) + p % N
    mask = lambda p, g: N * (base[p // N] + 3 + g) + p % N
    cells = [key(p, l) for p, _ in rows + [(covers, 0)] for l in range(3)] + [mask(covers, 0)]
    cells += [mask(p[np.arange(m) // 3], np.arange(m) % 3) for p, m in rows]
    k = np.arange(2816)
    copies = np.unique([N * (base[-1] + 3 * (s // N // group) + k % 3) + (s + k // 3) % N for s in starts])
    first = base[-1] + 3 * -(-full // group)
    spare = np.flatnonzero(~taken[:N * len(wd)])
    place = np.repeat(spare, wd[spare // N])[:plain]
    side = np.concatenate([np.arange(w) for w in wd[spare // N]])[:plain]
    rest = np.arange(plain + layers * 2816 * attempts - len(place))
    left = np.concatenate([key(place, side), N * (first + 2 * (rest // N)) + rest % N])
    right = np.concatenate([mask(place, side), left[len(place):] + N])
    fixed = first + 2 * -(-len(rest) // N)
    used = np.bincount(np.concatenate(cells + [copies, left, right]), minlength=N * fixed)
    assert used.max() == 1, "a slot holds one value"
    used[np.flatnonzero(used == 0)[:2946]] = 1
    asked, need, have, squared = set(left[plain:] // N), sources + (764 + 1165) * attempts, 0, []
    for c in range(fixed):
        empty = N - int(used[N * c:N * (c + 1)].sum())
        if c in asked or (empty >= 5461 and have < need):
            squared.append(c)
            have += empty
    more = max(0, -(-(need - have) // N))
    pairs = [(base[s] + l, base[s] + 3 + g) for s in range(len(wd)) for g in range(wd[s]) for l in range(3)]
    pairs += [(base[s] + 3 + g, base[-1] + 3 * (s // group) + g) for s in range(full) for g in range(3)]
    pairs += [(c, c + 1) for c in range(first, fixed, 2)] + [(c, c) for c in squared + list(range(fixed, fixed + more))]
    return int(fixed + more), [(int(a), int(b)) for a, b in pairs], len(copies)


def norm(count, pairs):
    """The largest row sum of B^2, and exact bounds on the norm of B from a positive integer vector."""
    B = np.zeros((count, count), np.int64)
    for a, b in pairs:
        B[a, b] += 1
        B[b, a] += 1
    x, above = np.ones(count), np.linalg.eigvalsh(B.astype(float)).max() + 0.005
    v = [int(y * 10**6) for y in np.linalg.solve(above * np.eye(count) - B, x)]
    assert min(v) > 0
    image = [sum(int(B[i, j]) * v[j] for j in np.flatnonzero(B[i])) for i in range(count)]
    lower = Fraction(sum(a * b for a, b in zip(v, image)), sum(a * a for a in v))
    return int((B @ B.sum(1)).max()), lower, max(Fraction(a, b) for a, b in zip(image, v))


def chain(m, last=0):
    a = weights(m)
    return a + ([int(Fraction(last) * a[-1])] if last else [])


SHORT = dict(rows=176, pairs=192, norm=5, ym=chain(21, 4), pm=chain(45), lg=chain(51), pb=17 * 2**127, bits=67, mL=15 * 2**134, normals=24)
LONG = dict(rows=656, pairs=728, norm="4.2", ym=chain(22, "3/5"), pm=chain(45, 2), lg=chain(51, 3), pb=2**133, bits=68, mL=9 * 2**136, normals=26)


def conditions(rows, pairs, norm, ym, pm, lg, pb, bits, mL, normals):
    c, m, two, out = constants(), mp.mpf, mp.mpf(2), []
    P, p, n, norm = c["P"], c["p"], N, mp.mpf(norm)
    Q1, bdi, nz = p[0] * p[1] * p[2] * p[3], 22 * 11586, weights(16) + [3 * weights(16)[-1]]
    hold = lambda name, value, bound, log=True: out.append((name, L2(value) if log else value, L2(bound) if log else bound, value < bound))
    s2 = (m("7.66111") * P) ** 2 + m(p[0]) ** 2 / 12
    ln, bph, d = 128 * mp.sqrt(pb) / 5, mp.sqrt(m("1.01596") * rows * n * s2), m("0.01596")
    lr, lin = ln + bph, mp.sqrt(rows * n) * P / 2
    hold("Lemma 5: 4 len_1 under Q_1", 4 * ln, Q1)
    hold("Lemma 6: a long list of phases", mp.e ** (-rows * n * (d - mp.log(1 + d)) / 2) + 8 * m("0.096") ** 2048, two**-262)
    od = norm / 2 * bdi * bph**2
    hold("Lemma 6: od under m_L", od, mL)
    tt = norm / 2 * bdi * ln**2 + lin * ln
    hold("len_1; lr_1 under Q_1 / 2", lr, m(Q1) / 2)
    hold("Lemma 12, step 7: tt under Q_1 / 2", tt, m(Q1) / 2)
    hold("Lemma 12, step 7: tt + 128 b_L under Q_1 / 2", tt + 128 * c["bL"], m(Q1) / 2)
    eps = m(1) / (comb(128, 32) * 2**32) + 3 * two ** m("-136.66") + 3 * m(p[2]) ** -4 + m(P) ** -3
    hold("Lemma 12: epsilon_snd", eps, two ** m("-130.74"))
    for name, w in (("ym_1", ym), ("pm", pm), ("lg", lg)):
        # Each weight grows the norm by less than (7 + sqrt 45) / 2, whose square is (47 + 7 sqrt 45) / 2.
        sums = [sum(x * x for x in w[:i]) for i in range(1, len(w) + 1)]
        slack = min(2205 * a * a - (2 * b - 47 * a) ** 2 if 2 * b > 47 * a else 1 for a, b in zip(sums, sums[1:]))
        out.append(("Lemma 8(c): growth of " + name, mp.sqrt(max(m(b) / a for a, b in zip(sums, sums[1:]))), (7 + mp.sqrt(45)) / 2, slack > 0))
    r = norm * bdi * lr
    hold("Lemma 14(b): the part at digit 0, over r", lin / r, two**-36)
    precision = lambda op2, w: op2 * P**2 / (width(w) ** 2 - m("6.25"))
    hold("Lemma 14(c): precision of ym_1", precision(256 * rows * n, ym), m("0.0324"), False)
    hold("Lemma 14(c): precision of pm", precision(2 * n * lr**2, pm), m("0.0035"), False)
    hold("Lemma 14(c): precision of lg", precision(m("24.03") * r**2, lg), m("0.0004"), False)
    masks = 6144 + 4 * n + 2 * 5376 + 6144 + 2 * n
    chains = [(rows * n, 17), (pairs * n, len(pm)), (256, len(ym)), (256, 6), (256, 6), (24, len(lg)), (2 * n, 14), (2 * n, 16), (masks, 3)]
    draws, adds = sum(a * b for a, b in chains), sum(a * (b - 1) for a, b in chains)
    iS = (8 * n + 2 * (6144 + 5376)) * two ** m("-100.48") + draws * two ** m("-104.04") + adds * two ** m("-104.62")
    groups = [(width(nz) / P, "0.0363", rows * n, 256 + pairs * n + 24, 3), (m("4.2"), "0.0073", 4 * n, 6 * n + 256, 4),
              (m("4.2"), "0.0039", 45056, 256 + 45056, 2), (m("4.2"), "0.0035", 43520, 43520, 1)]
    iH = 0
    for sigma, total, size, hints, _ in groups:
        s0 = 1 / mp.sqrt(sigma**-2 + m(total))
        sf = mp.sqrt(s0**2 - m("10.24"))
        iH += hints * mp.log(1 + sm(m("2.5"))) + size * mp.log((1 + sm(m("3.2"))) * (1 + sm(sf)) / ((1 - sm(s0)) * (1 - sm(m("3.2") * sf / s0))))
    hold("table draws %d; iota_S" % draws, iS, two**-73)
    hold("iota_S + iota_H", iS + iH, two ** m("-73.8"))
    hold("the factor at 2^64 runs", mp.e ** (two**64 * (iS + iH)), m("1.0012"), False)
    hold("Lemma 10: the widest mask", max(map(width, (ym, pm, lg))), two**150)
    hold("Lemma 10: normals in a centre", (rows + pairs) * n, two**normals)
    finite = sum((3 + k) * size + 2 * hints for _, _, size, hints, k in groups)
    hold("Lemma 10: finite draws of a run", finite, two**27)
    hold("Lemma 10: the sum for a run", (17 * finite + 4 * (2**22 + 2) * two ** m("25.9")) * two**-400, two**-350)
    e2 = mp.gammainc(128, pb / (width(ym) ** 2 + rows * n * s2 / 2) / 2, mp.inf, regularized=True)
    hold("honest: the own test E2 fails, for normal noise", e2, two**-39)
    hold("honest: pr_1 fits its field", mp.sqrt(pb), two ** (bits - 1))
    hold("honest: E7 at 128 parties, for each party", 128 * od + 155 * sum(lg) + lin * bph + P, c["bL"] - c["hL"] + mL)
    hold("honest: 128 masks and a product, over Q_1", (128 * 155 * sum(pm) + n * (128 * (155 * sum(nz) + p[0])) ** 2) / m(Q1), two**-12)
    own = 24 * m(mL) / c["hL"] + 2 * n * m(c["mK"]) / c["hK"] + e2
    hold("honest: a party's own checks fail", own, m("0.0005"), False)
    return out, float(own)


def session(t, rows, pairs, opened, openings, attempts, bits):
    """Sent and received by one party, by the count of costs.py, with the first projection at this many bits."""
    costs.EXPECTED["here"] = (rows, pairs)
    up, key, products, first, response = costs.engine(t, "here", opened)
    c, wider = costs.HASHED, 32 * (bits - 67)
    return costs.add(costs.listed(t, 64 + 3 * c["toss"]), up, costs.echo(t, c["opening"]), key, products, (wider, wider),
                     costs.summed(openings), costs.final_check(t, c, first, response),
                     costs.summed(5895 + 768 * attempts * (1 - VOID)), costs.mac_check(t, c))


if __name__ == "__main__":
    print("Part 1, layout")
    control = layout(32, 99, 2816 * 32, 21 * 2816 * 32)
    assert (control[0], len(control[1]), norm(*control[:2])[0]) == (167, 176, 12), "control: the batch of 32"
    for group in (6, 21):
        count, pairs, copies = layout(BLOCK, group, LINES, POINTS + 2 * LINES)
        row, lower, upper = norm(count, pairs)
        fits = count <= 656 and len(pairs) <= 728 and len(set(pairs)) == len(pairs) and upper <= Fraction(21, 5)
        print(f"  a triple for each {group} stacks: {count} ciphertexts, {len(pairs)} pairs, {copies:,} ties of copies, row sum {row}, "
              f"norm from {int(lower * 100) / 100} to {-int(-upper * 1000 // 1) / 1000}:", "keeps" if fits else "exceeds", "the caps 656, 728 and 4.2")
        assert fits == (group == 6), "one triple is the plant"
        if group == 6:
            block = count, len(pairs), copies
            print("  SHA3-256 of the pairs, as two bytes for each number:", hashlib.sha3_256(b"".join(x.to_bytes(2, "little") for p in pairs for x in p)).hexdigest())
    print("Part 2, conditions: control, block, bound")
    (short, own_short), (long, own) = conditions(**SHORT), conditions(**LONG)
    for a, b in zip(short, long):
        print("  pass" if a[3] and b[3] else "  FAIL", b[0], "|", *(mp.nstr(x, 8) for x in (a[1], b[1], b[2])))
    assert all(x[3] for x in short + long)
    print("  the last weight of ym_1:", LONG["ym"][-1])
    plants = dict(rows=760, pairs=1200, norm="4.7", ym=chain(22), pm=chain(45), lg=chain(51), pb=2**134, bits=67, mL=2**139, normals=24)
    told = dict(norm="norm at 4.7", ym="ym with no last weight", pm="pm with no last weight", lg="lg with no last weight")
    more = [("ym on 21 weights and a last one 12 times larger", "ym", chain(21, 12)), ("ym of the batch of 32", "ym", chain(21, 4)), ("norm at 5.6", "norm", "5.6")]
    for label, name, value in [(told.get(name, name), name, value) for name, value in plants.items()] + more:
        bad = [x[0] for x in conditions(**dict(LONG, **{name: value}))[0] if not x[3]]
        assert bad, "a plant passes"
        print(f"  plant {label} fails: " + "; ".join(bad))
    print("Part 3, bytes")
    control = session(17, 167, 176, SIGNS * 32, batch_openings(32, 1 - VOID), 32, 67)
    assert abs(control[0] - costs.batch_run(17, 32, costs.HASHED)[0]) < 1, "control: the batch of 32"
    opened = POINTS + 2 * LINES + (2816 + 764) * BLOCK
    each = 3315 + 128 + 426 + 320 + 2816 + 256 + 611 + 234 + 2 + 121 * (1 - VOID)
    openings = 8835 + 3 * 2946 + block[2] + 2 * LINES + (2816 + each) * BLOCK
    print(f"  {opened:,} opened squares, {openings:,.0f} openings from round 4 on")
    online = costs.online(1)[0]
    for t in (2, 17, 67):
        attempts = tries("lines")[t]
        sent, got = session(t, *block[:2], opened, openings, BLOCK, 68)
        again = (1 - own) ** -t
        print(f"  {t} signers: a block sends {sent / 1e6:.2f} and receives {got / 1e6:.2f}; {100 - 100 / again:.2f}% of blocks end on an own check; "
              f"{BLOCK / attempts:.0f} signatures at {attempts} attempts; later signature {(sent * again * attempts / BLOCK + online * attempts * (1 - VOID)) / 1e6:.3f} "
              f"({(sent * attempts / BLOCK + online * attempts * (1 - VOID)) / 1e6:.3f} if none ends)")
    print(f"  128 signers: {100 - 100 * (1 - own) ** 128:.1f}% of blocks end on an own check")
    rounds = dict(zip(("upload", "joint key", "products"), costs.engine(17, "here", opened)[:3]))
    print("  at 17 signers, bytes sent in the engine's fields:", {k: v[0] + 32 * (k == "products") for k, v in rounds.items()})
