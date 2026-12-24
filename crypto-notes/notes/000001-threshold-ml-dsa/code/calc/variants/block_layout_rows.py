"""Layout, program, conditions and streams of a block in rows 0, 1 and 3 (proofs/block-sessions.md, sections 1 and 3 and the appendix).
Run: python3 block_layout_rows.py   (about two minutes, 1 GB)
Part 1 lays the block slot by slot and walks all formulas of its program, once on places alone and once with values. Part 2 computes the columns of Table 4.
Part 3 lists each stream that a value reads and tests that no two values meet. Controls return the printed figures of row 0, of a batch of 32 and of the engine over modules.
Planted changes must each fail. Logarithms are base 2."""
import copy
import sys
from fractions import Fraction
from importlib import import_module
from math import comb
from pathlib import Path

import mpmath as mp
import numpy as np

import _block_walk as W

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "moulin"))
B, EF, EL, EM = (import_module(m) for m in ("block", "engine_figures", "engine_layouts", "engine_modules"))
L2, sm, width, chain, F, N = EF.L2, EF.sm, EF.width, B.chain, mp.mpf, 16384
good = True


def check(name, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", name)


def part1():
    print("Part 1, layout and program")
    short = W.Layout(99, 32, 2816 * 32, 21 * 2816 * 32)
    check("control: the batch of 32 has 167 ciphertexts and 176 pairs", (short.count, len(short.pairs)) == (167, 176))
    counts = {1: 5805993, 3: 8835 + 3315 * 238, 9: 2946, 10: 2946, 12: 1340800, 13: 554 * 238, 14: 320 * 238, 17: 2946, 18: 670208, 19: 2816 * 238, 20: 256 * 238, 21: 611 * 238,
              22: 234 * 238, 23: 476, 25: 121 * 238}
    for group, rows, caps, ties in ((6, "row 0, the control", (656, 728, Fraction(21, 5)), 135168), (21, "rows 1 and 3", (648, 728, Fraction(28, 5)), 33792)):
        lay = W.Layout(group)
        other = B.layout(238, group, W.LINES, W.POINTS + 2 * W.LINES)
        total, lower, upper = B.norm(lay.count, lay.pairs)
        print(f"{rows}: {lay.stacks[0]} full and {lay.stacks[1]} overflow stacks, {lay.count} ciphertexts, {len(lay.pairs)} pairs, row sum {total}, norm under {-int(-upper * 1000 // 1) / 1000}")
        check("  the pairs are those of block.py", (lay.count, lay.pairs, len(lay.copies)) == other)
        check("  L1': caps, no pair twice, norm", lay.count <= caps[0] and len(lay.pairs) <= caps[1] and len({tuple(sorted(p)) for p in lay.pairs}) == len(lay.pairs) and upper <= caps[2])
        check("  each copy slot meets one number of a mask", (lay.met[np.searchsorted(lay.copies, lay.copy)] == np.arange(2816)).all())
        for seed, scales in ((None, (5, 20)), (1, (5, 20)), (2, (6, 24)), (3, (4, 16))):
            s = W.walk(lay, seed, scales=scales)
            what = "on places" if seed is None else f"with values at the scales {scales}, {s.live} live attempts, variance within {abs(s.variance / 477308375200 - 1):.1%}"
            check(f"  L2 to L5 and items 1, 2, 4, 5 and 6 {what}" + "".join(f" [{b}]" for b in sorted(s.bad)), not s.bad)
        check(f"  the counts of Table 6 and item 4; {sum(s.count.values()) - s.count[1]:,} values in rounds 4 to 11 with no void attempt, {s.products:,} products read", s.count == dict(counts) | {11: ties})
    check(f"  row 3: {64 * lay.count:,} samples and {64 * len(lay.pairs):,} cut pairs, within 41,472 and 46,592", lay.count * 64 <= 41472 and len(lay.pairs) * 64 <= 46592)
    for plant in ("a point is also an own sign", "a source is a square mask", "a later key has no tie", "a bare mask carries a value", "the mask of a short sum serves twice",
                  "the mixer opens with the sums", "the nonces open with the mixer", "a copy carries another entry", "an attempt takes the slice of another",
                  "five more values open with no mask"):
        bad = W.walk(lay, 4 if "another" in plant else None, plant).bad
        check(f"  plant, {plant}: " + "; ".join(sorted(bad)), bad)
    for plant, pair in (("a mask has no pair with its copy", 9 * 21 + 3 * 6 + 62), ("a ciphertext of sources is not squared", -1)):
        cut = copy.copy(lay)
        cut.pairs = [p for p in lay.pairs if p != lay.pairs[pair]]
        bad = W.walk(cut).bad
        check(f"  plant, {plant}: " + "; ".join(sorted(bad)), bad)


def column(rows, pairs, norm, ym, pm, lg, pb, bits, mL, normals, p3=2**46 - 1103, wide=1, modules=False, iota="-73.8"):
    """The entries of a column of Table 4, and the conditions that fail. Conditions that read no cap, no norm and no changed constant are those of engine_figures.py and engine_modules.py."""
    c, k, two, bad = EF.constants(), EM.module_constants(), F(2), []
    P, p, norm, nz, hL, bL = c["P"], c["p"][:3] + [p3], F(norm), chain(16, 3), wide * c["hL"], wide * c["bL"]
    Q1, d, bdi = p[0] * p[1] * p[2] * p[3], 256 if modules else N, 22 * (182 if modules else 11586)
    hold = lambda name, ok: ok or bad.append(name)
    hold("primes", EF.is_prime(p3) and p3 % 32 == 17 and p3 > p[2] and len(set(p)) == 4)
    s2, t = (F("7.66111") * P) ** 2 + F(p[0]) ** 2 / 12, F("0.01596")
    ln, bph, lin = 128 * mp.sqrt(pb) / 5, mp.sqrt((1 + t) * rows * N * s2), mp.sqrt(rows * N) * P / 2
    lr, od, tt = ln + bph, norm / 2 * bdi * bph**2, norm / 2 * bdi * ln**2 + lin * ln
    hold("Lemma 5", 4 * ln <= Q1)
    hold("Tail", mp.e ** (-rows * N * (t - mp.log(1 + t)) / 2) + 8 * F("0.096") ** 2048 < two**-262)
    hold("od", od < mL)
    hold("lanes", tt + 128 * bL < F(Q1) / 2 and lr < F(Q1) / 2)
    eps = F(1) / (comb(128, 32) * 2**32) + (21 if modules else 3) * two ** F("-136.66") + 3 * F(p[2]) ** -4 + F(P) ** -3
    for w in (ym, pm, lg):
        sums = [sum(x * x for x in w[:i]) for i in range(1, len(w) + 1)]
        hold("growth", all(2 * b <= 47 * a or (2 * b - 47 * a) ** 2 < 2205 * a * a for a, b in zip(sums, sums[1:])))
    r = norm * bdi * lr
    hold("digit 0", lin / r < two ** (-30.8 if modules else -36) and 21 + 3 * (1 + lin / r) ** 2 < F("24.03"))
    prec = [op2 * P**2 / (width(w) ** 2 - F("6.25")) for op2, w in ((256 * rows * N, ym), (2 * d * lr**2, pm), (F("24.03") * r**2, lg))]
    for name, x, top in zip(("ym_1", "pm", "lg"), prec, ("0.0324", "0.0035", "0.0004")):
        hold("precision of " + name, x < F(top))
    s = F("4.2")
    if modules:
        rest, tri, g4, g5 = 8 * 256 * 8 * (128 + 129), 2080 * 256, 2 * (N + 128 * 78), 128 * 256 + 2752 * 256
        masks, small = 8256 * 256 + 45056 + g4 + g5, N + rest + 45056 + g4 + g5
        chains = [(256, 7), (19 * 256, 6), (tri, 13), (tri, 14), (tri, 14), (tri, 15)]
        groups = [(s, "0.0079", N, 6), (s, "0.0069", rest, 4), (s, "0.0039", 45056, 2), (s, "0.0035", g4, 1), (s, "0.0061", g5, 2)]
        hints, trap, centre = 256 * 21 + 4 * tri + masks, F("27.7"), N + rest + tri
        fails = (N * k["m_square"] + (tri - N) * k["m_cross"]) / F(k["hlk"]) + tri * k["m_noise"] / F(k["hfk"]) + F("3e-9")
    else:
        masks, small = 6144 + 4 * N + 2 * 5376 + 6144 + 2 * N, 8 * N + 2 * (6144 + 5376)
        chains = [(512, 6), (2 * N, 14), (2 * N, 16)]
        groups = [(s, "0.0073", 4 * N, 4), (s, "0.0039", 45056, 2), (s, "0.0035", 43520, 1)]
        hints, trap, centre, fails = 256 + 6 * N + 256 + 256 + 45056 + 43520, F("25.9"), 6 * N, 2 * N * F(c["mK"]) / c["hK"]
    chains += [(rows * N, 17), (pairs * N, len(pm)), (256, len(ym)), (24, len(lg)), (masks, 3)]
    groups, hints = groups + [(width(nz) / P, "0.0363", rows * N, 3)], hints + pairs * N + 24
    draws, adds = sum(a * b for a, b in chains), sum(a * (b - 1) for a, b in chains)
    iS = small * two ** F("-100.48") + draws * two ** F("-104.04") + adds * two ** F("-104.62")
    iH = hints * mp.log(1 + sm(F("2.5")))
    for sigma, spent, size, _ in groups:
        s0 = 1 / mp.sqrt(sigma**-2 + F(spent))
        sf = mp.sqrt(s0**2 - F("10.24"))
        iH += size * mp.log((1 + sm(F("3.2"))) * (1 + sm(sf)) / ((1 - sm(s0)) * (1 - sm(F("3.2") * sf / s0))))
    hold("iota", iS + iH < two ** F(iota))
    finite = sum((3 + n) * size for _, _, size, n in groups) + 2 * hints
    total = (17 * finite + 4 * (2**22 + 2) * two**trap) * two**-400
    hold("Lemma 10'", max(map(width, (ym, pm, lg))) < two**150 and max((rows + pairs) * N, centre) <= 2**normals and finite < 2**27 and total < two**-348)
    e2 = mp.gammainc(128, pb / (width(ym) ** 2 + rows * N * s2 / 2) / 2, mp.inf, regularized=True)
    hold("honest runs", e2 < two**-39 and pb < 4 ** (bits - 1) and 128 * od + 155 * sum(lg) + lin * bph + P < bL - hL + mL
         and (128 * 155 * sum(pm) + N * (128 * (155 * sum(nz) + p[0])) ** 2) / F(Q1) < two**-12)
    hold("refused words", max(1 - F(m) / 2 ** (m - 1).bit_length() for m in [P, 2 * hL] + p) <= F(7) / 16)
    up = lambda x, n=2: float(mp.ceil(x * 10**n) / 10**n)
    out = dict(od=up(L2(od)), len=up(L2(ln)), tt=up(L2(tt)), lanes=up(L2(tt + 128 * bL)), half=-up(-L2(F(Q1) / 2)), prec=tuple(up(x, 5) for x in prec), eps=up(L2(eps)), iS=up(L2(iS)), iota=up(L2(iS + iH)),
               finite=up(L2(finite)), sum=up(L2(total), 1), own=up(10**4 * (24 * F(mL) / hL + fails + e2)), counts=(small, draws, adds), digit0=up(L2(lin / r), 1), e2=up(L2(e2), 1), false=up(L2(256) + 2 * (bits + 7)))
    return out, bad


SHORT, ROW0 = dict(B.SHORT, iota="-75.78"), B.LONG
ROW1 = dict(B.LONG, rows=648, norm="5.6", mL=3 * 2**138, p3=2**48 - 527, wide=4)
ROW3 = dict(B.LONG, rows=648, norm="5.6", mL=2**134, pm=chain(45), lg=chain(51), modules=True, iota="-73.7")


def part2():
    print("Part 2, the columns of Table 4")
    check("the conditions of the ring engine and of the engine over modules hold as printed", not EF.report(EF.figures(EF.constants()), False) and all(x[3] is not False for x in EM.figures(EM.module_constants())))
    printed = [("control, batch of 32 on the ring", SHORT, (137.39, 70.23, 159.73, 162.48, 162.99, (0.03237, 0.0034, 0.00038), -130.74, -75.78, 24.57, 1.96)),
               ("control, batch of 32 over modules", dict(SHORT, mL=2**132, modules=True, iota="-75.19"), (131.39, 70.23, 153.74, 162.26, 162.99, None, -130.37, -75.2, 26.01, 1.89)),
               ("control, row 0", ROW0, (139.03, 71.18, 161.39, 162.89, 162.99, (0.03163, 0.00261, 0.00011), -130.74, -73.86, 26.42, 4.10)),
               ("row 1", ROW1, (139.43, 71.18, 161.81, 164.50, 164.99, (0.03125, 0.00261, 0.00019), -130.74, -73.87, 26.41, 1.66)),
               ("row 3", ROW3, (133.44, 71.18, 155.81, 162.27, 162.99, (0.03125, 0.0002, 0.00001), -130.37, -73.71, 26.98, 1.97))]
    for name, form, want in printed:
        got, bad = column(**form)
        same = all(w is None or got[k] == w for k, w in zip(("od", "len", "tt", "lanes", "half", "prec", "eps", "iota", "finite", "own"), want))
        check(f"{name}: " + ", ".join(f"{k} {v}" for k, v in got.items()) + "".join(f" [{b}]" for b in bad), same and not bad)
    for name, form in (("row 0", ROW0), ("row 1", ROW1), ("row 3", ROW3)):
        got, bad = column(**dict(form, rows=176, pairs=192, norm=5))
        check(f"{name}: sessions within L1 meet all conditions on the constants of a block: lanes {got['lanes']}, half {got['half']}, iota {got['iota']}", not bad)
    for kind in ("key", "reshare"):
        count, pairs, _ = EL.keying(kind)
        upper = B.norm(count, pairs)[2]
        check(f"row 0: the layout '{kind}' has norm under {-int(-upper * 1000 // 1) / 1000}, within the caps of a block", upper <= Fraction(21, 5) and count <= 656 and len(pairs) <= 728)
    for name, form, plants in (("row 1", ROW1, dict(p3=2**46 - 1103, wide=8, mL=2**139, ym=chain(21, 4), pm=chain(45), lg=chain(51), normals=24, norm="8.5", rows=680, pairs=1200, bits=67)),
                               ("row 3", ROW3, dict(mL=2**133, ym=chain(21, 12), normals=24, norm="8.5", rows=680, pairs=760, pb=2**132))):
        for key, value in plants.items():
            bad = column(**dict(form, **{key: value}))[1]
            check(f"plant, {name}, {key}: " + "; ".join(bad), bad)


class Reads:
    """Each read is the input of one stream. Numbers are cut to 16 bits, as on the wire, and a clash is an input that two values read."""

    def __init__(s): s.names, s.keys = {}, []

    def add(s, head, k, k2=0, k3=0):
        k, k2, k3 = np.broadcast_arrays(*(np.asarray(x, np.int64) for x in (k, k2, k3)))
        s.keys.append((s.names.setdefault(head, len(s.names)) << 48 | (k & 0xFFFF) << 32 | (k2 & 0xFFFF) << 16 | k3 & 0xFFFF).ravel())

    def matrix(s, name, first, rows, columns, primes):
        s.add(("crs", name), first + np.arange(rows)[:, None, None], np.arange(columns)[:, None], np.array(primes))

    def result(s):
        keys = np.sort(np.concatenate(s.keys))
        return len(keys), int((keys[1:] == keys[:-1]).sum())


def streams(plant=None, long=False, drawn=None):
    """long: row 3 at 1,309 ciphertexts and 1,428 pairs, with A numbered by (j, 64 iota + b). drawn: another count of noise vectors and masks of pairs."""
    r, is_ = Reads(), lambda x: plant == x
    for row, cts, pairs in ((0, 656, 728), (1, 648, 728), (3, 1309, 1428) if long else (3, 648, 728)):
        name = lambda n: n + ("" if row == 0 or is_("names with no digit") else str(row))
        Q1, Q2, Q3 = (0, 1, 2, 3), (0, 1, 2), (1, 2)
        if row < 3:                                                                                  # the reference string, which all rows read from one oracle
            r.matrix(name("ct"), 0, cts, 1, Q1)
            for n, q in (("cm", Q1), ("ka", Q2), ("ca", Q3), ("cb", Q3)):
                r.matrix(name(n), 0, 1, 1, q)
            r.matrix(name("ae"), 0, 6, 6, Q3)
        else:
            if long and not is_("numbers by sample"):
                r.matrix(name("ct"), 0, cts, 64 * 64, Q1)
            else:
                r.matrix(name("ct"), 0, 64 * (1025 if is_("1,025 ciphertexts") else cts), 64, Q1)
            for n, rows, columns, q in (("ka", 64, 65, Q2), ("vp", 1376, 64, Q2), ("ae", 24, 24, Q3), ("ca", 64, 64, Q3), ("cb", 39, 64, Q3), ("cm", 39, 64, Q1)):
                r.matrix(name(n), 0, rows, columns, q)
        rows, columns = (128, 24) if row == 3 else (32, 6)
        for seeded in ("", " with a seed"):
            for i in range(128):
                r.matrix(name("w") + seeded, (32 if is_("the stride 32 for V") else rows) * i, rows, columns, Q3)
        lists = 21 if row == 3 else 3
        for form in ("u", "c"):                                                                      # one session of each kind and form, under keys and totals of its own
            for kind, last in (("key", 17), ("block", 11), ("move", 5)):
                at = (row, form, kind)
                gauss = lambda n, k: r.add(at + ("draw", n), 4 * np.asarray(k)[..., None] + np.arange(4))
                flat = lambda n, k: r.add(at + ("draw", n), 4 * np.asarray(k))
                own = "sk uk ck rk cn e2 e3 e4 e5".split() + (["uk" if is_("tk under the name uk") else "tk", "wk", "e6"] if row == 3 else [])
                for n in own:
                    gauss(n, [0, 1])
                for n in ("e0", "e1"):
                    gauss(n, 0)
                gauss("nz", np.arange(64 * cts if is_("noise by the number of a sample") and row == 3 else drawn or cts))
                gauss("pm", np.arange(drawn or pairs)), gauss("ym", np.arange(lists)), gauss("lane", 0), gauss("lk", [0, 2]), gauss("fk", [0, 2])
                flat("gm", 0), flat("lane-interval", 0), flat("lk", 1), flat("fk", 1)
                if form == "u":
                    flat("hm", np.arange(drawn or pairs))
                r.add(at + ("toss", 1), np.arange(1, lists + 1)[:, None], np.arange(256))
                if kind == "block":
                    r.add(at + ("toss", 1), (4 if is_("public signs from stream 4 on") else 1 if is_("public signs from stream 1 on") else 64) + np.arange(18))
                for c in range(12):                                                                  # a third number counts the lists that one stream of weights serves
                    many = 19 if row == 3 and c // 4 == 1 else 1
                    r.add(at + ("toss", 2), c, np.array((Q1, Q2, Q3)[c // 4])[:, None], np.arange(many) * (not is_("one set of weights for all lists")))
                r.add(at + ("toss", 2), 12 + np.arange(3)), r.add(at + ("toss", 3), 0)
                r.add(at + ("coins", "engine"), [1, 2, 3, last + 2]), r.add(at + ("coins", "piece"), [1, 2, 3, 4]), r.add(at + ("coins", "toss-rnd"), [1, 2, 3, 4])
                r.add(at + ("pad", "prep"), [2] + [4 if is_("the pad of carries under the number 4") else 3] * (form == "c") + list(range(4, last + 1)))
                if kind == "block":
                    a = np.arange(238) % (128 if is_("dithers by the number modulo 128") else 256)
                    r.add(at + ("coins", "dither"), 8 * a[:, None] + np.arange(8))
                    for label in ("load", "share", "nonce-pad", "check"):
                        r.add(at + ("pad", label), 0)
                else:
                    r.add(at + ("toss", 4), np.arange(1, 7)), r.add(at + ("coins", "kem"), np.arange(1, 257)), r.add(at + ("coins", "deal"), [0, 1]), r.add(at + ("draw", "wide"), np.arange(4))
    return r.result()


def part3():
    print("Part 3, streams")
    count, clashes = streams()
    check(f"no two of {count:,} reads in rows 0, 1 and 3 meet, with both forms of Multiply", clashes == 0)
    check("the public signs of a direction take 468,025 bytes, and each line and level has a bit of its own", 97 * 193 * 25 == 468025 and 193 <= 8 * 25)
    for plant in ("names with no digit", "the stride 32 for V", "1,025 ciphertexts", "tk under the name uk", "noise by the number of a sample", "public signs from stream 4 on",
                  "public signs from stream 1 on", "one set of weights for all lists", "the pad of carries under the number 4", "dithers by the number modulo 128"):
        clashes = streams(plant)[1]
        check(f"plant, {plant}: {clashes:,} clashes", clashes)
    count, clashes = streams(long=True)
    check(f"longer sessions in row 3, with A numbered by ciphertext: no two of {count:,} reads meet at 1,309 ciphertexts and 1,428 pairs, and no two draws at 16,384", clashes == 0 == streams(drawn=16384)[1])
    for name, clashes in (("numbers by sample at 1,309 ciphertexts", streams("numbers by sample", True)[1]), ("draws for 16,385 ciphertexts and pairs", streams(drawn=16385)[1])):
        check(f"plant, {name}: {clashes:,} clashes", clashes)


if __name__ == "__main__":
    part1()
    part2()
    part3()
    sys.exit(0 if good else 1)
