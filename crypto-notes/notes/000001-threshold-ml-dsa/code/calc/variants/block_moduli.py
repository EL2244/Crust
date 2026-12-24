#!/usr/bin/env python3
"""Room of the conditions of a block, and bits of the modulus Q_1 (proofs/block-sessions.md, sections 2, 3 and 8).

Run: python3 block_moduli.py
All conditions are those of block_layout_rows.py, engine_sizes.py, moulin/block.py and moulin/engine_modules.py. Part 1 prints how far each tight one holds. Part 2 follows a last weight that is too large.
Part 3 fits other moduli and longer sessions. It keeps the three precisions of Table 4 and the chance 2^-39 that the own E2 fails, takes the least masks under them, and gives the chance
that own checks then fail with no room left. Another split of the precisions or a looser E2 moves it by a few percent. Sessions longer than a block pass two printed counts of Theorem C',
iota and the 2^27 finite draws, so their lines give both and test iota against 2^-72.5. No proof is run for them. Controls return columns of Table 4, and planted changes must fail.
Logarithms are base 2, and rooms are rounded down.
"""
import sys
from fractions import Fraction

import mpmath as mp

import block_layout_rows as L
import engine_sizes as S

B, EF, EM, F, N, L2, width, two = L.B, L.EF, L.EM, mp.mpf, L.N, L.L2, L.width, mp.mpf(2)
BASE, good = EF.constants, True
E = BASE()
P, show, down = E["P"], lambda x, n=2: f"{float(x):.{n}f}", lambda x, n=3: f"{float(mp.floor(x * 10**n) / 10**n):.{n}f}"


def check(name, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", name)


def prime(bits):
    """The largest prime of 17 modulo 32 that gives Q_1 this many bits."""
    return next(x for x in range(2 ** (bits - 118) - 15, 0, -32) if EF.is_prime(x))


def column(hL, bL, **form):
    """block_layout_rows.column at other half-widths and bounds of the lanes."""
    EF.constants = lambda **over: BASE(hL=hL, bL=bL, **over)
    out = L.column(**dict(form, wide=1))
    EF.constants = BASE
    return out


def sizes(rows, norm, pb, lg, modules):
    """The bounds on od and tt, and what E7 asks of b_L - h_L + m_L."""
    norm, bdi, lin, ln = F(norm), 22 * (182 if modules else 11586), mp.sqrt(rows * N) * P / 2, 128 * mp.sqrt(pb) / 5
    bph = mp.sqrt(F("1.01596") * rows * N * ((F("7.66111") * P) ** 2 + F(E["p"][0]) ** 2 / 12))
    od = norm / 2 * bdi * bph**2
    return od, norm / 2 * bdi * ln**2 + lin * ln, 128 * od + 155 * sum(lg) + lin * bph + P, ln + bph, norm * bdi * (ln + bph)


def above(x, digits):
    """The least number of this many binary digits times a power of 2 that passes x."""
    e = int(mp.floor(L2(x))) - digits + 1
    return (int(mp.floor(x / two**e)) + 1) * 2**e


def spell(x):
    e = (x & -x).bit_length() - 1
    return f"{x >> e} 2^{e}"


def least(m, need):
    """The narrowest of Chain(m) and Chain(m; j a_m / 20) and of the longer chains whose squared width passes need, with a last weight under the next one."""
    for k in range(m, m + 4):
        for j in range(0, 137):
            if width(B.chain(k, Fraction(j, 20))) ** 2 - F("6.25") > need:
                return k, Fraction(j, 20)


def masks(rows, pairs, norm, modules):
    """The least masks and bounds of group 1 at these caps. The masks pm and lg are never shorter than those of a batch."""
    ym = least(21, 256 * rows * N * P**2 / F("0.0324"))
    var = width(B.chain(*ym)) ** 2 + rows * N * ((F("7.66111") * P) ** 2 + F(E["p"][0]) ** 2 / 12) / 2
    pb = above(2 * var * mp.findroot(lambda x: L2(mp.gammainc(128, x, mp.inf, regularized=True)) + 39, 220), 6)
    _, _, _, lr, r = sizes(rows, norm, pb, [0], modules)
    pm, lg = least(45, 2 * (256 if modules else N) * lr**2 * P**2 / F("0.0035")), least(51, F("24.03") * r**2 * P**2 / F("0.0004"))
    form = dict(rows=rows, pairs=pairs, norm=norm, ym=B.chain(*ym), pm=B.chain(*pm), lg=B.chain(*lg), pb=pb, bits=int(L2(mp.sqrt(pb))) + 2, normals=26, modules=modules, iota="-72.5")
    return form, "ym_1 Chain(%d; %s), pb_1 %s, pm Chain(%d; %s), lg Chain(%d; %s)" % (*ym, spell(pb), *pm, *lg)


def other(modules):
    """The chance that E4 fails at an honest party, which reads no cap."""
    k, tri = EM.module_constants(), EM.TRI * EM.D
    return (N * k["m_square"] + (tri - N) * k["m_cross"]) / F(k["hlk"]) + tri * k["m_noise"] / F(k["hfk"]) if modules else 2 * N * F(E["mK"]) / E["hK"]


def floor_rate(form, bits):
    """The chance that the own checks fail with m_L at the bound on od and no room in the lanes and in E7."""
    od, tt, seven, _, _ = sizes(form["rows"], form["norm"], form["pb"], form["lg"], form["modules"])
    hL = (F(E["p"][0] * E["p"][1] * E["p"][2] * prime(bits)) / 2 - tt) / 128 - seven + od
    return 24 * od / hL + other(form["modules"]) if hL > 0 else None


def tight(form, bits, rate=None):
    """Constants of six binary digits that keep this chance, or the h_L and b_L of a batch, and the room of the lanes."""
    od, tt, seven, _, _ = sizes(form["rows"], form["norm"], form["pb"], form["lg"], form["modules"])
    mL, hL, bL = above(od, 6), E["hL"], E["bL"]
    if rate:
        hL = above(24 * mL / (rate - other(form["modules"])), 6)
        hL = max(hL, 9 * 2 ** (hL.bit_length() - 4))      # a word of an interval mask is refused with 7/16 at most
        bL = above(seven + hL - mL, 6)
    got, bad = column(hL, bL, **dict(form, mL=mL, p3=prime(bits)))
    rest = got["sum"] <= -348 and (form["rows"] + form["pairs"]) * N <= 2**26 and max(width(form[k]) for k in ("ym", "pm", "lg")) < two**150
    bad = [b for b in bad if b != "Lemma 10'" or not (rest and got["finite"] > 27)]      # only the count of 2^27 draws is waived; the other centres read no cap
    room = L2(F(E["p"][0] * E["p"][1] * E["p"][2] * prime(bits)) / 2 / (tt + 128 * bL))
    return f"m_L {spell(mL)}, h_L {spell(hL)}, b_L {spell(bL)}: lanes {down(room)}, own checks {got['own']}e-4, iota {got['iota']}, finite draws {got['finite']}", bad


def part1():
    print("Part 1, room in bits")
    rooms = lambda form: {x[0]: L2(x[2] / x[1]) if "precision" in x[0] else x[2] - x[1] for x in B.conditions(**form)[0]}      # the other entries that are read are logarithms
    short, long = rooms(B.SHORT), rooms(B.LONG)
    print("row 0: " + ", ".join(f"{k} {down(long[k])}" for k in ("Lemma 14(c): precision of ym_1", "iota_S + iota_H", "Lemma 12, step 7: tt + 128 b_L under Q_1 / 2", "Lemma 6: od under m_L")))
    ym = lambda rows, w: L2(F("0.0324") * (width(w) ** 2 - F("6.25")) / (256 * rows * N * P**2))
    check(f"P under 45^8 by {down(L2(F(45) ** 8 / P), 4)}; the precision of ym_1 by {down(ym(176, B.SHORT['ym']), 4)} at 176 ciphertexts and {down(ym(648, B.LONG['ym']), 4)} at 648",
          abs(ym(176, B.SHORT["ym"]) - short["Lemma 14(c): precision of ym_1"]) < 1e-9)
    c, f = EM.module_constants(), {x[0]: x for x in EM.figures(EM.module_constants())}
    Q2, Q3, bker = E["p"][0] * E["p"][1] * E["p"][2], E["p"][1] * E["p"][2], 256 * E["bz"]
    sound = [("Lemma 4M, base", L2(F(c["base"]) / (128 * bker))), ("Lemma 4M, error", L2(F(c["Theta2"]) / (2**15 * c["bc"]))), ("Lemma 4M, value", L2(Q2) - f["log2 of the packed difference, against Q_2"][1])]
    sound += [("Lemma 12M, " + k, L2(F(top)) - f["log2 " + k][1]) for k, top in (("noise of the first level", F(E["Theta"]) / 2), ("value of the first level", F(Q3) / 2), ("noise of the second level", F(c["Theta2"]) / 2),
              ("entry of the second level", F(c["base"]) / 2), ("value of the second level", F(Q2) / 2), ("y", c["Ups"]), ("Upsilon x + y", Q2))]
    _, tt, _, _, _ = sizes(648, "5.6", L.ROW3["pb"], L.ROW3["lg"], True)
    sound += [("the lanes of a block", L2(F(Q2 * E["p"][3]) / 2 / (tt + 128 * E["bL"])))]
    check("rank 64, soundness: " + ", ".join(f"{k} {down(v)}" for k, v in sound) + f"; the least is {down(min(v for _, v in sound))}", min(v for _, v in sound) > 0)
    for row in (3, 2, 4):      # Lemma 4M reads constants that these rows share
        g = S.figures(*S.ROWS[row], S.BLOCK)[0]
        other_rows = dict(reading=g["reading"], y=L2(S.ROWS[row][1]["Ups"]) - g["y"], gap=L2(Q2) - g["gap"], lanes=L2(F(S.Q1) / 2) - g["lanes"])
        check(f"{'control, ' * (row == 3)}row {row}: least room of step 5 {down(other_rows['reading'])}, y {down(other_rows['y'])}, Upsilon x + y {down(other_rows['gap'])}, the lanes {down(other_rows['lanes'])}",
              min(other_rows.values()) > 0 and (row != 3 or abs(min(other_rows.values()) - min(v for _, v in sound)) < 1e-9))
    hints = sorted((L2(F(x[2]) / x[1]), k.split(":")[0]) for k, x in f.items() if "op^2" in k)
    print("rank 64, the tightest hints: " + ", ".join(f"{k} {down(v, 4)}" for v, k in hints[:5]) + "; sums: " + ", ".join(f"{k[5:]} {down(f[k][2] - f[k][1], 4)}" for k in ("log2 epsilon_snd", "log2 iota_S + iota_H")))
    small, draws, adds = L.column(**L.ROW3)[0]["counts"]
    print(f"row 3: iota_S under 2^-73.76 by {down(F('-73.76') - L2(small * two ** F('-100.48') + draws * two ** F('-104.04') + adds * two ** F('-104.62')), 5)}; "
          f"the hint on pairs reads 2^{show(L2((648 + 728) * N))} normals; a zero source ends a block with 2^{show(L2(F(B.POINTS + 2 * B.LINES + (2816 + 764) * 238) / P))}")


def part2():
    print("Part 2, a last weight of 12 a_21")
    grow = lambda w: mp.sqrt(F(sum(x * x for x in w)) / sum(x * x for x in w[:-1]))
    for name, w in (("control, a full step of the chain", B.chain(22)), ("12 a_21", B.chain(21, 12))):
        excess = L.sm(F("13.2") / grow(w))
        print(f"  {name}: the norm grows by {show(grow(w))}, the addition has excess 2^{show(L2(excess), 1)}, and 256 of them pass 1 at 2^{show(-L2(256 * excess), 1)} sessions")
    check("control: a full step stays within 2^-104.62, and 12 a_21 does not", L.sm(F("13.2") / grow(B.chain(22))) < two ** F("-104.62") < L.sm(F("13.2") / grow(B.chain(21, 12))))
    print(f"  the mask of Table 4 is {show(width(B.LONG['ym']) / width(B.SHORT['ym']))} times as wide as that of a batch, and 12 a_21 gives {show(width(B.chain(21, 12)) / width(B.SHORT['ym']))}")


def part3():
    print("Part 3, bits of Q_1")
    now = F(str(L.column(**L.SHORT)[0]["own"])) / 10**4
    for name, form, hL, bL, fits in (("control, row 1 at 166 bits", L.ROW1, 36 * 2**152, 76 * 2**151, True), ("control, row 0 at 164 bits", dict(L.ROW0, p3=prime(164)), E["hL"], E["bL"], True),
                                     ("row 1 at 165 bits, h_L 23 2^152, b_L 49 2^151", dict(L.ROW1, p3=prime(165)), 23 * 2**152, 49 * 2**151, True),
                                     ("row 1 at 165 bits, h_L and b_L twice those of a batch", dict(L.ROW1, p3=prime(165)), 2 * E["hL"], 2 * E["bL"], True),
                                     ("plant, row 1 at 165 bits", dict(L.ROW1, p3=prime(165)), 36 * 2**152, 76 * 2**151, False),
                                     ("plant, row 0 at the norm 5.6", dict(L.ROW0, p3=prime(164), norm="5.6"), E["hL"], E["bL"], False)):
        got, bad = column(hL, bL, **form)
        _, tt, _, _, _ = sizes(form["rows"], form["norm"], form["pb"], form["lg"], False)
        room = L2(F(E["p"][0] * E["p"][1] * E["p"][2] * form["p3"]) / 2 / (tt + 128 * bL))
        check(f"{name}: lanes {down(room)}, own checks {got['own']}e-4" + "".join(f" [{b}]" for b in bad), fits != bool(bad))
    print(f"primes p_3: " + ", ".join(f"2^{b - 118} - {2 ** (b - 118) - prime(b)}" for b in range(164, 168)) + f"; a batch's own checks fail with {show(now * 10**4)}e-4; row 0 over row 1 {show(L.column(**L.ROW0)[0]['own'] / L.column(**L.ROW1)[0]['own'], 1)}")
    old, plain = (176 * 238 // 32, 192 * 238 // 32), {}
    for group in (21, 6):      # 238 attempts on the plain nonce, placed by the rule, with an exact bound on the norm
        count, pairs, _ = B.layout(238, group, 2816 * 238, 21 * 2816 * 238)
        plain[group] = (count, len(pairs), str(-(-B.norm(count, pairs)[2] * 100 // 1) / 100))
    print(f"slots of ciphertexts for an attempt: {plain[21][0] * N / 238:,.0f} on the plain nonce, {643 * N / 238:,.0f} on lines")
    for name, caps, modules in (("ring, a block with one triple", (648, 728, "5.6"), False), ("ring, a block with four triples", (656, 728, "4.2"), False),
                                ("ring, 238 attempts on the plain nonce, one triple", plain[21], False), ("the same, four triples", plain[6], False),
                                ("ring, the caps of L1 times 238/32, which no layout fills", (*old, "5.6"), False), ("the same, four triples", (*old, "4.2"), False),
                                ("degree 256, twice the caps of a block", (1296, 1456, "5.6"), True)):
        form, words = masks(*caps, modules)
        rates = {b: floor_rate(form, b) for b in range(164, 168)}
        print(f"{name}, {caps[0]:,} and {caps[1]:,}, norm {caps[2]}: {words}")
        print("  own checks fail at these masks, with no room, at 164 to 167 bits: " + ", ".join("none passes" if r is None else f"{show(r * 10**4)}e-4" for r in rates.values()))
        if modules:
            line, bad = tight(form, 164)
            check(f"  164 bits serve, with {line}", not bad)
            continue
        b = min(b for b, r in rates.items() if r is not None and r < now)
        line, bad = tight(form, b, now)
        check(f"  at these masks {b} bits keep {show(now * 10**4)}e-4, with {line}", not bad)


if __name__ == "__main__":
    part1()
    part2()
    part3()
    sys.exit(0 if good else 1)
