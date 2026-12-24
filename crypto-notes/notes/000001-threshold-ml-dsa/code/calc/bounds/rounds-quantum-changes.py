"""How the entries of Table B of proofs/lower-bounds/rounds-quantum.md move with the circuits, the price of reads and the level.

Run: python3 rounds-quantum-changes.py

Each row runs the search of rounds-quantum-price.py with one input changed. It prints the bits of G at each limit on depth, and
in brackets their move from rounds-quantum-price.out. The rows also serve section 5 there and section 12 of rounds.md. The
model is that of Table B: one family of forgers, with our estimates for a call and for reads, and no lower bound. A search
stops at 0.1 bit, so a move is good to about 0.2. A change of SHAKE or of reads scales gates and depth alike and keeps the width.
The run takes twelve minutes on four cores.
"""
import json
from importlib import import_module
from math import comb, log2, pi
from multiprocessing import Pool
from pathlib import Path

price = import_module("rounds-quantum-price")
NAMES = dict(zip(price.MODELS, ("gates, free reads", "gates, reads charged", "depth-width, free reads", "depth-width, reads charged",
                                "depth-width, all cells charged")))
FREE, CHARGED = price.MODELS[0], [m for m in price.MODELS if m[1] != "qram"]
BETWEEN = (70, 72, 74, 76, 80, 82, 84, 88)  # log2 of limits between two columns of Table B
NIST = {128: 157, 192: 221, 256: 285}  # call of 2022, section 4.B.3: quantum gates times the limit

# Jang, Baksi, Kim, Song, Seo and Chattopadhyay, IACR Communications in Cryptology 2(1), 2025. The S-box of low full depth, in
# the shallow form with Toffoli gates and in all three forms with AND gates, which hold the least gates, gates times depth and
# depth-width of Tables 9 and 10 there. Table 9: gates, full depth and width of one encryption. Table 10, for two blocks: the
# gates of pi/4 2^(k/2) steps, and the width.
ONE = {128: [(139588 + 19168 + 86912, 686, 3268), (120944 + 40296 + 27200 + 5760, 826, 3160),
             (123156 + 39936 + 27200 + 5580, 666, 3700), (126864 + 39936 + 27200 + 5580, 647, 4852)],
       192: [(157620 + 21272 + 98000, 819, 3588), (136488 + 45376 + 30464 + 6528, 975, 3480),
             (139100 + 45088 + 30464 + 6384, 795, 4020), (143632 + 45088 + 30464 + 6384, 773, 5428)],
       256: [(193936 + 26607 + 122024, 960, 3908), (168284 + 56399 + 37536 + 8192, 1139, 3800),
             (170320 + 56111 + 37536 + 8048, 932, 4340), (175676 + 56111 + 37536 + 8048, 906, 6004)]}
TWO = {192: [(1.546, 6613), (1.224, 6425), (1.234, 7397), (1.261, 10213)],
       256: [(1.866, 7189), (1.474, 7001), (1.483, 7973), (1.515, 11301)]}
# A step encrypts, compares with 32 * 128 - 84 gates on one more qubit and, as in section 7 there, no depth, and undoes the encryption.
JANG = {k: [(1, 2 * g + 4012, 2 * d, w + 1) for g, d, w in ONE[k]]
        + [(2, m * 2 ** 19 / (pi / 4), 2 * d, w) for (m, w), (_, d, _) in zip(TWO.get(k, []), ONE[k])] for k in ONE}
SAME_BLOCKS = {k: [c for c in price.AES[k] if c[0] in {r for r, *_ in JANG[k]}] for k in JANG}
TABLES = {"base": price.AES, "jang": JANG, "same blocks": SAME_BLOCKS}


def level(job):
    table, lam, metric, depth = job
    return log2(price.aes(lam, metric, 2.0 ** depth, TABLES[table]))


def bits(job):
    s, model, depth, ref, options = job
    return round(price.need(price.SETS[s]["b"], price.SETS[s]["perms"], model, 2.0 ** depth, ref, **dict(options))[0], 1)


def checks():
    """The search against closed forms. In each control it runs on another input and must leave the form."""
    b, h, d = price.SETS[65]["b"], 10 * price.KG, 10 * price.KD
    cut, loose = log2(1.567 * h * d) + (b + 150) / 2 - 40, log2(h / 2 * 2.4234 * 1.3801 ** (1 / 3)) + b / 3 + 100 / 6
    search = lambda g, depth, model=FREE, **options: price.forger(b, g, 10, model, 2.0 ** depth, **options)[0]
    for text, form, got, control in (
            ("G = 2^150, limit 2^40", cut, search(150, 40), search(150, 41)),
            ("with the class test", cut - log2(5), search(150, 40, test=2), search(150, 40, test=3)),
            ("with half of SHAKE", cut - 2, search(150, 40, part=0.5), search(150, 40, part=0.6)),
            ("with charged reads at a price near zero", cut, search(150, 40, CHARGED[0], read=1e-12), search(150, 40, CHARGED[0])),
            ("G = 2^100, no limit", loose, search(100, 200), search(102, 200)),
            ("with charged reads at a price near zero", loose, search(100, 200, CHARGED[0], read=1e-12), search(100, 200, CHARGED[0]))):
        print("ok  " if abs(got - form) < 0.1 < abs(control - form) else "FAIL", f"{text}: search {got:.2f}, closed form {form:.2f}, control {control:.2f}")
    best = lambda table, blocks: [min(log2(g * d * (pi / 4) ** 2) + k for r, g, d, _ in table[k] if r == n) for k, n in zip(NIST, blocks)]
    meets = lambda got: all(abs(x - y) < 0.01 for x, y in zip(got, (156.2630, 221.5801, 286.0731)))
    print("ok  " if meets(best(JANG, (1, 2, 2))) and not meets(best(price.AES, (1, 2, 2))) else "FAIL",
          "the circuits of Jang et al. meet the least entries of Table 11 there; the control, those of Table B, do not")
    print("log2 of gates times depth for AES-128, -192 and -256, and the distance from NIST's figures")
    for name, table in (("Table B", price.AES), ("Jang et al.", JANG)):
        for text, blocks in (("one block", (1, 1, 1)), ("one, two and two blocks", (1, 2, 2))):
            print(f"    {name}, {text}:", ", ".join(f"{v:.2f} ({v - n:+.1f})" for v, n in zip(best(table, blocks), NIST.values())))


def main():
    checks()
    base = {}
    for line in Path(__file__).with_name("rounds-quantum-price.out").read_text().splitlines():
        if line.startswith("{"):
            row = json.loads(line)
            base[row["set"], tuple(row["model"]), row["D"]] = row["bits"]
    wide = sorted(price.DEPTHS + [80])
    at65 = [(65, m, wide if m == FREE else price.DEPTHS) for m in price.MODELS]
    reads = [(44, m, [40]) for m in CHARGED] + [(s, m, price.DEPTHS) for s in (65, 87) for m in CHARGED]
    changes = [  # name, level, options, rows
        ("A test of the class by two permutations", "base", dict(test=2), at65),
        ("SHAKE at half the gates and half the depth", "base", dict(part=0.5), at65),
        ("Reads at half the price", "base", dict(read=1 / 2), reads[:6]),
        ("Reads at a sixteenth of the price", "base", dict(read=1 / 16), reads),
        ("Reads at sixteen times the price", "base", dict(read=16), reads),
        ("The level 2^221 over the limit", "nist", {}, [(65, FREE, wide[:-1]), (65, CHARGED[0], price.DEPTHS[:-1])]),
        ("Class test, half of SHAKE and the level 2^221 together", "nist", dict(test=2, part=0.5), [(65, FREE, [40, 64, 80, 84, 88, 96])]),
        ("The AES circuits of Jang et al.", "jang", {}, [(s, m, wide if (s, m) == (65, FREE) else price.DEPTHS) for s in price.SETS for m in price.MODELS]),
    ]
    with Pool() as pool:
        asked = [(t, lam, metric, d) for t in TABLES for lam in NIST for metric in ("G", "DW") for d in wide] + [("base", 192, "G", d) for d in BETWEEN]
        levels = dict(zip(asked, pool.map(level, asked, 1)))
        levels.update({("nist", 192, "G", d): NIST[192] - d for d in range(40, 97)})
        job = lambda s, m, d, table, options: (s, m, d, levels[table, price.SETS[s]["lam"], m[0], d], tuple(options.items()))
        jobs = [job(65, FREE, d, "base", {}) for d in BETWEEN]
        jobs += [job(s, m, d, table, options) for _, table, options, rows in changes for s, m, depths in rows for d in depths]
        found = iter(pool.map(bits, jobs, 1))
    base.update({(65, FREE, d): next(found) for d in BETWEEN})
    limit = lambda d: "none" if d == 200 else f"2^{d}"
    print("ML-DSA-65 in gates with free reads, between the columns: limit, level on AES-192, bits")
    print("   ", ", ".join(f"{limit(d)} {levels['base', 192, 'G', d]:.1f} {base[65, FREE, d]}" for d in BETWEEN))
    most = {"Table B": max(v for (s, _, _), v in base.items() if s == 65)}
    for name, table, options, rows in changes:
        print(name)
        for s, m, depths in rows:
            cells = [(d, next(found)) for d in depths]
            if (s, m) == (65, FREE):
                most[name] = max(v for _, v in cells)
            print(f"    ML-DSA-{s}, {NAMES[m]}:", ", ".join(f"{limit(d)} {v} ({v - base[s, m, d]:+.1f})" for d, v in cells))
    b = price.SETS[65]["b"]
    plain = [2 * (price.AES_CL[192] - log2(3.134 * price.KC * (10 * n) ** 0.5)) - b for n in (10, 2)]
    print(f"Classical gates at ML-DSA-65: {plain[0]:.1f}, and {plain[1]:.1f} with the class test ({plain[1] - plain[0]:+.1f})")
    signs = lambda need: next(k for k in range(1, 200) if log2(comb(256, k)) + k > need)
    print("The largest figure at ML-DSA-65 over these limits (gates, free reads), and the signs of a factor with more bits")
    for name, v in list(most.items()) + [("Classical gates", round(plain[0], 1)), ("Classical gates with the class test", round(plain[1], 1))]:
        print(f"    {name}: {v}, {signs(v)} signs")
    print("Levels on the circuits of Jang et al., with their move")
    for lam in NIST:
        for metric in ("G", "DW"):
            print(f"    AES-{lam}, {'gates' if metric == 'G' else 'depth-width'}:",
                  ", ".join(f"{limit(d)} {levels['jang', lam, metric, d]:.1f} ({levels['jang', lam, metric, d] - levels['base', lam, metric, d]:+.1f})" for d in wide))
    gap = max(levels[k] - levels[("base",) + k[1:]] for k in asked if k[0] == "same blocks")
    print(f"    They give no circuit for two blocks of AES-128 or three of AES-256. Without these the levels of Table B rise by at most {gap:.2f}")


if __name__ == "__main__":
    main()
