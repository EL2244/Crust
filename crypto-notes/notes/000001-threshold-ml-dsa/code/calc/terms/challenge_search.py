#!/usr/bin/env python3
"""Counts at which a bound that ends at ML-DSA-65's problems is void, and a scan of the pages for figures at such counts.

Run: python3 challenge_search.py
Pages: lean/README.md, the guides, and the pages and indexes of Moulin, Serac, Frazil, blocks, helped Whiteout and Ogive.
The scan reads some forms of a count only, those that void() names.
The search among challenges is priced as in proofs/quantum-lift.md, section 7, and lattice attacks as in security/margins.md.
Each line ends with ok if the figure of the pages is met.
"""
import re
import sys
from math import comb, log2, pi
from pathlib import Path

NOTE = Path(__file__).resolve().parents[3]
good = True


def show(label, values, printed, digits=0):
    global good
    met = [round(v, digits) for v in values] == printed
    good &= met
    print(f"{label}: {', '.join(f'{v:.2f}' for v in values)}; {'ok' if met else 'MISSED'}")


def root(f, low=0.0, high=300.0):
    """The point where the growing function f passes 0."""
    for _ in range(60):
        low, high = ((low + high) / 2, high) if f((low + high) / 2) < 0 else (low, (low + high) / 2)
    return low


CHALLENGES = log2(comb(256, 49)) + 49
GATES, SIEVE = 203.8 - 18, 191.8 - 21  # levels of a stock key, in classical and in quantum calls
search = lambda calls, layers=0: calls + layers - CHALLENGES

print("== one key")
show("challenges at ML-DSA-65 and ML-DSA-87", [CHALLENGES, log2(comb(256, 60)) + 60], [225, 257])
show("void from, in 2^64 layers and at free depth", [CHALLENGES - 64, CHALLENGES / 2], [161, 113])
show("void from, by lattice attacks, quantum and classical", [SIEVE, GATES], [171, 186])
show("2^128 calls in 2^64 layers: challenges, a key of 32 bytes, Serac's term", [search(128, 64), 2 + 128 + 64 - 256, 64 + 256 - 504], [-33, -62, -184])
show("2^128 classical calls, two for a try (Ogive)", [search(127)], [-98])
# A forger that pays four calls in four layers for a step of the search is 2 bits under this price. The caps are void for it too.
caps = [(176, 64), (172, 64), (180, 64), (140, 140), (168, 168), (128, 128)]
show("least margin over 1 at the caps of the Lean figures, for that forger", [min(search(*c) - 2 for c in caps)], [9])

print("== unaided Moulin, the form that differs: 2^23 keys")
signer = lambda y, places=1: log2(places) + 23 + log2(1.02) + (log2(1.04) + y * 511 / 512) * 4095 / 4096
show("void from, search in depth 2^32", [root(lambda q: signer(search(q, 32)))], [170])
show("void from, lattices: quantum, classical, classical at 17 places",
     [root(lambda q: signer(q - SIEVE)), root(lambda q: signer(q - GATES)), root(lambda q: signer(q - GATES, 17))], [148, 163, 159])
show("bits for keys and places, at 1 and 127 places", [23, 23 + log2(127)], [23, 30])
print("== unaided Moulin on real messages: the term for collisions on mu, at two calls a slot")
collide = lambda q, d, h: 2 * log2(2 * (2 * (3 * d + 2 * h) * (3 * q + 2 * h)) ** 0.5) + log2(3 * q + 2 * h) - 512
show("passes 1 from, free depth and classical", [root(lambda n: collide(2 ** n, 2 ** n, 0)), root(lambda n: collide(0, 0, 2 ** n))], [168.1, 168.7], 1)
fingerprints = lambda q: log2(pi ** 2 / 3) + 3 * (q + 1) - 512
show("the term on fingerprints passes 1 from, at any depth", [root(fingerprints)], [169])
show("majority Moulin over 2^23 keys, void at free depth from", [(CHALLENGES - 23) / 2], [101])
print("== Serac")
show("bits for a key that has passed, at a share of 0.99", [-log2(0.99)], [0.01], 2)
show("largest batch on 1,536 groups", [2 ** 20 // 1536], [682])

print("== pages: a line that gives a figure at a void count names the search")
FOLDERS = "Moulin MoulinUnaided MoulinMajority MoulinHelped MoulinTracked MoulinCores MoulinTables LateApproval Block Ogive HelpedWhiteout".split()
PAGES = "lean/README.md lean/GUIDE-moulin.md lean/GUIDE-graupel.md proofs/moulin*.md proofs/serac*.md proofs/frazil*.md proofs/block*.md proofs/ogive*.md proofs/whiteout*.md proofs/resets-moulin*.md security/ladder-hidden.md security/ladder-further.md ideas/*/*.md tour.md designs.md".split()
TERMS_ALONE = ("Block.Quantum.Main.added_terms", "Block.Sets.Main.secure_quantum", "Block.Sets.Late.Main.secure_quantum", "MoulinMajority.Sealed.Keys.OwnKey.floors",
               "- *Copied processes and accepted attempts:*")  # the last ends at no lattice problem
POWER = r"2\^(\d+)"
TOLD = re.compile(r"(among|over|on) (the |its )?(2\^225(\.\d+)? )?challenges?|generic (search|price)|near 1\b|not small|calls times layers reach|rule on searches")


plain = lambda line: re.sub(r"\$\x60|\x60\$|[{}]", "", line)


def void(line):
    """The line gives calls and layers whose product passes 2^223, a figure in Y for quantum calls at free depth past 2^113,
    or a count past 2^113 from which a bound is void at free depth."""
    pairs = re.findall(POWER + r" (?:quantum )?(?:calls|queries) in (?:depth " + POWER + "|" + POWER + " layers)", line)
    points = [int(q) + int(d or e) for q, d, e in pairs]
    points += [int(a) + int(b) for a, b in re.findall(r"[DQW] = " + POWER + r",? and [DQW] = " + POWER, line)]
    points += [2 * int(a) for a in re.findall(r"[DQ] = [DQ] = " + POWER, line)]
    if re.search(r"a quantum (adversary|forger|win)", line) and re.search(r"Y\^|\(Y \+", line):
        points += [2 * int(a) for a in re.findall(POWER + r" calls(?! in (?:depth|2))", line)]
    free = r"(?:void|says nothing|trivial|empty) (?:from|at) (?:about )?2\^(\d+)(?:\.\d)? (?:classical or )?(?:sequential|calls onward, classical or in full depth)"
    points += [2 * int(a) for a in re.findall(free, line)]
    points += [2 * int(a) for a in re.findall(r"(?:no cap|unbounded depth),? (?:its terms|these) (?:sur)?pass 1 from (?:c = )?" + POWER, line)]
    return any(p >= 223 for p in points)


def untold(line, after=""):
    line = plain(line)
    return void(line) and not TOLD.search(line + plain(after)) and not line.startswith(TERMS_ALONE)


files = sorted({p for f in FOLDERS for p in (NOTE / "lean" / f).rglob("TOPS.txt")} | {p for g in PAGES for p in NOTE.glob(g)})
lines = [(p, n, line) for p in files for n, line in enumerate(p.read_text().splitlines(), 1)]
next_item = lambda i: lines[i + 1][2] if lines[i][0].suffix == ".md" and i + 1 < len(lines) and lines[i + 1][0] == lines[i][0] else ""  # on a page the next item may say it
found = [f"{p.relative_to(NOTE)}:{n}" for i, (p, n, line) in enumerate(lines) if untold(line, next_item(i))]
show("lines that do not" + "".join(" " + f for f in found), [len(found)], [0])
planted = ["a figure at $\x602^{176}\x60$ quantum calls in $\x602^{64}\x60$ layers", "at D = 2^64 and W = 2^172", "at 2^180 calls a quantum adversary wins with 1.02 Y^0.99",
           "the bound is void from about 2^170 classical or sequential calls"]
show("control: planted lines that the scan finds", [sum(map(untold, planted))], [4])
show("control: the scan reads lines that name the search", [min(10, sum(void(plain(line)) for _, _, line in lines))], [10])

print("== pages: guesses among the challenges at 2^128 classical calls take two calls each")
ONE_CALL = re.compile(r"guess(?:es)? (?:among|of) .{0,60}?challenges?\b.{0,90}?(?:worth|wins? with) (?:about|roughly) 2\^-97\b|(?:ST65 includes about|SelfTargetMSIS adds) 2\^-97\b")
one_call = lambda text: len(ONE_CALL.findall(plain(text)))
pages = [p for g in ("proofs/*.md", "security/*.md", "lean/GUIDE*.md", "ideas/*/*.md") for p in NOTE.glob(g)]
show("lines that price them at one call", [sum(one_call(p.read_text()) for p in pages)], [0])
planted = ["guesses of the challenge are worth about", "guesses among the challenges are worth roughly", "ST65 includes about", "SelfTargetMSIS adds"]
show("control: planted lines that the scan finds", [sum(one_call(f"{words} $\x602^{{-97}}\x60$") for words in planted)], [4])
sys.exit(0 if good else 1)
