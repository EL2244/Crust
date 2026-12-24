"""The computed rows of Table 1 in specs/signs-on-lines.md: squared weights, secret signs, variance and bound of a coordinate.

Run: python3 lines_profiles.py
The inputs are the two profiles of the crate, read from code/moulin/lines/src/profile.rs. All counts are exact.
The variance is that of section 5. The second moment of the short factor is summed over all 32 patterns of its signs, and that of the long factor over
the law of its sum. The bound is the triangle inequality: a coordinate is a signed sum of all entries, and an entry is largest when its signs agree.
That entries are uncorrelated is the argument of section 5, which this script takes as given.
Controls: a weight raised by one, and one line too many, must fail the checks that read them.
"""
import re
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path

SOURCE = (Path(__file__).resolve().parents[2] / "moulin" / "lines" / "src" / "profile.rs").read_text()
SHORT, DIVISOR = (int(re.search(r"const %s: \w+ = (\d+);" % k, SOURCE)[1]) for k in ("SHORT", "DIVISOR"))
P = 240 * 8380417 * 2**13 + 1      # specs/moulin-signing.md, Table 1


def profile(name, more=0):
    body = re.search(r"pub const %s: Profile = Profile \{(.*?)\n\};" % name, SOURCE, re.S)[1]
    fields = {k: [int(x) for x in re.findall(r"\d+", v.replace("_", ""))] for k, v in re.findall(r"(\w+): (.*),\n?", body)}
    p = {k: v[0] if len(v) == 1 else v for k, v in fields.items()}
    p["classes"] = [[w for w, n in zip(p["weights"][6 * c:6 * c + 6], p["lengths"][6 * c:6 * c + 6]) for _ in range(n)] for c in range(3)]
    plane = p["prime"] ** 2
    p["counts"][0] += more
    p["lines"] = [p["mixed"] * plane + p["counts"][0], p["counts"][1], p["counts"][2] + (p["directions"] - p["mixed"] - 1) * plane]
    p["left out"] = p["mixed"] * plane + sum(p["counts"]), plane - sum(p["counts"])
    return p


def moments(weights):
    """The second moment and the largest value of a sum of independent signs under these weights, from the law of the sum."""
    law = Counter({0: 1})
    for w in weights:
        step = Counter()
        for x, n in law.items():
            step[x + w] += n
            step[x - w] += n
        law = step
    return Fraction(sum(x * x * n for x, n in law.items()), 2 ** len(weights)), max(law)


def rows(p):
    used = [(n, w) for n, w in zip(p["lines"], p["classes"]) if n]
    short = [Fraction(p["own_short"] * s[0] + sum(s[1:]), DIVISOR) for s in product((-1, 1), repeat=1 + SHORT)]
    long = [moments([p["own_long"]] + w) for _, w in used]
    signs = p["levels"] * p["prime"] ** 2, 2 * sum(p["lines"]), 2816 * p["attempts"]
    return dict(squares=[sum(x * x for x in w) for _, w in used], sums=[sum(w) for _, w in used], signs=signs, top=max(short),
                variance=sum(x * x for x in short) / len(short) * sum(n * m for (n, _), (m, _) in zip(used, long)),
                bound=max(short) * sum(n * t for (n, _), (_, t) in zip(used, long)))


def faults(p):
    r, lines = rows(p), sum(p["lines"])
    tests = {"levels": all(SHORT + len(w) == p["levels"] for w in p["classes"]), "one sum of squares": len(set(r["squares"])) == 1,
             "the crate's variance": r["variance"] == p["variance"],
             "the formula of section 5": r["variance"] == Fraction(lines * (p["own_short"] ** 2 + SHORT) * (p["own_long"] ** 2 + r["squares"][0]), DIVISOR ** 2),
             "the order of the mixer": lines % 4 == 0 and all((lines - 1) % d for d in range(2, isqrt(lines) + 1)), "no wrap modulo P": 2 * r["bound"] < P}
    return [k for k, holds in tests.items() if not holds]


good = True
for name in ("D18", "D35"):
    p = profile(name)
    r, found = rows(p), faults(p)
    print(f"{p['directions']} directions: {sum(p['lines']):,} lines, by class {'; '.join(f'{n:,}' for n in p['lines'])}; left out from place {p['left out'][0]:,}, count {p['left out'][1]}")
    print(f"   sum of the squared weights, by class in use: {'; '.join(f'{x:,}' for x in r['squares'])}")
    print(f"   secret signs per block: {'; '.join(f'{x:,}' for x in r['signs'])}; in all {sum(r['signs']):,}; per attempt {sum(r['signs']) / p['attempts']:,.1f}")
    print(f"   variance of a coordinate: {int(r['variance']):,}")
    print(f"   bound on a coordinate: {r['top']} times the sum over lines of {p['own_long']} plus the weights ({'; '.join(map(str, r['sums']))}) = {int(r['bound']):,}")
    print(("ok   all checks hold" if not found else "FAIL " + ", ".join(found)))
    good &= not found
raised, more = profile("D18"), profile("D18", 1)
raised["classes"][1][0] += 1
for what, p, due in (("a weight of class 1 raised by one", raised, ["one sum of squares", "the crate's variance", "the formula of section 5"]),
                     ("one more line in class 0", more, ["the crate's variance", "the order of the mixer"])):
    seen = faults(p) == due
    print(("ok   " if seen else "FAIL ") + f"control, {what}: caught by {', '.join(faults(p))}")
    good &= seen
sys.exit(0 if good else 1)
