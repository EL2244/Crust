#!/usr/bin/env python3
"""rates.py [json]: how often the carries arise on random values that the squarings leave out or branch on; see README.md."""
import json, math, random, sys
from steps import WIDTH, limbs, right, step

rng, found, lines = random.Random(1), {}, []
crosses = lambda x, c, w: x % 2**w + c >= 2**w
EDGES = {64: (0, 1, 2**64 - 1, 2**64 - 2, 2**63, 2**32, 2**32 - 1, 2**64 - 2**32), 52: (0, 0, 1, 2, 2**52 - 1, 2**52 - 1, 2**52 - 2, 2**51, 2**26)}

for key, name in ("P-384", "lossy384"), ("P-384 branch", "branch384"), ("P-521", "lossy521"):
    n, events = 20000, []
    for i in range(n):                                   # running chains; on P-521 they repeat after 520 steps
        if i % 500 == 0:
            l = limbs(name, rng.getrandbits(520))
        after, e = step(name, l)
        assert right(name, l, after)
        l = after
        events += e
    found[key] = round(-math.log2(sum(c / 2**w for x, c, w in events) / n), 2)
    lines.append(f"{key:13} 2^-{found[key]:.2f} per squaring, {len(events) // n} places")
    for i in range(len(events) // n):                    # addends times 2^s make the carries frequent
        e = events[i::len(events) // n]
        s = min(w - c.bit_length() for x, c, w in e) - 1
        want, got = sum(c * 2.0**(s - w) for x, c, w in e), sum(crosses(x, c << s, w) for x, c, w in e)
        assert abs(got - want) < 4 * math.sqrt(want)
        lines.append(f"{'':13} place {i + 1}: mean addend {sum(c for x, c, w in e) / len(e):.4g}; times 2^{s}: {got} carries, {want:.0f} predicted")
    wrong = arose = 0
    for _ in range(n):                                   # limbs at their edges
        l = [rng.choice(EDGES[WIDTH[name]] + (rng.getrandbits(WIDTH[name]),)) for _ in limbs(name, 0)]
        after, e = step(name, l)
        bad, some = not right(name, l, after), any(crosses(*x) for x in e)
        assert bad == (some and "lossy" in name)
        wrong, arose = wrong + bad, arose + some
    lines.append(f"{'':13} limbs at their edges: a marked carry arises in {arose} of {n} squarings, {wrong} results are wrong, none without such a carry")
print(json.dumps(found, indent=1) if sys.argv[1:] == ["json"] else "\n".join(lines))
