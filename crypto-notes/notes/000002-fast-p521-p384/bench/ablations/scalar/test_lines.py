#!/usr/bin/env python3
"""test_lines.py FIELD [COUNT]: runs single lines through the interpreter on words chosen to make rare carries, against integers.
A quarter of the cases take operands at the edges (0, 1, p - 1, p, all ones): without them a carry that runs over between Montgomery's rows would go unseen."""
import os, sys, random
from gen import *
F = field(sys.argv[1]); rng = random.Random(2); count = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
LINES = ["a*b", "a**2", "-a*b", "-a**2", "a*b - c", "a*b + c", "a**2 + 2*c", "a**2 - 2*c", "a*b + c*d", "2*a*b + c**2", "a**2 + b*c", "a*b - c - d", "a**2 - c", "2*a*b", "a*b - c*(d - a)", "3*a*b", "a + b", "a - b", "2*a", "3*a - b", "half(a)"]
for text in [l for l in LINES if os.environ.get("LINE", l) == l]:
    for how in "=~":
        for cls in (F.T, F.L):
            B = Builder(F, "t", "a b c d".split(), F.scratch)
            try: blk, after = B.block("b", f"a {how} {text}", dict.fromkeys("abcd", cls), 1, lambda i, d: False, ["a"])
            except AssertionError as e: print(f"{text}{how}{'TL'[cls != F.T]}:none", end=" | "); continue
            p = B.program([blk], F.W); blk.text(0xffef)
            for i in range(count):
                st = {n: F.sample(rng, cls, 1 + (i % 5 == 0) if i % 7 else 0) for n in "abcd"}
                if i % 4 == 3:                                      # operands at the edges: 0, 1, p - 1, p, all ones, where the class allows
                    words = lambda v: [v >> 64 * j & (1 << 64) - 1 for j in range(F.W)]
                    edge = [v for v in (0, 1, F.p - 1, F.p, (1 << 64 * F.W) - 1) if v <= cls]; j = i // 4      # every combination in turn
                    st = {n: words(edge[j // len(edge) ** q % len(edge)]) for q, n in enumerate("abcd")}
                z = p.execute([w for n in "abcd" for w in st[n]], [], 1)[:F.W]
                env = {n: F.value(st[n]) % F.p for n in st}; model(F, "a = " + text, env)
                assert F.value(z) % F.p == env["a"] and F.within(z, after["a"]), (text, how, st)
            print(f"{text}{how}{'TL'[cls != F.T]}:{len(blk.nodes)}{'T' if after['a'] == F.T else 'L'}", end=" | ")
