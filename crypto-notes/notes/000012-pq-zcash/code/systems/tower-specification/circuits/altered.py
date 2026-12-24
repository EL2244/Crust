#!/usr/bin/env python3
"""altered.py PAY GRADED : fills S, V0 and V from the altered witnesses in PAY, and graded-S from those in GRADED. It tests the tables
against the circuit files, and compares the verdicts and items with the library's. As controls, it compiles all but V without each check
in turn, and these circuits must take the witnesses that are false in that check alone. Run it in the folder of the circuits.
A line of a list gives the record for the later parts of the circuit, the verdict without and with these parts, and the item."""
import collections
import itertools
import re
import struct
import subprocess as sp
import sys

pay, graded, CHUNK = sys.argv[1], sys.argv[2], 200
read = lambda name: open(name, "rb").read()


def taken(circuit, own, cases, later, size, parts):
    """For each case (number, fields), whether the circuit takes its table, with the library's item."""
    for lo in range(0, len(cases), CHUNK):
        part = cases[lo:lo + CHUNK]
        open("altered.1", "wb").write(b"".join(own[i] for i, _ in part))
        open("altered.2", "wb").write(b"".join(later[size * int(c[0]):size * (int(c[0]) + 1)] for _, c in part))
        fill = sp.run(["./fill", circuit + ".wit", "altered.tab", "altered.1"] + (["altered.2" + parts] if size else []), capture_output=True)
        out = sp.run(["./check_table", circuit + ".circ", "altered.tab"], capture_output=True, text=True).stdout
        assert fill.returncode in (0, 1) and re.search(f"^{len(part)} tables,", out, re.M)  # 1: some witnesses are false
        refused = {int(x) for x in re.findall(r"table (\d+):", out)}
        table = open("altered.tab", "rb").read()
        for i, (_, c) in enumerate(part):
            at = len(table) // len(part) * i + 24
            yield i not in refused, table[at:at + 32].hex() == c[3]


def test(name, file, option, later=b"", size=0, parts=""):
    cases = list(enumerate(l.split() for l in open(file + ".list")))
    own = read(file)
    own = [own[i:i + len(own) // len(cases)] for i in range(0, len(own), len(own) // len(cases))]
    verdict = lambda c: c[1][2 if size else 1]
    tally = collections.Counter(map(verdict, cases))
    wrong = sum(not (ok and item) if verdict(c) == "accepted" else ok for c, (ok, item) in zip(cases, taken(name, own, cases, later, size, parts)))
    print(f"{name}: {len(cases)} witnesses, {tally.pop('accepted')} true, {tally.pop('several')} false in several checks; verdicts or items that differ {wrong}")
    print("  false in one check:", ", ".join(f"{k} {n}" for k, n in sorted(tally.items())))
    if option:
        text, missed = open(name + ".txt").readlines(), []
        for check in sorted(set(tally) - {"signature"}):
            label = "zero " + re.sub(r"\((\d+)\)", r"slot\1", check) + " "
            open("less.txt", "w").writelines(l for l in text if not l.startswith(label))
            sp.run(["./compile", "less.txt", "less", option], check=True, capture_output=True)
            if not all(ok and item for ok, item in taken("less", own, [c for c in cases if verdict(c) == check], later, size, parts)):
                missed.append(check)
        print("  not taken once that check is left out:", ", ".join(missed) or "none")
        wrong += len(missed)
    return wrong


def routings():
    """Signatures that skip the first step of chains with digit 1, 2 or 3, and spend these units on the last step of another chain (one unit
    for digit 1, two that cancel for the others), one with a false input, and one with a false path. Each must fail one check of the signature verifier alone."""
    own, item = read(pay + "/s.vars")[:8 * 144], read(pay + "/items")[32:64].hex()
    sig, forged = list(struct.unpack("<16140Q", read(pay + "/s.sig")[:16 * 8070])), {}
    base = lambda u: min(max((2 * u + 1) * 64 // 142 - 7, 0), 49)
    units = [sig[2106 + 7 * u:2113 + 7 * u] for u in range(71)]  # the first layer: input, label, four bits of the route
    chain = [u[2].bit_length() - 1 for u in units]
    last = {i: u for u, i in enumerate(chain)}
    for digit in 1, 2, 3:
        first = [u for u, i in enumerate(chain) if chain.index(i) == u and chain.count(i) == digit]
        j, moved = next((j, us) for us in itertools.combinations(first, min(digit, 2)) for j in last
                        if all(0 <= j - base(u) < 15 and j != chain[u] for u in us))
        x = forged[f"sc.c{digit - 1}"] = sig[:]
        for u in moved:
            x[2106 + 7 * u:2113 + 7 * u] = units[last[j]][:3] + [j - base(u) >> b & 1 for b in range(4)]
    for check, i in ("sc.out", 2106), ("sc.root", 2105):
        forged[check] = sig[:i] + [sig[i] ^ 1] + sig[i + 1:]
    text, wrong = open("S.txt").readlines(), 0
    for check, x in forged.items():
        open("less.txt", "w").writelines(l for l in text if not l.startswith(f"zero {check} "))
        sp.run(["./compile", "less.txt", "less", "blocks=3200"], check=True, capture_output=True)
        whole, less = (all(next(taken(c, [own], [(0, [0, 0, 0, item])], struct.pack("<16140Q", *x), 16 * 8070, ":2"))) for c in ("S", "less"))
        print(f"  forged signature: taken {whole}, without {check} {less}")
        wrong += whole or not less
    return wrong


wrong = test("S", pay + "/altered.s", "blocks=2720", read(pay + "/altered.sig"), 16 * 8070, ":2")
wrong += routings()
wrong += test("graded-S", graded + "/altered.s", "blocks=3360", read(graded + "/altered.sig"), 16 * 12790, ":2")
wrong += test("V0", pay + "/altered.v", "words=28")
child = read(pay + "/child.vars")
wrong += test("V", pay + "/altered.v", "", child + read(pay + "/again/child.vars"), len(child) // 64)
sys.exit(wrong != 0)
