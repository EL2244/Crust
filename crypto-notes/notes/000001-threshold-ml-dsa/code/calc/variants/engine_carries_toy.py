"""A toy of the engine's products by carries (proofs/engine-carries.md), on messages, at the prime of the pooled pick in a ring of degree 16.
Run: python3 engine_carries_toy.py   (about a minute). Upload, joint key, products and ties are real. The final check is ideal: it reads the totals that the escrow would give,
and tests that they are short and that each value handed to it is true. Tosses, projections, tags, pads and E1 are left out. The noise of an upload is its phase.
Scaled: the moduli (175 bits for 213, 127 for 111), the masks of products (2^165 for 2^179) and of the key (2^44 for 2^38.5), and secrets in [-2, 2]. engine_carries_widths_toy.py plays rows 1 and 8 at the true sizes."""
import random
import sys
from fractions import Fraction
from functools import cache
from _inputs_kit import Net, Party, controls, flow, step

P, n = 524243 * 2**53 + 1, 16
D, REST, Q2, UPS = 2**77 - 33, 2**98 - 51, 2**127 - 1, 2**60
Q, RT, LONG = D * REST, pow(3, (P - 1) // (2 * n), P), 2**86
PAIRS, OPENED = [(0, 0), (1, 1), (3, 2), (3, 0)], {0: list(range(12))}      # sources, s, masks and keys; twelve squares open, and ties carry s^2 into the masks
centre = lambda x, m: [(a + m // 2) % m - m // 2 for a in x]
add = lambda *xs: [sum(a) for a in zip(*xs)]
neg = lambda x: [-a for a in x]
slots = lambda x: [sum(a * pow(RT, (2 * i + 1) * k, P) for k, a in enumerate(x)) % P for i in range(n)]
public = lambda name, m: [int.from_bytes(flow(40, "crs", name, i), "little") % m for i in range(n)]
A, KA = [public(j, Q) for j in range(4)], public("ka", Q2)


def mul(x, y):
    out = [0] * n
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[(i + j) % n] += a * b if i + j < n else -a * b
    return out


def inverse(x):
    rows = [[mul(x, [int(k == j) for k in range(n)])[i] % Q for j in range(n)] + [int(i == 0)] for i in range(n)]
    for i in range(n):
        inv = pow(rows[i][i], -1, Q)
        rows[i] = [a * inv % Q for a in rows[i]]
        rows = [r if k == i else [(a - r[i] * b) % Q for a, b in zip(r, rows[i])] for k, r in enumerate(rows)]
    return [r[n] for r in rows]


def root(y):
    """The root under P/2 by Cipolla's method, or 0."""
    if y == 0 or pow(y, P // 2, P) != 1:
        return 0
    a = next(a for a in range(1, 200) if pow(a * a - y, P // 2, P) == P - 1)
    w, x, b, e = (a * a - y) % P, (1, 0), (a, 1), (P + 1) // 2
    while e:
        if e & 1:
            x = ((x[0] * b[0] + x[1] * b[1] * w) % P, (x[0] * b[1] + x[1] * b[0]) % P)
        b, e = ((b[0] * b[0] + b[1] * b[1] * w) % P, 2 * b[0] * b[1] % P), e >> 1
    return min(x[0], P - x[0])


class Signer(Party):
    def __init__(s, net, rank, t, corrupt=False):
        super().__init__(net, rank, corrupt)
        s.rank, s.t, s.seed, s.round, s.passed = rank, t, s.fresh(), 0, False

    def draw(s, name, width):
        r = random.Random(flow(16, s.seed, name))
        return [r.randint(-width, width) if width < 4 else int(r.gauss(0, 1) * 2**40) * (width >> 40) + r.randrange(width >> 40) for _ in range(n)]

    def turn(s, k):
        s.need(end=all(x[0] != s.name for x in s.net.refused), once=s.round == k)
        s.round = k + 1

    @step()
    def upload(s):
        s.turn(0)
        s.sk, s.uk, s.e0, s.e1 = (s.draw(x, 2) for x in ("sk", "uk", "e0", "e1"))
        sa = [[a % Q for a in add(mul(A[j], s.sk), s.draw(("nz", j), 2**75))] for j in range(4)]
        s.own = [add(x, neg(centre(x, D))) for x in sa]
        s.ph = [centre(add(s.own[j], neg(mul(A[j], s.sk))), Q) for j in range(4)]
        return dict(ct=[[a // D % REST for a in x] for x in s.own], ka=[a % Q2 for a in add(mul(KA, s.sk), s.e0)], kb=[a % Q2 for a in add([UPS * a for a in s.sk], neg(mul(KA, s.uk)), s.e1)])

    @step("ct", "ka", "kb")
    def key(s, ct, ka, kb):
        s.turn(1)
        s.ct = [[D * a for a in x] for x in ct]
        s.lk = add(s.draw("kd", 2**44), neg(mul(s.sk, s.sk)))
        fk = add(s.draw("kd'", 2**44), neg(mul(s.e1, s.sk)), neg(mul(s.e0, s.uk)))
        return dict(ko=[a % Q2 for a in add(mul(kb, s.sk), mul(ka, s.uk), [UPS * a for a in s.lk], fk)])

    @step("ko", "opened?", "cells?")
    def multiply(s, ko, opened=None, cells=None):
        s.turn(2)
        s.ms = [(a + UPS // 2) // UPS for a in centre(ko, Q2)]
        s.opened = OPENED if opened is None or s.keeps("opened formed") else opened
        m = s.t if cells is None or s.keeps("cells formed") else cells
        off, out, s.sh = (Q // (2 * m) if s.rank == 0 else 0), [], []
        for p, (j, k) in enumerate(PAIRS):
            small = add(s.draw(("pm", p if s.corrupt or s.keeps("mask apart") else 0), 2**165) if s.corrupt or s.keeps("mask") else [0] * n, neg(mul(s.ph[j], s.ph[k])) if s.corrupt or s.keeps("own product") else [0] * n)
            pf = add(part(s.ct, s.sk, s.lk, s.ms if s.rank == 0 else None, j, k), small)
            x = [(a + off) % Q - off for a in pf]
            out.append([m * (a + off) // Q for a in x])
            s.sh.append(slots(add(x, neg(small))))
        return dict(c=out, shares={p: [s.sh[p][i] for i in at] for p, at in s.opened.items()})

    @step("roots", "carries")
    def tie(s, roots, carries):
        s.turn(3)
        held = [p for p in range(len(PAIRS)) if p % s.t == s.rank]
        s.round = 3      # a refused reply leaves the round open, and only the rule on ends closes the run
        s.need(holder=sorted(carries) == held, carry_range=lambda: all(len(x) == n and all(0 <= a < s.t for a in x) for x in carries.values()), root=all(0 < a <= P // 2 for a in roots))
        s.round = 4
        for p, x in carries.items():
            s.sh[p] = [(a - Q * b) % P for a, b in zip(s.sh[p], slots(x))]
        s.roots, s.val = roots, [slots(x) for x in s.ph]
        return dict(tie=[(a - b) % P for a, b in zip(s.sh[1], s.val[2])])

    @step("tie")
    def check(s, tie):
        s.turn(4)
        s.tied = tie
        s.passed = s.net.final(s, s.roots if s.keeps("check squares") else None, tie if s.keeps("check ties") else None)
        return dict(passed=s.passed)


def part(ct, sk, lk, ms, j, k):
    ds = add(neg(mul(add(mul(ct[j], A[k]), mul(ct[k], A[j])), sk)), neg(mul(mul(A[j], A[k]), lk)))
    return ds if ms is None else add(ds, mul(ct[j], ct[k]), mul(mul(A[j], A[k]), ms))


class Ring(Net):
    def final(net, s, roots, tie):
        sk = add(*[x.sk for x in net.all])
        ph = [centre(add(s.ct[j], neg(mul(A[j], sk))), Q) for j in range(4)]
        net.truth = v = [slots(x) for x in ph]
        short = all(abs(a) <= 2 * LONG for x in ph for a in x) and all(abs(a) < 2**52 for a in add(s.ms, neg(mul(sk, sk))))
        return short and (roots is None or len(roots) == len(OPENED[0]) and all(r * r % P == v[0][i] ** 2 % P for i, r in zip(OPENED[0], roots))) and (tie is None or all((v[1][i] ** 2 - v[2][i] - tie[i]) % P == 0 for i in range(n)))


def carry(cs, m): return [-(-sum(a) // m) for a in zip(*cs)]


def run(net, t, honest, first=None, shift=None, more={}, false_root=0, false_carry=None, mend=False, cells=None, retry=False, withhold=None, flip=False):
    """A session. The hooks are the moves of the coordinator and of the corrupt parties."""
    net.all = ps = [Signer(net, i, t, i not in honest) for i in range(t)]
    up = [p.upload() for p in ps]
    sums = dict(ct=[[sum(a) % REST for a in zip(*[u["ct"][j] for u in up])] for j in range(4)], ka=[sum(a) % Q2 for a in zip(*[u["ka"] for u in up])], kb=[sum(a) % Q2 for a in zip(*[u["kb"] for u in up])])
    seen = first(ps, up, sums) if first else None
    kos = [p.key(**sums) for p in ps]
    if None in kos:
        return None
    ko = [sum(a) % Q2 for a in zip(*[k["ko"] for k in kos])]
    ko = shift(ps, ko) if shift else ko
    ms = [p.multiply(ko=ko, **(more if not p.corrupt else {})) for p in ps]
    if None in ms:
        return None
    wide = max(map(max, ms[0]["c"])) >= t      # the honest party, of rank 0, has then shown its whole term
    kappa = [[(ms[0]["c"][p][i] * Q // more["cells"] + (2 * ms[1]["c"][p][i] + 1) * Q // 4 + Q // 2) // Q for i in range(n)] if wide else carry([x["c"][p] for x in ms], cells or t) for p in range(len(PAIRS))]
    roots = [root((sum(x["shares"][0][k] for x in ms) - Q * slots(kappa[0])[i]) % P) for k, i in enumerate(OPENED[0])]
    roots[0] = ((-1) ** flip * roots[0] + false_root) % P
    sent = [[min(max(a, 0), t - 1) for a in x] for x in kappa]
    for p in range(len(PAIRS) * wide):      # the cheater holds what lies outside the range
        ps[1].sh[p] = [(a - Q * b) % P for a, b in zip(ps[1].sh[p], slots(add(kappa[p], neg(sent[p]))))]
    if false_carry:
        sent[false_carry[0]][0] += false_carry[1]
    for p in ps * retry:
        p.tie(roots=[0] + roots[1:], carries={k: sent[k] for k in range(len(PAIRS)) if k % t == p.rank}) if not p.corrupt else None
    ties = [p.tie(roots=roots, carries={k: sent[k] for k in range(len(PAIRS)) if k % t == p.rank and k != withhold or false_carry and false_carry[2:] == (p.rank,) and k == false_carry[0]}) for p in ps]
    if None in ties:
        return None
    tie = [(sum(a) + (Q * false_carry[1] if mend else 0)) % P for a in zip(*[x["tie"] for x in ties])]
    done = [p.check(tie=tie) for p in ps]
    return dict(ps=ps, up=up, ms=ms, seen=seen, passed=any(p.passed for p in ps if not p.corrupt), v=getattr(net, "truth", None), tie=tie, roots=roots)


total = lambda r, p: [sum(a) % P for a in zip(*[x.sh[p] for x in r["ps"]])]
exact = lambda r, p: all(total(r, p)[i] == r["v"][PAIRS[p][0]][i] * r["v"][PAIRS[p][1]][i] % P for i in range(n) if i not in OPENED.get(p, ()))
honest = lambda t: lambda net: (lambda r: r["passed"] and all(exact(r, p) for p in range(4)) and all(r["v"][0][i] * pow(x, -1, P) % P in (1, P - 1) for i, x in zip(OPENED[0], r["roots"])))(run(net, t, range(t)))


def twice(net):
    """A first pass on a shifted sum moves each carry message by a coefficient of the honest secret. A second pass on the true sums ends well."""
    def first(ps, up, sums):
        delta = [a % Q // D for a in mul(inverse(A[2]), [-D * (REST // 5)] + [0] * (n - 1))]
        bad = dict(sums, ct=sums["ct"][:3] + [[(a + b) % REST for a, b in zip(sums["ct"][3], delta)]])
        ps[1].key(**bad)
        return ps[1].multiply(ko=[0] * n)
    r = run(net, 5, [1], first=first)
    if not r or not r["passed"]:
        return False
    sk = centre(add(r["seen"]["c"][2], neg(r["ms"][1]["c"][2])), 5)
    return slots(centre(add([D * a for a in r["up"][1]["ct"][3]], neg(mul(A[3], sk))), Q)) == r["ps"][1].val[3]


def named(p):
    """The honest share of a hidden pair and the shares of the cheaters give its products. On the pair of a key with a source, the opened roots then give slots of the key up to their signs."""
    def play(net):
        r = run(net, 3, [1], more=dict(opened={0: OPENED[0], p: list(range(n))}))
        if not r or not r["passed"] or p not in r["ms"][1]["shares"]:
            return False
        seen = [sum(a) % P for a in zip(r["ms"][1]["shares"][p], r["ps"][0].sh[p], r["ps"][2].sh[p])]
        if p == 2:
            return seen == [a * b % P for a, b in zip(r["v"][3], r["v"][2])]
        return all(seen[i] * pow(x, -1, P) % P in (r["v"][3][i], P - r["v"][3][i]) for i, x in zip(OPENED[0], r["roots"]))
    return play


def edge(cells=None):
    """The honest party has rank 0. A long phase of the cheater puts the honest noise into the cross term, and a shift of the opened key puts the edge of a cell at zero. It wins on 15 signs of 16."""
    def play(net):
        right = 0
        for _ in range(16):
            known = []

            def first(ps, up, sums):
                for j, want in ((2, LONG), (3, 0)):
                    move = [(a + D // 2) // D for a in add([want] + [0] * (n - 1), neg(ps[1].ph[j]))]
                    sums["ct"][j] = [(a + b) % REST for a, b in zip(sums["ct"][j], move)]
                    ps[1].ph[j] = add(ps[1].ph[j], [D * a for a in move])

            def shift(ps, ko):
                c, step_ = ps[1], mul(A[3], A[2])[0] % Q
                x, d = (mul(c.ph[3], c.ph[2])[0] - part(c.ct, c.sk, c.lk, None, 3, 2)[0]) % Q, 0
                while abs(x - Q // 4) > 2**156:
                    x, d = (x + step_) % Q, d + 1
                known.append(x)
                c.lk[0] += d
                return [(ko[0] + UPS * d) % Q2] + ko[1:]
            r = run(net, 2, [0], first=first, shift=shift, more=dict(cells=cells) if cells else {})
            if not r or not r["passed"]:
                return False
            got = r["ms"][0]["c"][2][0]
            right += (got * Q // cells > known[0] if got > 1 else got == 1) == (r["ps"][0].ph[3][0] > 0)
        return right >= 15
    return play


@cache
def basis():
    """A reduced basis for shifts d of the opened key, weighted by 2^112, beside what d adds to the terms of pairs 2 and 3 modulo Q (textbook LLL in three dimensions)."""
    b = [[2**112, mul(A[3], A[2])[0] % Q, mul(A[3], A[0])[0] % Q], [0, Q, 0], [0, 0, Q]]
    dot = lambda x, y: sum(u * v for u, v in zip(x, y))
    def ortho():
        o = []
        for x in b:
            o.append([Fraction(u) - sum(dot(x, y) / dot(y, y) * y[i] for y in o) for i, u in enumerate(x)])
        return o
    k = 1
    while k < 3:
        for j in reversed(range(k)):
            y = ortho()[j]
            q = round(dot(b[k], y) / dot(y, y))
            b[k] = [u - q * v for u, v in zip(b[k], b[j])]
        o = ortho()
        if dot(o[k], o[k]) >= (Fraction(3, 4) - (dot(b[k], o[k - 1]) / dot(o[k - 1], o[k - 1])) ** 2) * dot(o[k - 1], o[k - 1]):
            k += 1
        else:
            b[k - 1], b[k], k = b[k], b[k - 1], max(k - 1, 1)
    return b, ortho(), dot


def both(net):
    """The cheater takes the phases +L and -L in two ciphertexts that meet a third, and one shift puts an edge at zero on both pairs. Under one mask the two bits differ only where the honest noise leads."""
    def first(ps, up, sums):
        for j, want in ((2, LONG * 15 // 8), (0, -LONG * 15 // 8), (3, 0)):
            move = [(a + D // 2) // D for a in add([want] + [0] * (n - 1), neg(ps[1].ph[j]))]
            sums["ct"][j] = [(a + b) % REST for a, b in zip(sums["ct"][j], move)]
            ps[1].ph[j] = add(ps[1].ph[j], [D * a for a in move])

    def shift(ps, ko):
        c, (b, o, dot) = ps[1], basis()
        rest = [0] + [Q // 4 - mul(c.ph[3], c.ph[k])[0] + part(c.ct, c.sk, c.lk, None, 3, k)[0] for k in (2, 0)]
        for x, y in reversed(list(zip(b, o))):
            q = round(dot(rest, y) / dot(y, y))
            rest = [u - q * v for u, v in zip(rest, x)]
        c.lk[0] -= rest[0] >> 112
        return [(ko[0] - UPS * (rest[0] >> 112)) % Q2] + ko[1:]
    seen = []
    for _ in range(150):
        r = run(net, 2, [0], first=first, shift=shift)
        if not r or not r["passed"]:
            return False
        a, b = r["ms"][0]["c"][2][0], r["ms"][0]["c"][3][0]
        seen += [(a == 1) == (r["ps"][0].ph[3][0] > 0)] * (a != b)
    BOTH.append((sum(seen), len(seen)))
    return len(seen) >= 8 and all(seen)


BOTH = []


def wrong(what, who=1, **moves):
    def play(net):
        r = run(net, 3, [who], **moves)
        return bool(r and r["passed"] and what(r))
    return play


not_sign = lambda r: r["v"][0][0] * pow(r["roots"][0], -1, P) % P not in (1, P - 1)
not_square = lambda r: (r["v"][2][0] + r["tie"][0] - r["v"][1][0] ** 2) % P != 0
if __name__ == "__main__":
    results = []

    def check(name, ok):
        results.append(ok)
        print("ok  " if ok else "FAIL", name)

    behind = [      # idle rules, their plays and the final check that still stops them
        ("carry range", "the range of a carry", [wrong(not_square, false_carry=(1, 7))], "check ties"),
        ("holder", "the holder of a carry from the record (a carry to a second party, or to none)", [wrong(not_square, 0, false_carry=(1, 0, 0)), wrong(not_square, withhold=1)], "check ties"),
        ("root", "the range of a root", [wrong(not_sign, false_root=P // 2)], "check squares"),
        ("end", "the end of a run at a refusal (a false root after a refused reply; these tests read no secret)", [wrong(not_sign, retry=True, false_root=1)], "check squares"),
    ]
    controls(check, [
        ("once", "a second pass through the key step and the products shows the session's secret, and the run ends well", [twice]),
        ("opened formed", "the coordinator names a hidden pair as opened and learns its products, or 12 slots of a key up to their signs", [named(2), named(3)]),
        ("mask", "with no mask on a product, a carry message shows the sign of an honest noise", [edge()]),
        ("mask apart", "with one mask for two pairs, two carry messages show the sign of an honest noise", [both]),
        ("check squares", "a false root gives a value that is no sign", [wrong(not_sign, false_root=1)]),
        ("check ties", "a false carry gives a false square under a true MAC", [wrong(lambda r: not_square(r) and exact(r, 2), false_carry=(1, x)) for x in (1, -1)]),
    ], idle=[
        ("cells formed", "the count of cells from the record (the whole term shows only the masked hint)", [edge(2**170)]),
        ("own product", "the removal of the own product", [edge()]),
    ] + [x[:3] for x in behind], honest=[honest(t) for t in (2, 3, 5, 17, 17)], make=Ring)
    for rule, _, plays, final in behind:
        check("control: the plays without '%s' work once '%s' is dropped too, and fail if only that check is dropped" % (rule, final),
              all(p(Ring(i, [rule, final])) and not p(Ring(i, [final])) for i, p in enumerate(plays)))
    r = run(Ring(1), 3, [1], false_carry=(1, 1), mend=True)
    check("a false carry that the coordinator takes out of the tie passes, and the tie is true", r["passed"] and not not_square(r))
    r = run(Ring(2), 3, [2], false_carry=(2, 1))
    check("a false carry to the honest holder of a pair that no opening reads passes, and shifts each slot by Q", r["passed"] and all((a - b * c + Q) % P == 0 for a, b, c in zip(total(r, 2), r["v"][3], r["v"][2])))
    r = next(filter(None, (run(Ring(k), 3, [1, 2], false_carry=(2, 1)) for k in range(4, 20))))      # the first run in which the false digit stays below T
    check("with two honest parties such a carry to the second one passes with the same shift, and the other pairs stay exact", all(p.passed for p in r["ps"][1:]) and exact(r, 1) and exact(r, 3) and all((a - b * c + Q) % P == 0 for a, b, c in zip(total(r, 2), r["v"][3], r["v"][2])))
    r = next(filter(None, (run(Ring(k), 3, [1, 2], false_carry=(1, 1), mend=True) for k in range(4, 20))))
    check("with two honest parties a false carry that the coordinator takes out of the tie passes too", all(p.passed for p in r["ps"][1:]) and not not_square(r) and not exact(r, 1))
    check("control: a run goes on after a refused reply once the rule on ends is dropped, and not under it", run(Ring(5, ["end"]), 3, [1], retry=True)["passed"] and not run(Ring(5), 3, [1], retry=True))
    print("  two pairs, 150 sessions: under all rules the guess was right in %d of the %d where the bits differ, and with one mask in %d of %d" % (*BOTH[0], *BOTH[1]))
    check("control: the play on the whole term works once the mask is dropped too", edge(2**170)(Ring(3, ["cells formed", "mask"])))
    cells = lambda m: [(run(x, 5, range(5), more=dict(cells=m), cells=m), {r for _, _, r in x.refused}) for x in (Ring(k, ["cells formed"]) for k in range(3))]
    check("control: three cells among five parties end honest runs, at a square with no root, and five cells do not", all(not x and why == {"root"} for x, why in cells(3)) and all(x and x["passed"] for x, _ in cells(5)))
    r = run(Ring(6, ["root"]), 3, [1], flip=True)
    check("with the range of a root alone dropped the other root of a square passes, and the value is still a sign; the range refuses it", r["passed"] and not not_sign(r) and not run(Ring(6), 3, [1], flip=True))
    print("%d of %d checks hold" % (sum(results), len(results)))
    sys.exit(0 if all(results) else 1)
