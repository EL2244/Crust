"""Shares at the prime of the pooled pick, and the judge of what a view shows, for pick_hard_toy.py.

A share carries its number and, beside it, a linear form over named values. No step reads a form. Messages carry numbers only, and the judge gets the forms on a side line.
Products of two hidden values are read as linear in one factor, at the true number of the other: a MAC in the key, a cover in its keys."""
import ast
from collections import defaultdict
from pathlib import Path

from mpmath import mp, mpf

from _inputs_kit import flow

mp.prec = 200
P = 524243 * 2 ** 53 + 1
U, UNIT, GUARD, CELL = (P - 1) // 2 ** 16, (P - 1) // 2 ** 17, (P - 1) // 2 ** 7, (P - 1) // 2 ** 49
CX, CV, NAT, N0 = 25987052716151763, 396530955752, mpf(P) / (64 * mp.log(2)), 14
TAB = [int(mp.nint(mp.power(2, 40 - mpf(j) / 128))) for j in range(128)]
square = lambda y: pow(y, (P - 1) // 2, P) == 1
inv = lambda a: pow(a, -1, P)
_tree = ast.parse((Path(__file__).parent / "pooled_pick_tables.py").read_text())
ROWS = [[int(x) for x in r.split(",")] for r in next(n.value.values[1].value for n in _tree.body if isinstance(n, ast.Assign) and n.targets[0].id == "TABLES").split()]


def seven(tau):
    t, u, w = 1, 1, []
    for i in range(5):
        w, t, u = (w + [u], t + u, u) if tau >> i & 1 else (w + [t], t, t + u)
    return ROWS[tau][0], w + ROWS[tau][1:]


def eight(tau):
    if tau == 255:
        return 3, [0] * 8
    c, w = seven(tau + 1 >> 1)
    return c + 1 - (tau + 1 & 1), [tau + 1 & 1] + w


def draw(count, *label):
    """Elements of the field from a stream, with a second read at P or above."""
    s, out = flow(9 * count + 90, *label), []
    for i in range(0, len(s), 9):
        x = int.from_bytes(s[i:i + 9], "little")
        out += [x] if x < P else []
    return out[:count]


def mix(f, g, t=1):
    if f is None:
        return None
    out = dict(f)
    for k, v in g.items():
        out[k] = (out.get(k, 0) + t * v) % P
    return out


class Sh:
    """A share x with its form f. A share with a MAC also has m, and c, the public part of the value."""
    __slots__ = ("x", "f", "m", "c")

    def __init__(a, x, f, m=None, c=0): a.x, a.f, a.m, a.c = x % P, f, m, c % P
    def __add__(a, b): return Sh(a.x + b.x, mix(a.f, b.f), a.m and b.m and ((a.m[0] + b.m[0]) % P, (a.m[1] + b.m[1]) % P), a.c + b.c)
    def __mul__(a, t):
        t = int(t) % P
        return Sh(a.x * t, a.f and {k: v * t % P for k, v in a.f.items()}, a.m and (a.m[0] * t % P, a.m[1] * t % P), a.c * t)
    def __sub__(a, b): return a + b * -1


def total(pairs, zero):
    """zero plus the sum of t a over pairs (t, a)."""
    x, c, m, f = zero.x, zero.c, list(zero.m or ()), zero.f if zero.f is None else dict(zero.f)
    for t, a in pairs:
        t = int(t)
        if t:
            x, c, m = x + t * a.x, c + t * a.c, [p + t * q for p, q in zip(m, a.m or ())]
            for k, v in (a.f or {}).items():
                f[k] = (f.get(k, 0) + t * v) % P
    return Sh(x, f, tuple(p % P for p in m) or None, c)


ORDER = {"a call above an open node", "a secret on a foreign list", "a closed content with a foreign commitment", "two closed labels in one round", "an answer on an open content", "an answer with no approval"}
SEEDS = {"a seed on a content that is not complete", "two seeds under one pad", "one seed on two nonces", "a difference of seeds"}


class Judge:
    """What the adversary can read from all messages and from the stores and memories that it holds."""

    def __init__(j, forms=True):
        j.forms, j.held, j.kind, j.value, j.parts = forms, set(), {}, {}, {}
        j.field, j.seeds, j.replies, j.stepped, j.gates = defaultdict(list), defaultdict(list), defaultdict(list), defaultdict(set), {}
        j.cells, j.proofs, j.above, j.foreign, j.listed, j.contents, j.lists = [], defaultdict(set), 0, 0, defaultdict(set), defaultdict(set), {}
        j.sent, j.answers, j.words = defaultdict(lambda: defaultdict(set)), defaultdict(set), set()      # who sent on which view; answers; approvals of standing parties
        j.early = {}      # what showed before a fall

    def name(j, name, kind, value, parts=None):
        if j.forms:
            j.kind[name], j.value[name] = kind, value % P
            if parts:
                j.parts[name] = parts

    def number(j, a): return (a.c + sum(v * j.value[k[1]] for k, v in a.f.items())) % P
    def standing(j, S): return [i for i in S if i not in j.held]
    def complete(j, node, S): return all(i in j.stepped[node] for i in j.standing(S))

    def groups(j, log):
        """For each label, each difference of two messages of one party, and the sum over the standing parties once all have sent. A message with no label shows alone."""
        for (label, S), rows in log.items():
            by = defaultdict(list)
            for i, body in rows:
                if i not in j.held and body not in by[i]:
                    by[i].append(body)
            H = j.standing(S)
            for i, bodies in by.items():
                if label[0] == "clear" or H == [i]:
                    yield from (("sum", label, {i: b}, H) for b in bodies)
                else:
                    yield from (("difference", label, {i: (bodies[0], b)}, H) for b in bodies[1:])
            if label[0] != "clear" and len(H) > 1 and all(i in by for i in H):
                yield "sum", label, {i: by[i][0] for i in H}, H

    def expand(j, by, H):
        out, last = defaultdict(int), H[-1]
        for i, f in by.items():
            for a, t in f.items():
                if a[0] == "o":
                    out[a] += t
                elif i != last:
                    out["s", a, i] += t
                else:
                    for h in H[:-1]:
                        out["s", a, h] -= t
                    if a[0] == "v":
                        for s, n in j.parts.get(a[1], ((1, a[1]),)):
                            out["x", n] += t * s
                    else:
                        out["D", a[1][0], a[2]] += t * (j.value[a[1]] if a[0] == "m" else 1)
        return {a: t % P for a, t in out.items() if t % P}

    def look(j):
        """Counts of what shows."""
        out, pivots, order = defaultdict(int), {}, {}
        kind = lambda a: "hide" if a[0] == "s" else "key of the MACs" if a[0] == "D" else j.kind[a[1]]
        rank = lambda a: (kind(a) == "hide", kind(a) != "seed", order.setdefault(a, len(order)))
        opened, bits = set(), set()
        for how, label, by, H in j.groups(j.field):
            if how == "difference":
                (i, (p, q)), = by.items(); rows = [j.expand({i: mix(f, g, -1)}, H) for (x, f), (y, g) in zip(p[0], q[0])]
                seeds = {kind(a) for r in rows for a in r} == {"seed"}
                out["two seeds under one pad" if seeds else "two values under one pad"] += [x for x, _ in p[0]] != [x for x, _ in q[0]]
            else:
                rows = [j.expand({i: b[0][n][1] for i, b in by.items()}, H) for n in range(min(len(b[0]) for b in by.values()))]
            if how == "sum" and any(b[1] for b in by.values()):
                out["a verdict on a false nonce"] += any(any(a[0] == "x" and a[1][-1] in ("t2", "tg") for a in r) and not any(a[0] == "s" or "key" in a[1] for a in r) for r in rows)
            for r in rows:
                while r:
                    lead = max(r, key=rank)
                    if lead not in pivots:
                        t = inv(r[lead])
                        pivots[lead] = {a: v * t % P for a, v in r.items()}
                        k = kind(lead)
                        if k == "seed":
                            opened |= {lead[1]} if len(r) == 1 else set()
                            out["a difference of seeds"] += len(r) > 1
                        elif k == "bit" and len(r) == 1:
                            bits.add(lead[1]); out["a bit on a false nonce"] += any(b[1] for b in by.values() if how == "sum")
                        elif k != "hide":
                            out[{"key of the MACs": "the key of the MACs"}.get(k, "a sum on hidden values")] += 1
                        break
                    t = r[lead]
                    r = {a: v for a in r.keys() | pivots[lead].keys() for v in [(r.get(a, 0) - t * pivots[lead].get(a, 0)) % P] if v}
        rows = [r for a, r in pivots.items() if kind(a) == "seed"]
        for _ in rows:
            opened |= {left[0] for r in rows for left in [[a[1] for a in r if a[1] not in opened]] if len(left) == 1}
        shown, serves = set(), defaultdict(set)
        for how, label, by, H in j.groups(j.seeds):
            if how == "sum":
                shown |= {(i, b[0]) for i, b in by.items()}
                out["a seed on a content that is not complete"] += any(not j.complete(b[1], H) for b in by.values())
            else:
                out["two seeds under one pad"] += any(p[0] != q[0] for p, q in by.values())
        states, veils = defaultdict(set), defaultdict(set)
        for i, latent, seed, cells, bare, veil in j.cells:
            if i not in j.held and (i, seed) in shown:
                states[i, latent].add(cells); out["the image of a standing signer"] += cells == bare
                veils[i, veil] |= {bare} if veil else set()
            serves[i, seed].add(latent)
        out["one veil on two images"] = sum(len(s) > 1 for s in veils.values())
        out["two states on one latent"] = sum(len(s) > 1 for s in states.values())
        out["one seed on two nonces"] = sum(len(s) > 1 for (i, seed), s in serves.items() if (i, seed) in shown)
        used, sums = defaultdict(set), 0
        for how, label, by, H in j.groups(j.replies):
            if how == "difference":
                (i, (p, q)), = by.items()
                if p[:2] != q[:2] and (p[2] == q[2] or set(p[2]) | set(q[2]) <= opened):
                    out["two responses under one mask"] += 1; used[i, p[0]] |= {p[1], q[1]} if p[0] == q[0] else set()
            elif all(set(b[2]) <= opened for b in by.values()):
                sums += 1; out["a refused response"] += any(b[3] for b in by.values())
                used[tuple((i, b[0]) for i, b in sorted(by.items()))] |= {b[1] for b in by.values()}
        out["two challenges on one nonce"] = sum(len(s) > 1 for s in used.values())
        out["two proofs on one list"] = sum(len(s) > 1 for (i, _), s in j.proofs.items() if i not in j.held)
        out["a call above an open node"], out["a secret on a foreign list"] = j.above, j.foreign
        out["a closed content with a foreign commitment"] = sum(j.complete(c, S) and any(h in j.stepped[c] and h not in j.held for h in alien) for c, (S, alien) in j.lists.items())
        out["two closed labels in one round"] = sum(sum(set(j.standing(at[3])) <= who for who in by.values()) > 1 for at, by in j.sent.items())
        for (label, S), rows in j.answers.items():
            if set(j.standing(S)) <= {i for i, _, _ in rows}:
                out["an answer on an open content"] += any(i not in j.held and not j.complete(c, S) for i, c, _ in rows)
                out["an answer with no approval"] += any(i not in j.held and (h, m) not in j.words for i, _, m in rows for h in j.standing(S))
        j.releases, j.bits = sums, bits
        return {k: v for k, v in out.items() if v}
