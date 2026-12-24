"""Judge, Note and Choose of specs/moulin-majority.md (Algorithms 11 to 13) and the rule for three rounds, for moulin_lead_inputs.py."""
import itertools
import math

from _inputs_kit import *


def weight(xs, i, x=0):
    n = d = 1
    for j in xs:
        if j != i:
            n, d = n * (x - j) % PRIME, d * (i - j) % PRIME
    return n * pow(d, -1, PRIME) % PRIME


def at(points, x): return sum(y * weight(points, i, x) for i, y in points.items()) % PRIME
def fits(points, f): return all(at(dict(list(points.items())[:f + 1]), x) == y for x, y in list(points.items())[f + 1:])
def poly(rng, value, f): return [value] + [int(c) for c in rng.integers(0, PRIME, f)]
def value(co, x): return sum(c * pow(x, k, PRIME) for k, c in enumerate(co)) % PRIME


def decode(points, f):
    """The polynomial of degree f that misses few points, as f + 1 of its points, or None."""
    most = (len(points) - f - 1) // 2
    for xs in itertools.combinations(points, f + 1) if most >= 0 else ():
        g = {x: points[x] for x in xs}
        if sum(at(g, x) != y for x, y in points.items()) <= most:
            return g


def bound(T, N, f, j):
    e = N - T
    j0 = min(f, e) // 2
    return j if j <= j0 else j0 + 1 + (j if 2 * j <= e else e - j + math.comb(2 * j - e + 2, 2) - 1)


def among(pairs, out): return [p for p in pairs if not p & out]


def apart(pairs):
    out = []
    for p in pairs:
        if not any(p & x for x in out):
            out.append(p)
    return out


def least(pairs, most):
    ends = sorted(set().union(*pairs))
    for k in range(most + 1):
        for c in itertools.combinations(ends, k):
            if all(p & set(c) for p in pairs):
                return set(c)


def matching(cover, pairs):
    if not cover:
        return []
    for p in (x for x in pairs if cover[0] in x):
        rest = matching([i for i in cover if i not in p], among(pairs, p))
        if rest is not None:
            return [p] + rest


class Plan:
    """The state of section 10. T is the size of a set, which is max(T, 2f + 1) in helped Moulin."""

    def __init__(s, lead, N, T, f):
        s.lead, s.N, s.T, s.f = lead, N, T, f
        s.id, s.disp, s.late, s.susp, s.match, s.wide, s.stuck, s.failed = set(), [], [], set(), [], False, False, False

    def judge(s, lists):
        """It adds to the identified parties, and gives the open coordinate, if there is one."""
        while True:
            rest = [{x: y for x, y in c.items() if x not in s.id} for c in lists]
            k = next((k for k, c in enumerate(rest) if not fits(c, s.f)), None)
            if k is None:
                return None
            aside = among(s.match, s.id) if s.lead.keeps("no identified end") else s.match
            Y = {x: y for x, y in rest[k].items() if not any(x in p for p in aside)}
            g = decode(Y, s.f)
            if g is None or s.lead.keeps("the count") and sum(at(g, x) == y for x, y in Y.items()) < 2 * s.f + 1 - len(s.id) - len(aside):
                return lists[k]
            s.id |= {x for x, y in rest[k].items() if at(g, x) != y}

    def note(s, found):
        before, s.failed = set(s.id), True
        s.disp += [p for p in dict.fromkeys(found["pairs"]) if p not in s.disp]
        s.id |= set(found["cheaters"]) | {i for i in range(1, s.N + 1) if sum(i in p for p in s.disp) > s.f}
        s.late = [i for i in s.late if i not in found["silent"]] + list(found["silent"])
        left = s.judge(found["lists"]) if found["lists"] else None
        if left is None or s.id != before:
            return
        g = None if s.wide else decode(left, s.f)
        if s.wide:
            s.stuck, s.late = s.stuck or not s.late, s.late[1:]
        elif g is not None:
            s.susp |= {x for x, y in left.items() if at(g, x) != y}
        else:
            s.wide, s.susp = True, set()

    def choose(s):
        """The signers and the allowed parties, or None."""
        e, marked = s.N - s.T, s.id | set(s.late) | s.susp
        if s.susp and len(marked) + len(apart(among(s.disp, marked))) > min(s.f, e) // 2:
            s.wide, s.susp = True, set()
        s.wide = s.wide and 2 * len(s.id) < s.f
        out = s.id | s.susp
        for i in reversed(s.late):
            if least(among(s.disp, out | {i}), e - len(out | {i})) is None:
                break
            out = out | {i}
        live = among(s.disp, out)
        for j in reversed(range(len(apart(live)) + 1)):
            both = apart(live)[:j]
            more = out.union(*both)
            cover = least(among(live, more), e - len(more))
            if cover is not None and not s.stuck:
                s.match = both + matching(sorted(cover), among(live, more)) if s.lead.keeps("pairs are disjoint") else live
                allowed = [i for i in range(1, s.N + 1) if i not in more | cover]
                return allowed if s.wide else allowed[:s.T], allowed


class Fallback:
    """Algorithm 3 of the specification for three rounds, on periods of 32 attempts."""

    def __init__(s): s.spent, s.n3, s.m3, s.zeros, s.rows = 0, 0, 0, False, {}

    def kind(s, request, wary):
        if s.spent >= 32:
            s.spent, s.n3, s.m3, s.zeros = 0, 0, 0, False
        s.zeros = s.zeros or s.m3 >= s.n3 / 2 + 3
        return 6 if wary or s.rows.get(request, 0) >= 5 or s.zeros else 3

    def count(s, request, kind, n, signed, zeros):
        s.spent, s.zeros = s.spent + n, s.zeros or zeros
        if kind == 3:
            s.n3, s.m3 = s.n3 + n, s.m3 + n - signed
        s.rows[request] = 0 if signed else s.rows.get(request, 0) + (n if kind == 3 else 0)
