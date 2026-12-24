"""The adder on shares, the bytes of a session and two coordinators of the stateless signer for four parties, for four_schedule_costs.py."""
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import product
from operator import xor

import numpy as np

N1, N2, POLY = 1280, 1536, 736      # values of a nonce and of a commitment; bytes of a polynomial
# A plan gives b, kappa, the widths of the digits and the nodes, as in Table 4 of specs/nunatak-stateless.md.
NONCE = (17, 3, (2, 3, 3, 3, 3, 3), ((0, 1), (2, 3), (4, 5), (6, 7, 8)))
PAIRS = (15, 4, (3, 3, 3, 3, 3), ((0, 1), (2, 3), (5, 6, 4)))      # step 2 of the protocol
GROUPS = (15, 4, (3, 3, 3, 3, 3), ((0, 1, 2), (5, 3, 4)))      # plan 1 of the specification


def adder(plan, A, B, r, rng, flip=None):
    """The rounding of A + B + r, formed from the halves of the two evaluators, and counts for one coefficient. flip names a dealt bit that arrives flipped.
    A wire holds both halves and the dealer's value. A linear value is a constant and a list of coefficients with wires."""
    b, top, digits, nodes = plan
    count, now, made, one = Counter(), [0], {}, np.ones(len(r), bool)
    bit = lambda v, i: (v >> i & 1).astype(bool)
    draw = lambda: rng.integers(0, 2, len(r)).astype(bool)

    def deal(x):
        h = draw()
        count["dealt", now[0]] += 1
        count["dealt"] += 1
        return h, x ^ h ^ (count["dealt"] == flip), x

    def show(value):
        """Each evaluator sends its share under its half of a new mask."""
        h = draw(), draw()
        count["opened", now[0]] += 1
        count["opened"] += 1
        count["products"] += len(value[1])
        share = lambda e: reduce(xor, [c & w[e] for c, w in value[1]], h[e])
        return value[0] ^ share(0) ^ share(1), (*h, h[0] ^ h[1]), count["opened"]

    def masks(T):
        key = tuple(t[2] for t in T)
        if len(T) > 1 and key not in made:
            made[key] = deal(masks(T[:-1])[2] & T[-1][1][2])
        return made.get(key, T[0][1])

    def expand(T):
        """The product of opened values, as a linear value in masks and their products."""
        rest = lambda s: reduce(np.logical_and, [t[0] for i, t in enumerate(T) if not s >> i & 1], one)
        return rest(0), [(rest(s), masks(sorted((t for i, t in enumerate(T) if s >> i & 1), key=lambda t: t[2]))) for s in range(1, 2 ** len(T))]

    k, a = (~one, ~one, ~one), []
    for i in range(b + top):
        x, y = bit(A, i), bit(B, i)
        a.append((x ^ k[0], y ^ k[1], x ^ y ^ k[2]))
        if i < b + top - 1:
            k = deal(x & y | k[2] & (x ^ y))
    values, low = [], 0
    for u in digits:
        m = {1 << j: a[low + j] for j in range(u)}
        for s in range(1, 2 ** u):
            m[s] = m.get(s) or deal(m[s & -s][2] & m[s - (s & -s)][2])
        form = lambda f: np.array([[sum(f(t + d) for t in range(2 ** u) if t & s == t) % 2 for s in range(2 ** u)] for d in range(2 ** u)], bool)[r >> low & 2 ** u - 1]
        values.append([(c[:, 0], [(c[:, s], m[s]) for s in range(1, 2 ** u)]) for c in (form(lambda v: v >= 2 ** u), form(lambda v: v == 2 ** u - 1))])
        low += u
    pre = [None, a[b]]
    for i in range(2, top):
        pre.append(deal(a[b + i - 1][2] & pre[-1][2]))
    when, needs = [0] * len(digits), {}
    for n in nodes:
        when.append(1 + max(when[c] for c in n))
    for x in reversed(range(len(nodes))):
        needs.update({c: i > 0 or needs.get(len(digits) + x, False) for i, c in enumerate(nodes[x])})
    for x, n in enumerate(nodes, len(digits)):      # the nodes stand in the order of their exchanges
        now[0] = when[x]
        G, P = [show(values[c][0]) for c in n[:-1]], {i: show(values[c][1]) for i, c in enumerate(n) if needs[c]}
        parts = [values[n[-1]][0]] + [expand([g] + [P[j] for j in range(i + 1, len(n))]) for i, g in enumerate(G)]
        values.append([(reduce(xor, [p[0] for p in parts]), sum((p[1] for p in parts), [])), needs.get(x) and expand(list(P.values()))])
    now[0] += 1
    e, m, _ = show(values[-1][0])
    t = [None] + [deal(pre[i][2] & m[2]) for i in range(1, top)]
    now[0] += 1
    shown = [show((e, [(one, a[b]), (one, m)]))] + [show((~one, [(one, a[b + i]), (e, pre[i]), (one, t[i])])) for i in range(1, top)]
    return (sum((o ^ eta[0] ^ eta[1]).astype(np.int64) << i for i, (o, eta, _) in enumerate(shown)) + (r >> b)) % 2 ** top, count


@cache
def counts(plan): return adder(plan, *np.zeros((3, 1), np.int64), np.random.default_rng(0))[1]


def five_levels(slots):
    """Bytes of levels and of coins, by Algorithm C1 of specs/nunatak.md."""
    values = 15 + 2
    for i in (4, 3, 2, 1):
        L = next(x for x in range(1, slots + 1) if x ** i >= slots)
        values, slots = values + 2 * L - 2, -(-slots // L)
    return 32 * values, 64 + 5 * 32


def halving(slots):
    """The same for 16 lanes and then halving: 15 values, two for each halving and two more in the last one."""
    h = (slots - 1).bit_length()
    return 32 * (15 + 2 * h + 2), 64 + 32 * (h + 1)


# What a form fixes: the plan for w, the proofs, bytes of a tag, of a reply with no content, of the MACs on a fact and of the length and MAC of a message under a dealt
# pair key, and whether a party that owes nothing replies.
SPEC = dict(plan=GROUPS, proof=five_levels, tag=27, reply=73, macs=32 + 4 * 32, link=4 + 32, idle=1)
DESIGN = dict(plan=PAIRS, proof=halving, tag=26, reply=73 + 32, macs=32 + 3 * 32, link=4 + 32, idle=0)


def rounding(F, plan, values, tags):
    """Bytes that D, E1 and E2 send in steps 1 to 5, on this number of coefficients."""
    c, plane = counts(plan), values // 8
    D, E = (sum(F["proof"](values // 16 * n)) for n in (2 * c["dealt"], c["products"]))
    E += 6 * F["reply"] + 7 * F["link"] + (c["opened"] + plan[1]) * plane + 64 + 128 + 32      # V_P, a pair with its hash, the MAC on masks
    return np.array([6 * F["reply"] + 8 * F["link"] + c["dealt"] * plane + D + 2 * (32 + tags * F["tag"] + 128), E, E], float)


def nonces(F, k):
    """A session for k nonces. In the design the report on g rides on the next reply."""
    return rounding(F, NONCE, k * N1, 0) + np.array([0, 1, 1]) * (k * (485 + F["macs"]) + 2 * F["idle"] * F["reply"])


def attempts(F, listed, ends):
    """A session for attempts. listed gives the attempts on each nonce, and ends its failures of (T1), its failures of (T2) and its pass: F, S or None."""
    T, n, last = F["tag"], sum(listed), [x[2] for x in ends]
    signs = next((x for x in last if x != "F"), None) == "S"
    w, h, high = sum(x[0] for x in ends), sum(x[1] for x in ends), last.count("F")
    facts = (w + h) * (9 + F["macs"]) + high * (5 + F["macs"])
    seven = w * (2 + POLY + T) + h * (1 + 6 * POLY + T) + (len(last) - last.count(None)) * (1 + 11 * POLY + 2 * T)
    eight = len(last) + high * (5 + POLY + T) + signs * (4 + 5 * POLY + T + N1 * 11 // 8)
    E1 = (5 if F["idle"] else 1 + bool(signs or high)) * F["reply"] + F["link"] + seven + facts + signs * (4 + 3309)
    E2 = (4 if F["idle"] else 2) * F["reply"] + 2 * F["link"] + n * (6 * POLY + T) + eight + facts
    return rounding(F, F["plan"], n * N2, 6 * n + 5 * len(listed)) + [0, E1, E2], signs


# A coordinator takes a state and gives rounds, nonces to round first, the list of (place, attempts) and the marks of the nonces from the least one that has not failed:
# o is open, w holds a pass that waits, f has failed and u has no rounding. The rounds end with step 7, or with the session in the specification.
def in_turn(state, n, spare, J, **_):
    """Algorithm 22 of the specification: one session at a time, of 8 and 11 rounds."""
    marks = state[0].ljust(n + spare, "u")
    k = marks.count("u") if "u" in marks[:n] else 0
    marks = marks.replace("u", "o") if k else marks
    return 8 * bool(k) + 11, k, [(i, J) for i, x in enumerate(marks[:n]) if x != "f"], marks, 0


def ahead(state, n, spare, J, wait="", beside=False):
    """The schedule of Table 1 of proofs/stateless-four.md. It keeps n nonces open within the span of four, lists no nonce above a pass that waits, lists that pass alone on its nonce, and rounds spare nonces with one that
    it needs. The deal for attempts overlaps the last round for nonces. Else a deal follows step 7 if no new attempt passed, and step 8 if one did. With wait = "all" a later deal
    follows step 8, or step 9 if its list rests on the failure of a nonce in the last session. With wait = "attempts" this holds for lists of attempts alone.
    With beside, a spare nonce is rounded beside each session for attempts."""
    marks, ready, passed, failed = state
    need = 0 if "w" in marks else max(0, min(n - marks.count("o"), 4 - len(marks)))
    first = need > ready
    k = need - ready + spare if first or beside and "w" not in marks else 0
    marks += "o" * need
    listed = [(i, J if x == "o" else 1) for i, x in enumerate(marks[:marks.find("w") + 1] or marks) if x != "f"]
    waits = wait == "all" and state != START or wait == "attempts" and not first
    before = 1 + (failed < listed[-1][0]) if waits else passed
    return before + (7 if first else 1) + 8, k, listed, marks, ready + k - need


def after(marks, ready, listed, last):
    """The next state (marks, spare nonces, whether a new attempt passed, the least place that failed), and the number of nonces that leave the marks."""
    new = list(marks)
    for (i, _), x in zip(listed, last):
        new[i] = {"F": "f", "S": "w", None: new[i]}[x]
    rest = "".join(new).lstrip("f")
    gone = len(new) - len(rest)
    failed = min([max(i - gone, -1) for (i, _), x in zip(listed, last) if x == "F"], default=9)
    return (rest.rstrip("u"), ready, any(x and marks[i] == "o" for (i, _), x in zip(listed, last)), failed), gone


START = ("", 0, False, 9)
def closing(lead): return 0 if lead is in_turn else 2      # steps 8 and 9 of the session that signs


def play(F, lead, row, verdict, **rule):
    """One signature. verdict(nu, a) is w, h, F or S. Gives rounds, bytes of D, E1 and E2, attempts and nonces."""
    state, base, at, total = START, 0, Counter(), np.zeros(6)
    while True:
        rounds, k, listed, marks, ready = lead(state, *row, **rule)
        ends = []
        for i, J in listed:
            seen = ""
            while len(seen) < J and seen[-1:] not in ("F", "S"):
                seen += verdict(base + i, at[base + i] + len(seen))
            at[base + i] += len(seen.rstrip("FS"))
            ends.append((seen.count("w"), seen.count("h"), seen[-1] if seen[-1] in "FS" else None))
        sent, signs = attempts(F, [J for _, J in listed], ends)
        total += [rounds + signs * closing(lead), *(sent + (nonces(F, k) if k else 0)), sum(J for _, J in listed), k]
        if signs:
            return total
        state, gone = after(marks, ready, listed, [x[2] for x in ends])
        base += gone


def chain(F, lead, row, chance, last=3000, **rule):
    """The means of play() for independent verdicts with these chances, and the chance to end in each round. The sum is exact up to the mass that is left after the last round."""
    low = chance["w"] + chance["h"]

    def one(mark, J):
        if mark == "w":
            return [(1.0, (0, 0, "S"))]
        fails = sum(j * low ** j for j in range(J)) / sum(low ** j for j in range(J))
        split = lambda m, x: (m * chance["w"] / low, m * chance["h"] / low, x)
        return [(low ** J, split(J, None))] + [((1 - low ** J) * chance[x] / (1 - low), split(fails, x)) for x in "FS"]

    @cache
    def moves(state):
        rounds, k, listed, marks, ready = lead(state, *row, **rule)
        out, cost = Counter(), np.array([0, 0, 0, sum(J for _, J in listed), k], float)
        cost[:3] += nonces(F, k) if k else 0
        for case in product(*[one(marks[i], J) for i, J in listed]):
            p, ends = np.prod([x[0] for x in case]), [x[1] for x in case]
            sent, signs = attempts(F, [J for _, J in listed], ends)
            cost[:3] += p * sent
            out[None if signs else after(marks, ready, listed, [x[2] for x in ends])[0]] += p
        return rounds, cost, out

    mass, done, total = defaultdict(Counter), np.zeros(last + 40), np.zeros(5)
    mass[0][START] = 1.0
    for t in range(last):
        for state, m in mass.pop(t, {}).items():
            rounds, cost, out = moves(state)
            total += m * cost
            for new, p in out.items():
                if new is None:
                    done[t + rounds + closing(lead)] += m * p
                else:
                    mass[t + rounds][new] += m * p
    return np.array([done @ np.arange(len(done)), *total]), done
