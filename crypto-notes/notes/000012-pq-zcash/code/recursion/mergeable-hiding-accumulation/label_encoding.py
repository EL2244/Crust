# Encodes and decodes the oracle's list of strings as in the proof of Lemma 5,
# for a generic module over Z, with an adaptive prover and verifier.
import random
from fractions import Fraction as Fr


def add(a, b, c=1):
    r = dict(a)
    for k, x in b.items():
        r[k] = r.get(k, 0) + c * x
    return {k: x for k, x in r.items() if x}


key = lambda v: tuple(sorted(v.items()))


class Span:  # rows (formal vector, value); reduce on base coordinates only
    def __init__(s):
        s.rows = []

    def red(s, v):
        v = {k: Fr(x) for k, x in v.items()}
        val = {}
        for p, row, rv in s.rows:
            if p in v:
                c = v[p]
                v = add(v, row, -c)
                val = add(val, rv, c)
        return v, val

    def put(s, v, val):
        r, x = s.red(v)
        x = add({k: Fr(y) for k, y in val.items()}, x, -1)
        b = [k for k in r if k[0] == 'b']
        if not b:
            return False
        c = r[b[0]]
        s.rows.append((b[0], {k: y / c for k, y in r.items()}, {k: y / c for k, y in x.items()}))
        return True


def prover(seed, ask):  # adaptive: choices depend on answers
    g = random.Random(seed)
    P = [ask('g', i) for i in range(3)]
    for i in range(12):
        x = P[(g.randrange(99) + P[-1]) % len(P)]
        y = P[(g.randrange(99) + P[-2]) % len(P)]
        P.append(ask('l', x, y, g.choice([1, -1, 2, 0])))
    return [P[(g.randrange(99) + P[-1]) % len(P)] for _ in range(4)]


def verifier(seed, msg, ask):
    g = random.Random(seed + 7)
    H = list(msg) + [ask('g', 0), 12345]
    for i in range(14):
        x = H[(g.randrange(99) + (H[-1] or 0)) % len(H)]
        y = g.choice(H)
        a = ask('l', x, y, g.choice([1, -1, 2, 0]))
        if a is not None:
            H.append(a)


def trial(seed, Q=30):
    X = random.sample(range(10**6, 10**12), Q)
    xi = {}
    inv = {}
    idx = {}

    def lab(v):
        if key(v) not in xi:
            s = X[len(xi)]
            idx[s] = len(xi)
            xi[key(v)] = s
            inv[s] = v
        return xi[key(v)]

    def real(op, *a):
        if op == 'g':
            return lab({('n', a[0]): 1})
        if a[0] not in inv or a[1] not in inv:
            return None
        return lab(add(inv[a[0]], inv[a[1]], a[2]))

    msg = prover(seed, real)
    old = len(xi)

    def Vrun(isbase, answer):
        f = {}
        R = Span()
        st = [0]

        def ask(op, *a):
            st[0] += 1
            if op == 'g':
                v = {('n', a[0]): 1}
            else:
                for pos, s in enumerate(a[:2]):
                    if s not in f and isbase(st[0], pos, s):
                        f[s] = {('b', s): 1}
                if a[0] not in f or a[1] not in f:
                    return None
                v = add(f[a[0]], f[a[1]], a[2])
            for s in f:
                if not R.red(add(v, f[s], -1))[0]:
                    return s
            s = answer(st[0], list(f), op, a)
            if s in f:
                assert R.put(add(v, f[s], -1), {})
            else:
                f[s] = v
            return s

        verifier(seed, msg, ask)
        return f, R

    flags = set()
    rel = {}
    raw = []

    def ib(t, p, s):
        if s in inv:
            flags.add((t, p))
            return True

    def an(t, seen, op, a):
        s = real(op, *a)
        if s in seen:
            rel[t] = seen.index(s)
        else:
            raw.append(s)
        return s

    f, R = Vrun(ib, an)
    piv = {}
    seen = list(f)
    for s in sorted([s for s in f if idx[s] < old], key=idx.get):
        if R.put(f[s], inv[s]):
            piv[idx[s]] = seen.index(s)
    raw += [s for s in X[:old] if s not in f] + X[len(xi) :]
    j = len(flags)
    assert len(piv) + len(rel) == j and len(raw) == Q - j
    # decode from (msg, flags, rel, piv, raw)
    it = iter(raw)
    vraw = []

    def an2(t, seen, op, a):
        if t in rel:
            return seen[rel[t]]
        vraw.append(next(it))
        return vraw[-1]

    f2, R2 = Vrun(lambda t, p, s: (t, p) in flags, an2)
    seen = list(f2)
    x2 = {}
    i2 = {}
    out = []

    def lab2(v):
        if key(v) in x2:
            return x2[key(v)]
        s = None
        if len(out) in piv:
            s = seen[piv[len(out)]]
            R2.put(f2[s], v)
        else:
            for c in seen:
                r, val = R2.red(f2[c])
                if all(k[0] == 'n' for k in r) and not add(add(r, val), v, -1):
                    s = c
        if s is None:
            s = next(it)
        out.append(s)
        x2[key(v)] = s
        i2[s] = v
        return s

    prover(seed, lambda op, *a: lab2({('n', a[0]): 1}) if op == 'g' else lab2(add(i2[a[0]], i2[a[1]], a[2])))
    out += [s for s in vraw if s not in i2] + list(it)
    return out == X, j, len(rel)


random.seed(5)
T = [trial(s) for s in range(3000)]
print(
    "encode/decode ok",
    sum(t[0] for t in T),
    "/3000; with relations",
    sum(t[2] > 0 for t in T),
    "mean base",
    sum(t[1] for t in T) / 3000,
)
