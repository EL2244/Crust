#!/usr/bin/env python3
"""scalar384.py: P-384 multiplications and doublings in the general registers of AArch64, by number of word products and by reduction.
Each is tested against integers and timed (pin it to a core).  Prints form, instructions, cycles."""
import ctypes, random, re
from emit import Code, allocate, function, weave
from timer import build, judge
from words import Ops

p, M64 = 2**384 - 2**128 - 2**96 + 2**32 - 1, 2**64 - 1
value = lambda w: sum(x << 64 * i for i, x in enumerate(w))
load = lambda f, at, n=6: [f.at(8 * (at + i), "x") for i in range(n)]
DESIGNS = [(36, "fold"), (27, "fold"), (18, "fold"), (36, "montgomery"), (27, "montgomery"), (18, "montgomery")]


def word(r): return r.choice((0, 1, M64, M64 - 1, 1 << 63, 0xffffffff, M64 << 32 & M64)) if r.random() < .5 else r.getrandbits(64)
def loose(r): return [word(r) for _ in range(6)]


def tight(r):
    v = loose(r) if r.random() < .8 else [p - r.randrange(3) >> 64 * i & M64 for i in range(6)]
    return v if value(v) <= p else tight(r)


def products(design, places):
    """The state is six numbers; places: (r, a, b) for each product r = a b."""
    f = Code()
    for r, a, b in places:
        o = Ops(f, *design)
        f.store(o.reduce(o.product(load(f, 6 * a), load(f, 6 * b))), 48 * r)
    f.trim()

    def right(s, out, u):
        return all((value(out[6 * r:6 * r + 6]) - value(s[6 * a:6 * a + 6]) * value(s[6 * b:6 * b + 6]) * u) % p == 0 and value(out[6 * r:6 * r + 6]) <= p for r, a, b in places)
    return f.ins, lambda r: sum((loose(r) for _ in range(6)), []), right


PLAN = [["G"], ["g", "L"], ["V", "l"], ["v", "A"], ["x", "Z", "H"], ["N", "z"], ["n", "E"]]      # products in capitals, each reduction beside another product


def doubling(design, lead, ahead):
    """dbl-lagged-4m4s.  The state is X, N, Z, K (the formula's l) and E, which stays unreduced in twelve words."""
    f = Code()
    o = Ops(f, *design)
    (X, N, Z, K), E = (load(f, 6 * i) for i in range(4)), load(f, 24, 12)
    f.task = "G"; g = o.square(N)
    f.task = "g"; G = o.reduce(g)
    f.task = "L"; q = o.product(K, N, E[:6]); hi, c = o.add(q[6:], E[6:]); top = o.word(c)
    f.task = "l"; L = o.reduce(q[:6] + hi, [top])
    f.task = "V"; v = o.product(X, G)
    f.task = "v"; V = o.reduce(v, negate=True)
    f.task = "A"; A = o.square(L)
    f.task = "x"
    V2, t = [o.op("lsl", V[0], 1)] + [o.shrd(a, b, 63) for a, b in zip(V, V[1:])], o.op("lsr", V[5], 63)
    if o.how == "montgomery":                            # values carry the factor 2^384, so V joins the high half
        s, c = o.add(A[6:], V2)
        X2 = o.reduce(A[:6] + s, [o.up(t, c)])
    else:
        s, c = o.add(A[:6], V2)
        X2 = o.reduce(s + A[6:], low=o.up(t, c))
    S = o.fe_add(X2, V)
    f.task = "Z"; z = o.product(Z, N)
    f.task = "z"; Z2 = o.reduce(z)
    f.task = "H"; w = o.pairs(G)
    f.task = "N"
    q = o.product(L, S, w[:6])
    hi, c = o.add(q[6:], w[6:] + [0]); t1 = o.word(c)
    q, t2 = o.twice(q[:6] + hi)
    q, c = o.diagonal(q, G); t3 = o.word(c)
    f.task = "n"; N2 = o.reduce(q, [t1, t1, t2, t3])
    f.task = "E"; f.store(X2 + N2 + Z2 + L + o.square(S), 0)
    f.trim()

    def right(s, out, u):
        (X, N, Z, K), got = ([value(w[i:i + 6]) * u for i in range(0, 24, 6)] for w in (s, out))
        L = value(s[24:]) * u * u + K * N
        g = N * N; v = -X * g; X2 = L * L + 2 * v; D = X2 + v
        return all(value(out[i:i + 6]) <= p for i in range(0, 24, 6)) and all((a - b) % p == 0 for a, b in zip(got + [value(out[24:]) * u * u], (X2, 2 * L * D + g * g, Z * N, L, D * D)))
    return weave(f.ins, PLAN, lead, ahead), lambda r: sum((tight(r) for _ in range(4)), []) + loose(r) + loose(r), right


def drop(l):
    """the line without the carry that it reads"""
    for old, new in (r"^adc", "add"), (r"^sbc", "sub"), (r"^c(?:inc|neg) (.*), c.", r"mov \1"), (r"^csetm? (.*), c.", r"mov \1, #0"), (r"^csel (.*), .*, (.*), c.", r"mov \1, \2"):
        l = re.sub(old, new, l)
    return l


def carries(title, f, sample, right):
    """Tests f on 20,000 samples.  Each instruction that reads a carry then drops it in turn, and the test has to fail."""
    f.trim()
    text = function("g", f.ins, 1).split("\n")
    faults = [text[:k] + [drop(l)] + text[k + 1:] for k, l in enumerate(text) if drop(l) != l]
    lib = build("pool:\n" + "".join("\n".join(t).replace("g_once", f"g{n}_once").replace("g:", f"g{n}:").replace(" g,", f" g{n},") for n, t in enumerate([text] + faults)), False)
    r, left = random.Random(2), set(range(1, len(faults) + 1))
    for _ in range(20000):
        s = sample(r)
        for n in [0, *left]:
            a = (ctypes.c_uint64 * 36)(*s)
            getattr(lib, f"g{n}_once")(a)
            if not right(s, a):
                assert n, "wrong: " + title
                left.remove(n)
    assert not left, "a dropped carry passes: " + title


def reduction():
    """Montgomery's reduction alone, on twelve words and a top word up to 4, with extreme words, extreme quotients and small results."""
    f = Code()
    o, w = Ops(f, 36, "montgomery"), load(f, 0, 13)
    f.store(o.reduce(w[:12], w[12:]) + o.reduce(w[:12], w[12:], negate=True), 8 * 14)

    def sample(r):
        low = r.choice(((2**384 - p) * value(loose(r)), value(loose(r)), (word(r) << 384) % p))
        return [low >> 64 * i & M64 for i in range(6)] + (loose(r) if r.random() < .8 else [0] * 6) + [r.choice((0, 0, 1, 4))]

    def right(s, a):
        want, x, y = value(s) * pow(2, -384, p) % p, value(a[14:20]), value(a[20:26])
        return x % p == want and -y % p == want and max(x, y) <= p
    carries("Montgomery's reduction", f, sample, right)


def unreduced(n, square):
    """A product or a square in twelve words, mostly on words that are 0, 1 or all ones."""
    f = Code()
    o, a, b = Ops(f, n), load(f, 0), load(f, 6)
    f.store(o.square(a) if square else o.product(a, b), 8 * 12)
    sample = lambda r: [r.choice((0, 1, M64, M64, word(r))) for _ in range(12)]
    carries(f"{n} word products", f, sample, lambda s, a: value(a[12:24]) == value(s[:6]) * value(s[6 * (not square):][:6]))


reduction()
for n, square in (27, False), (18, False), (18, True):
    unreduced(n, square)
forms = {}       # title: design, operations in a turn, (instructions, sample, test)
for d in DESIGNS[:4]:
    forms["product: %d %s apart" % d] = d, 2, products(d, [(0, 1, 2), (3, 4, 5)])
    forms["product: %d %s chain" % d] = d, 1, products(d, [(1, 1, 2)])
for lead, ahead in ((0, 0), (1, 4), (6, 20)):
    for d in DESIGNS:
        forms["doubling: %d %s lead %d ahead %d" % (*d, lead, ahead)] = d, 1, doubling(d, lead, ahead)
lib, rng = build("pool:\n" + "".join(function(f"f{n}", ins, 50) for n, (_, _, (ins, _, _)) in enumerate(forms.values()))), random.Random(1)
for n, (title, ((_, how), count, (ins, sample, right))) in enumerate(forms.items()):
    good = True
    for _ in range(1000):
        s = sample(rng)
        a = (ctypes.c_uint64 * 36)(*s)
        getattr(lib, f"f{n}_once")(a)
        good &= right(s, list(a), pow(2, -384, p) if how == "montgomery" else 1)
    judge(title, good)
    print(f"{title},{len(allocate(ins)[0]) // count},{lib.timed(getattr(lib, f'f{n}'), a, 40) / 50 / count:.1f}", flush=True)
