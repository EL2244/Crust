#!/usr/bin/env python3
"""neon384.py: a P-384 doubling (dbl-six-2m6s) in NEON on fourteen limbs, alone or with two of its multiplications, z v and g^2, in general registers.
Each form is tested against integers and timed (AArch64; pin it to a core).  Prints form, instructions, cycles,
for the fastest of the six orders that the scheduler gives for the form.
The state lies in memory, in pairs: tv = (v + A | v), wc = (W | .), m = (m | .), z."""
import ctypes, itertools, random
from emit import Code, allocate, arrange, function
from limbs28 import B, Lanes, Pairs, R, Single, p
from timer import build, judge

TIGHT = [-2**8] * 13 + [-2**25], [B - 1 + 2**8] * 13 + [2**25]
span = lambda k0, k1: ([k1 * l - k0 * h for l, h in zip(*TIGHT)], [k1 * h - k0 * l for l, h in zip(*TIGHT)])      # k1 tight values less k0
BOUNDS = dict(tv=(span(1, 2), span(1, 1)), wc=(TIGHT, TIGHT), m=(span(2, 1), span(2, 1)), z=(TIGHT, TIGHT))
AT = dict(gq=0, tv=224, wc=336, m=448, z=560, a=672, qw=784)
place = lambda n, i, l: AT[n] + 16 * (i % 7) + 8 * (i // 7) + 4 * l


def doubling(pool, shared, shifts):
    f = Code(pool)
    P, X = Pairs(f, shifts), Single(f)
    load = lambda n: P.load(AT[n], *zip(*BOUNDS[n]))

    def store(a, n):
        for i, l in itertools.product(range(14), (0, 1)) if n in BOUNDS else ():
            lo, hi = BOUNDS[n][l]
            assert lo[i] <= a[i % 7].lo[2 * (i // 7) + l] and a[i % 7].hi[2 * (i // 7) + l] <= hi[i]
        return P.store(a, AT[n])
    tv, wc, m = load("tv"), load("wc"), load("m")
    if shared:
        for i, x in enumerate(X.mul(X.element(load("z"), 0), X.element(tv, 1))):                          # z v
            assert TIGHT[0][i] <= x.lo[0] and x.hi[0] <= TIGHT[1][i]
            f("str", x.v.w, f"[x0, #{place('z', i, 0)}]", place=(place("z", i, 0), 4))
    P.sat = "ends", "middle"
    c = P.mul(tv, tv)                                                                                    # (v + A)^2 | g
    c = P.wide(P.sub(c, P.pick(c, None, 1), "d2"), P.pick(wc, None, 0), -1)
    a = store(P.shl(P.carry(c), 0, 2), "a")                                                              # A | 4 g
    if shared:
        g = X.element(a, 1, 2)
        G = X.mul(g, g, 3)                                                                               # 8 g^2
    else:
        half = [Lanes(P.op("sshr", "s4", x.v, 1), [t >> 1 for t in x.lo], [t >> 1 for t in x.hi]) for x in a]
        zg = store(P.carry(P.mul(P.pick(a, load("z"), 1), P.pick(half, tv, 1))), "z")                    # 8 g^2 | z v
    c = P.mul(a, P.pick(a, m, 0))                                                                        # Q | 4 m g
    qw = P.carry(P.sub(c, P.pick(None, c, 0), "d2"))                                                     # Q | w
    w = P.pick(qw, qw, 1)
    w2 = P.add(w, w)
    store(P.sub(qw, w2), "m")
    u = P.add(w2, P.pick(None, a, 0))                                                                    # 2 w | 2 w + A
    if shared:
        gq = []
        for k, (x, y) in enumerate(zip(X.element(store(qw, "qw"), 0), G)):
            f.store([x.v, y.v], AT["gq"] + 16 * k)
            gq.append(Lanes(f.at(AT["gq"] + 16 * k, "v"), x.lo + y.lo, x.hi + y.hi))
    P.sat = "ends",
    c = P.mul(u, u)
    u = store(P.carry(P.add(c, gq, "d2") if shared else P.wide(c, P.pick(qw, zg, 0))), "wc")             # W | (2 w + A)^2 + 8 g^2
    store(P.add(P.sub(P.pick(u, u, 1), P.pick(u, u, 0)), P.pick(a, None, 0)), "tv")
    f.trim()
    return f.ins


def right(run, s, shared, rnd):
    how = rnd.randrange(4)
    for n, i, l in itertools.product(BOUNDS, range(14), (0, 1)):
        lo, hi = BOUNDS[n][l][0][i], BOUNDS[n][l][1][i]
        s[place(n, i, l) // 4] = (rnd.choice((lo, hi)), hi, lo, rnd.randint(lo, hi))[how]
    get = lambda: [sum(s[place(n, i, l) // 4] << 28 * i for i in range(14)) * pow(R, -1, p) % p for n, l in (("tv", 0), ("tv", 1), ("wc", 0), ("m", 0), ("z", 1 - shared))]
    t, v, W, m, z = get()
    run(s)
    g = v * v; A = t * t - g - W; Q = A * A; w = 4 * m * g - Q; W = 4 * w * w + Q
    z, v = z * v, (2 * w + A) ** 2 + 8 * g * g - W
    return get() == [x % p for x in (v + A, v, W, Q - 2 * w, z)]


pool, forms = [], {}
for shared, shifts, model, hand, slack, reach in itertools.product((0, 1), ((), (0, 4)), ("n1", "v2"), (1, 3), (6, 30), (30, 60)):
    forms[f"{('alone', 'shared')[shared]}: shifts {len(shifts)} model {model} hand {hand} slack {slack} reach {reach}"] = shared, arrange(doubling(pool, shared, shifts), model, hand, slack, reach)
text = "".join(function(f"f{n}_{k}", ins, 50) for n, (_, orders) in enumerate(forms.values()) for k, ins in enumerate(orders))
lib, rnd = build(text + ".p2align 6\npool:\n" + "".join(f".word {', '.join(map(str, w))}\n" for w in pool)), random.Random(1)
for n, (title, (shared, orders)) in enumerate(forms.items()):
    times, s = [], (ctypes.c_int32 * 224)()
    for k in range(len(orders)):
        judge(title, all(right(getattr(lib, f"f{n}_{k}_once"), s, shared, rnd) for _ in range(100)))
        times.append(lib.timed(getattr(lib, f"f{n}_{k}"), s, 10) / 50)
    print(f"{title},{len(allocate(orders[times.index(min(times))])[0])},{min(times):.1f}", flush=True)
