"""The largest counts of a session's plan in Gyre on an untrusted log, over all sizes that the rules allow.

Run: python3 async_plan_bounds.py   (about a minute)
It serves the premise Plan in section 1 of proofs/gyre-async.md: attempts, values of a step, rounds of a proof and columns of a dealing.
The counts follow A4 and A7 to A9 of specs/gyre-async-bytes.md, with D4, J3 and K6 of specs/gyre-async.md. Signing runs over each f, T, M,
degree e, count B of attempts in the namespace and count of dealers. A resharing runs from each such committee to each N', at the largest
degree d' there, since only the rows of dealing 1 read d' and they grow with it. Controls: the functions meet cases that are worked out
term by term from the specification, four planted undercounts miss them, and with no freed masks B = 32 gives 32 attempts.
"""
import numpy as np

lg = lambda x: (int(x) - 1).bit_length()
up = lambda x, y: -(-x // y)
OWN, BITS, COORDS = 137077, 3584, 1536
SIGN = (80453 + 5635, 5660 + 5635, 2830, 10 * COORDS, 6 * COORDS, 2 * COORDS, 2 * COORDS, 2 * COORDS, COORDS, COORDS)  # Multiply steps of Table A3
OPEN = (COORDS, 308, 2816, 640)
plant = None


def needs(f, M, e, own, steps):
    """need_1 with proved steps and without, need_2, and the most rounds in boxes K and M."""
    bare = own + e * f * len(steps)
    rounds = lambda n: lg(up(n, f + 1)) + lg(f + 1) * (plant != "rounds")
    later = sum((f if plant == "zeros" else f * f) * up(n, f + 1) + M * e * (f + 1 + 2 * rounds(n) + 4) for n in steps) + e
    return bare + sum(e * M * (2 * lg(n) + 4) for n in steps), bare, later, lg(max(steps)), rounds(max(steps))


def making(N, d, keygen):
    """The own values and the Multiply steps of a resharing or key generation toward N positions at degree d."""
    bits = (3 if keygen and plant != "chunks" else 1) * BITS * N + 8
    return (11292 + 2828 * d + bits, [5640 + bits, 5640]) if keygen else (1280 * d + bits, [bits])


def columns(f, e, rows, share=0):
    """U: column 0, the rows with the masks of the dealing's proof, and the share with its bits."""
    chunks = up(share, 1280)
    rounds = lg(chunks * (BITS + COORDS)) if share else 0
    return 1 + up(rows + (e * (2 * rounds + 4) if share else 0), f + 1) + up(share + chunks * BITS, f + 1)


def later_rows(need, f, T, counted):
    """The rows of dealing 2, and of dealing 3 when only T dealings count in DEAL 2."""
    second = up(need, counted - f)
    return second, np.maximum(up(need - second * (T - f), T - f), 0) * (plant != "third")


def signing(f, T, M, e, table, free=True):
    """For B from 1 to 32: tau*, and the most rows of each dealing."""
    counted = np.arange(T, M + 1)
    rows = np.maximum(up(table[1:33, 0], M - f), up(table[1, 0], T - f))
    modes = [k for k, allowed in ((0, T <= 3 * f or not free), (1, M > 3 * f and free)) if allowed]
    tau = np.stack([np.searchsorted(table[:, k], rows[:, None] * (counted - f), side="right") - 1 for k in modes])
    second, third = later_rows(table[tau, 2], f, T, counted)
    return tau.max((0, 2)), rows, second.max((0, 2)), third.max((0, 2))


def committees():
    for f in range(1, 64):
        for T in range(2 * f + 1, 129):
            most = T + min(f, 128 - T)
            for M in range(T, most + 1):
                for e in {12 if T + a <= 38 else 16 for a in (M - T, most - T)}:
                    yield f, T, M, e


tables, best = {}, {}


def table(f, M, e):
    if (f, M, e) not in tables:
        tables[f, M, e] = np.array([(0,) * 5] + [needs(f, M, e, OWN * k, [n * k for n in SIGN]) for k in range(1, 70)], dtype=np.int64)
    return tables[f, M, e]


def keep(name, value, where):
    if value > best.get(name, (0,))[0]:
        best[name] = (int(value), where)


degree = {N: max(f + min(f, N - T) for f in range(1, N) for T in range(2 * f + 1, N + 1)) for N in range(3, 129)}
count, fixed, toward = 0, 0, {}
for f, T, M, e in committees():
    count += 1
    x, where = table(f, M, e), f"f = {f}, T = {T}, M = {M}, e = {e}"
    tau, *rows = signing(f, T, M, e, x)
    assert tau.max() < len(x) - 1 and tau.min() >= 1
    fixed = max(fixed, signing(f, T, M, e, x, False)[0][-1])
    keep("signing: attempts", tau.max(), where)
    keep("signing: rounds in box K", x[tau.max(), 3], where)
    keep("signing: rounds in box M", x[tau.max(), 4], where)
    for b, r in enumerate(rows):
        keep(f"signing: columns in dealing {b + 1}", columns(f, e, r.max(), 1280 * (b == 0)), where)
    if (f, M, e) not in toward:
        toward[f, M, e] = np.array([needs(f, M, e, *making(N, d, False)) for N, d in degree.items()], dtype=np.int64)
    y = toward[f, M, e]
    second, third = later_rows(y[:, 2:3], f, T, np.arange(T, M + 1))
    keep("resharing: rounds in box K", y[:, 3].max(), where)
    keep("resharing: rounds in box M", y[:, 4].max(), where)
    for b, r in enumerate((up(y[:, 0], T - f), second, third)):
        keep(f"resharing: columns in dealing {b + 1}", columns(f, e, r.max(), 2828 * (b == 0)), where)
for N in range(3, 129):
    for f in range(1, N):
        for T in range(2 * f + 1, N + 1):
            a = min(f, N - T)
            e, plan = 12 if T + a <= 38 else 16, making(N, f + a, True)
            keep("resharing: values of a step", max(*making(N, f + a, False)[1], 12 + COORDS * N + a * (1280 + BITS)), f"N' = {N}")  # or the opening after FIX
            keep("key generation: values of a step", max(*plan[1], 3 * COORDS * N + a * (2828 + 3 * BITS)), f"N = {N}")
            for M in range(T, T + a + 1):
                first, _, later, K, P = needs(f, M, e, *plan)
                where = f"N = {N}, f = {f}, T = {T}, M = {M}"
                keep("key generation: rounds in box K", K, where)
                keep("key generation: rounds in box M", P, where)
                keep("key generation: columns in dealing 1", columns(f, e, up(first, T - f)), where)
                keep("key generation: columns in dealing 2", columns(f, e, up(later, T - f)), where)  # most at T dealers, and dealing 3 needs fewer rows
print(f"{count:,} choices of f, T, M and e")
for name, (value, where) in sorted(best.items()):
    print(f"   {name}: {value:,}, first at {where}")
step = max(SIGN + OPEN) * best["signing: attempts"][0]
most = lambda word: max(v for k, (v, _) in best.items() if word in k)
print(f"a step of signing has at most {max(SIGN + OPEN):,} values an attempt and {step:,} in all, so each step has under 2^{lg(max(step, most('values')) + 1)}")
print(f"rounds of a proof: at most {most('rounds')}, and {lg(BITS + COORDS)} or {lg(3 * (BITS + COORDS))} in a dealing; columns: at most {most('columns'):,}, so lg U is at most {lg(most('columns'))}")



def worked():
    """Each pair is a count of the functions above and the same count term by term."""
    tables.clear()
    x, top, free = table(2, 6, 12), table(1, 3, 12), table(1, 108, 16)
    return (
        (x[2, 0], 2 * 137077 + 10 * 2 * 12 + 6 * 12 * (2 * (18 + 15 + 13 + 15 + 15 + 3 * 13 + 2 * 12) + 10 * 4)),  # need_1 at f = 2, T = 5, M = 6, B = 2
        (signing(2, 5, 6, 12, x)[1][1], 297290 // 4 + 1),
        (x[2, 2], 4 * (57392 + 7530 + 1887 + 10240 + 6144 + 3 * 2048 + 2 * 1024) + 6 * 12 * (10 * 7 + 2 * (18 + 15 + 13 + 16 + 15 + 3 * 13 + 2 * 12)) + 12),
        (tuple(x[2, 3:]), (18, 16 + 2)),
        (later_rows(390752, 2, 5, 6), (390752 // 4, (390752 - 3 * 97688) // 3 + 1)),
        (making(7, 3, False), (1280 * 3 + 7 * 3584 + 8, [25096])),  # toward N' = 7, T' = 6, f' = 2
        (making(7, 3, True), (11280 + 12 + 2828 * 3 + 7 * 3 * 3584 + 8, [5640 + 75264 + 8, 5640])),
        ([columns(1, 12, 100, share) for share in (0, 1280, 2828)], [1 + 50, 1 + (100 + 30 * 12) // 2 + 4864 // 2, 1 + (100 + 32 * 12) // 2 + 13580 // 2]),
        (columns(1, 12, signing(1, 3, 3, 12, top)[1][31], 1280), 1 + ((32 * 137077 + 10 * 12 + 3 * 12 * 398) // 2 + 360) // 2 + 2432),  # a member has 2 x 179 + 10 x 4 = 398 masks at B = 32
        (signing(1, 107, 108, 16, free)[0][31], (32 * 137077 + 108 * 16 * 398) // 137077),
    )


print("control: worked cases that the functions meet:", sum(a == b for a, b in worked()), "of", len(worked()))
assert all(a == b for a, b in worked())
for plant, words in (("rounds", "no rounds for the place in a column"), ("zeros", "f zeros for f^2"), ("chunks", "one chunk in key generation"), ("third", "no third dealing")):
    missed = sum(a != b for a, b in worked())
    print(f"control: with {words} the functions miss {missed} of them")
    assert missed
print("control: with proved steps in each plan, B = 32 gives at most", fixed, "attempts")
assert fixed == 32
