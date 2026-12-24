"""Rows and costs of Pingo with proofs that travel beside the scores, and of its rivals.

Run: python3 eager_proofs_costs.py              (about two minutes)
     python3 eager_proofs_costs.py --controls   lengthens every shift by a tenth; each check of section 1 must then fail
"""
import json

from scipy.stats import binom

from _few import _fit, points
from _pingo import *
from _ramp_rows import ATTEMPTS, five_rounds

STRETCH, ROUNDS, failed = (1.1 if "--controls" in sys.argv else 1.0), (3.1, 3.2, 3.3, 3.5, 4, 4.5), []
ROWS = json.loads((Path(__file__).absolute().parent / "_pingo_rows.json").read_text())
LOAD = {5: 2 / 3, 7: 3 / 5, 9: 3 / 5}  # the busiest signer on a small family, by N
cap_of = lambda kind, t, N: {5: 8, 7: 16, 9: 16, 13: 16, 17: 24}[t] if kind == "ramp" else {5: 24 if kind == "stock" else 16, 7: 16, 9: 24, 10: 32, 13: 64}[N]  # eager attempts in a block


def check(name, found, printed, within):
    ok = all(abs(a / b - 1) <= within for a, b in zip(found, printed))
    print("ok  " if ok else "FAIL", name, [round(float(x), 2) for x in found], "printed", printed)
    failed.extend([] if ok else [name])


def block(p, c, eager, lazy, want):
    """Per block: chance that it signs, rounds after the scores, eager calls and lazy calls. Eager attempts that pass are
    called 'want' at a time until one signs, one round each; then one lazy attempt is called, in two rounds."""
    win = rounds = calls = slow = 0
    some = 1 - (1 - p)**lazy
    for x, w in enumerate(binom.pmf(range(eager + 1), eager, p)):
        alive = 1.0
        for start in range(0, x, want):
            m = min(want, x - start)
            rounds, calls, alive = rounds + w * alive, calls + w * alive * m, alive * (1 - c)**m
        rounds, slow, win = rounds + 2 * w * alive * some, slow + w * alive * some, win + w * (1 - alive * (1 - some * c))
    return win, rounds, calls, slow


def schedule(t, f, a, top, c, n, eager, lazy, want, load=None, wider=0):
    """(rounds, sent, schedule, received, received with f readers, sent after the message with openings ahead, the same with
    openings beside the scores, attempts used, proofs made, calls, masks of leaves: one per eager attempt and one for the lazy ones)."""
    share, coin, pool, path = load or a / t, coin_bits(a, n) / 8, pool_bytes(t, f, a, n, load), lambda k: 64 * ceil(log2(k)) if k > 1 else 0
    win, rounds, calls, slow = block(exp(-top) * -expm1(-WINDOW), c, eager, lazy, want)
    body, both, K = sum(proof_bytes(t, f, a)) + 32 + 257 * wider / 8, 64 * bool(eager and lazy), eager + lazy
    first = (257 * (bits(9, t, f, 43) + wider) + bits(31, t, f, 43)) / 8 + 32
    answer, summary = share * 1000 * RESPONSE + 32 * (f + 1), 64 + 14 * 32
    after = share * (48 + both + 2 * K + eager * body + slow * (body + path(lazy))) + (1 - share) * (f + 1) * 32 + (calls + slow) * answer
    up = after + share * 128 + K * (share * 1000 * CELLS + coin + pool[0] / POOL)
    read = lambda whole: sum(x * (whole * (body + path(k) + both) + (a - share - whole) * summary + 2 * a + 50) for x, k in ((calls, eager), (slow, lazy)))
    down = a * (128 + share * 48) + 70 + K * (share * 1000 * CELLS + coin + pool[1] / POOL)
    kb = [x / win / 1000 for x in (up, down + read(a - share), down + read(min(a - share, f * share)), after - share * eager * first, after)]
    return (2 + rounds) / win, kb[0], (eager, lazy, want), *kb[1:], K / win, (eager + slow) / win, (calls + slow) / win, (eager + bool(lazy)) / win


def hull(pts):
    out = []
    for x in sorted(pts, key=lambda x: x[:2]):
        if not out or x[1] < out[-1][1]:
            out.append(x)
    return out


def frontier(t, f, a, top, c, n, load=None, wider=0, most=99, lazy=True, calls=(1,)):
    sizes = sorted(set(map(int, np.geomspace(1, 5 * exp(top) + 4, 22))) | {0})
    eager = range(most + 1) if most <= 32 else range(0, most + 1, 2)
    return hull(schedule(t, f, a, top, c, n, e, l, w, load, wider) for e in eager for l in (sizes if lazy else [0]) for w in calls if e + l)


def local(p, c, cells, tests, load=1.0, fixed=0.18, cap=None, again=0.178, own=None):
    """Local tests: accept bits and then calls, in the same model; or, with 'own', a response beside each own pass. A session brings each
    worker a digest and a seed of each of the 'tests' workers, 112 bytes. A size above 'cap', the K of a row, runs as sessions side by
    side, and each further session costs a worker 'again' kB sent and the fixed part received."""
    sizes = sorted(set(map(int, np.geomspace(1, 6 / (p * c), 60))) | set(range(cap, int(6 / (p * c)), cap) if cap else ()))
    count = lambda K: -(-K // cap) if cap else 1
    up, down = (lambda K: fixed + (count(K) - 1) * load * again), (lambda K: count(K) * (0.13 + load * 0.112 * tests))
    if own:
        return hull(session(K, p, c, load * (cells + own * RESPONSE), 0, up(K), 2, 0, K) for K in sizes)
    out = []
    for K in sizes:
        for want in (1, 2, 3, 4):
            win, rounds, calls, _ = block(p, c, K, 0, want)
            out.append(((2 + rounds) / win, (up(K) + load * (K * cells + calls * RESPONSE)) / win, (K, want), (down(K) + load * K * cells + 0.07 * calls) / win))
    return hull(out)


passes = lambda first, second: HINTS(second) * z_rate(PS, first) - _fit.MARGIN
num = lambda x: "-" if x is None else f"{x:.0f}" if x >= 99.5 else f"{x:.1f}"
show = lambda pts, rounds=ROUNDS: "; ".join(num(at_rounds(pts, r)) for r in rounds)
RAMP = {t: (rate, ATTEMPTS[t], cells) for t, rate, cells in ((7, 0.7794, 1.92), (9, 0.7911, 1.92), (13, 0.8039, 2.112), (17, 0.8092, 2.112))}

print("1. The model beside printed figures (proofs/pingo.md, Tables 6 and 7; pingo_costs.out; code/calc/moulin/majority-costs.out)")
PRINTED = ((9.5, 13.5), (10.0, 13.9), (14.1, 20.7), (10.2, 14.2), (13.7, 21.8), (16.6, 30.4), (17.7, 34.7), (19.4, 40.5), (26.1, 63.5), (35.7, 91.0),
           (16.4, 20.6), (13.0, 16.4), (13.7, 17.9), (17.9, 22.2), (39.5, 55.7))  # the covering for 9 of 13 runs blocks side by side, which this model lacks
for (name, (b, top, n, first, second)), printed in zip(ROWS.items(), PRINTED):
    kind, t, N, a = name.split()[0], *map(int, name.split()[1:])
    pts = frontier(t, t // 2, a, top * STRETCH, passes(first, second), n, LOAD[N] if kind == "planes" else None, most=0)
    check(f"no eager attempt is Pingo, {name}: sent, received at five rounds", (at_rounds(pts, 5), other(pts, 5, 3)), printed, 0.02)
for t, within in ((7, 0.04), (17, 0.01)):  # section 4 calls again within a session, so it picks other sizes
    (rate, number, cells), (printed, received) = RAMP[t], five_rounds(t)
    check(f"Rime on a ramp, {t} signers, at five rounds", [at_rounds(points(rate**(t * STRETCH), 1 / (number * rate**t), cells, RESPONSE, 0.18), 5)], [printed], 0.01)
    down = lambda tests: other(local(rate**(t * STRETCH), 1 / (number * rate**t), cells, tests), 5, 3)
    check(f"the same, received by the model of section 4 (control, without the lists of a session: {down(0):.1f})", [down(t)], [received], within)
    assert STRETCH > 1 or down(0) < (1 - within) * received
check("three-round Moulin: rounds at one, two and three attempts", [3 / (1 - (1 - 0.58 / STRETCH)**k) for k in (1, 2, 3)], (5.2, 3.6, 3.2), 0.015)
rng, (p, c), runs = np.random.default_rng(1), (0.13, 0.93), 200000
rounds = np.zeros(runs)
for j in range(runs):
    while True:
        x, y = rng.binomial(10, p), rng.random() < 1 - (1 - p)**7
        good = np.flatnonzero(rng.random(x) < c)
        rounds[j] += 2 + (good[0] // 2 + 1 if len(good) else -(-x // 2) + 2 * y)
        if len(good) or (y and rng.random() < c):
            break
win, more, *_ = block(p / STRETCH, c, 10, 7, 2)
check("a simulation of blocks with ten eager and seven lazy attempts: rounds", [(2 + more) / win], [round(float(rounds.mean()), 2)], 0.005)
if STRETCH > 1:
    print(len(failed), "of 21 checks fail")
    sys.exit(len(failed) != 21)

print("\n2. Rows, one call at a time, or up to three in a row where one call misses 3.2 rounds: cap | kB sent at", ROUNDS, "rounds | eager attempts only, at 3.2; 3.5 | a centred row, at 3.2; 3.5 | up to three calls at once: sent at 3.1; 3.2; received at 3.2")
print("   at 3.2 and at 3.5 rounds: received, with f readers, sent after the message (openings ahead; beside the scores), attempts used, proofs made, calls | one schedule")
found = {}


def row(name, t, f, a, top, c, n, most, load=None):
    pts, more = frontier(t, f, a, top, c, n, load, most=most), frontier(t, f, a, top, c, n, load, most=most, calls=(1, 2, 3))
    pts, calls = (pts, (1,)) if at_rounds(pts, 3.2) else (more, (1, 2, 3))
    found[name] = pts
    eager, centred = frontier(t, f, a, top, c, n, load, most=2 * most, lazy=False, calls=calls), frontier(t, f, a, 0.88 * top, c, n, load, most=most, calls=calls)
    print(f"{name}{', up to three calls' * (calls != (1,))} | {most} | {show(pts)} | {show(eager, (3.2, 3.5))} | {show(centred, (3.2, 3.5))}"
          f" | {show(more, (3.1, 3.2))}; {num(other(more, 3.2, 3))}")
    for r in (3.2, 3.5):
        x = min((x for x in pts if x[0] <= r), key=lambda x: x[1])
        print(f"   {r}: " + ", ".join(num(other(pts, r, k)) for k in range(3, 10)) + f" | {x[2]}: {x[0]:.2f} rounds, {num(x[1])} kB", flush=True)


for name, (b, top, n, first, second) in ROWS.items():
    kind, t, N, a = name.split()[0], *map(int, name.split()[1:])
    row(name, t, t // 2, a, top, passes(first, second), n, cap_of(kind, t, N), LOAD[N] if kind == "planes" else None)

print("\n3. Helpers: f + 1 approve and 2f + 1 take part, on a key for T' of 2f + 1: B, level, chain, attempts; then as above")
for f, a, first, second in ((2, 3, 115000, 20250), (4, 7, 117500, 20750), (4, 9, 115000, 20500), (6, 13, 115000, 21000), (8, 17, 117500, 21250)):
    t, g = 2 * f + 1, 2 * f + 2 - a
    r = fit(t, t, f, a, 1.01 * rest(a, a, t, f, range(1, g) if a == f + 1 else [s for s in (2, 3) if s < g]), GAUSS, first, second)
    assert r["z"] + a * 2.0**72 * CUT <= 0.28
    print(f"{f + 1} of {t}, T' = {a}: {first}; {second}, {r['b']:.4f}, {r['top']:.2f}, {r['n']}, {r['attempts']:.1f}; Pingo at five rounds {at_rounds(r['points'], 5):.1f}")
    row(f"helped {f + 1} of {t}, T' = {a}", t, f, a, r["top"], r["passes"], r["n"], cap_of("ramp", t, t))

print("\n4. Rivals: kB sent at the same rounds | received at 3.2; 3.5 | a centred row at 3.2; 3.5 | in two rounds, at 2.1; 2.25; 2.5 | in turns: the K of the row, and the least rounds of one session")
turns, wider = rime("_rime_turns"), rime("_wider_check")


def rival(name, p, c, tests, cells=CELLS, load=1.0, fixed=0.18, cap=None, again=0.178):
    """A centred row is rough: 0.87 of the exponent, at the share that fits of the plain row."""
    rule = cells, tests, load, fixed, cap, again
    pts = local(p, c, *rule)
    one = f" | {cap}, {min((2 + x[1]) / x[0] for x in (block(p, c, cap, 0, want) for want in (1, 2, 3, 4))):.2f}" if cap else ""
    print(f"{name}, {1 / (p * c):.1f} attempts | {show(pts)} | {num(other(pts, 3.2, 3))}; {num(other(pts, 3.5, 3))} | {show(local(p**0.87, c, *rule), (3.2, 3.5))}"
          f" | {show(local(p, c, *rule, own=p**(1 / tests)), (2.1, 2.25, 2.5))}{one}")


for t, (rate, number, cells) in RAMP.items():
    rival(f"Rime on a ramp, {t} signers", rate**t, 1 / (number * rate**t), t, cells)
r = rime("_table").row("ESTIMATES_65", 3, 5)
rival("Rime in turns, 5 of 5, estimates", r.M**-3, 0.936, 3, load=0.6, fixed=0.145, cap=r.K)
for kind, rows in (("Gaussian", turns.GAUSS_ROWS), ("stock", turns.ROWS)):
    for family, load in (("four blocks", 2 / 3), ("Fano plane", 0.6), ("affine plane", 0.6)):
        active, d, _ = turns.shares(turns.FAMILIES[family])
        rival(f"Rime in turns, {family}, {kind}", exp(-3 * rows[family][2] / (64 * d * d * rows[family][1])), turns.combining(3, rows[family][1])[1], 3, load=load, fixed=0.145, cap=rows[family][0])
r = rime("_table").row("STOCK_65", 4, 5)
for load in (1, 2 / 3):
    rival(f"Rime in turns, 7 of 10, teams of two, stock, load {load:.2f}", r.M**-4, r.c, 4, load=load, cap=r.K)
    rival(f"   the same with shaped nonces (rime/shaped_rows.out)", 2.149**-4, 0.7748, 4, load=load, fixed=load * 0.42, cap=150, again=0.42)
rival("Rime in turns, 5 of 9, estimates by groups (rime_wider_rime_rows.out)", 1.702**-3, 1.702**3 / 5.5, 3, load=0.6, fixed=0.145, cap=11)
for t, f, a in ((9, 4, 8), (13, 6, 13), (17, 8, 17)):
    p, c, size = wider.all_live(a, f, a / t, variance=wider.ramp(a, t, f) / 1.01, rests=t * comb(t - 1, a - 1))[2]
    rival(f"local tests with helpers, {f + 1} of {t}", p, c, a, size, a / t, 0.12)
print("MPC and FHE with k attempts at once, spent whole: rounds, kB")      # on lines at 0.572
for name, one, p in (("three-round Moulin, 7 of 10, packed", 707, 0.58), ("three-round Moulin, 17 of 25, packed", 373, 0.58), ("on lines, 7 of 10", 397 + 10, 0.572),
                     ("on lines, 17 of 25", 470 + 10, 0.572), ("on lines, 17 of 25, packed", 177 + 10, 0.572), ("Graupel, 17 of 25, at most", 20.5, 0.5), ("Graupel by turns, with strings, at most", 9.7, 0.5)):
    print(f"{name}: " + "; ".join(f"{3 / (1 - (1 - p)**k):.1f}, {one * p * k / (1 - (1 - p)**k):.0f}" for k in (1, 2, 3, 4)))

print("\n5. The loss in bits at an advantage of 2^-192 and 2^64 bound blocks: at the caps, with masks of the direction 0; 2 bits wider | with openings ahead, the same"
      " | with no cap (2^72 proofs and calls) | with 2^72 leaves opened ahead | control: one proof and call for each block | log2 of the term for a failed proof in (a); (b)")
mass = [comb(32, g) / 2**32 for g in range(33)]
J, QB, QP, QA = sum((b - a) * log(b / a) for a, b in zip(mass, mass[1:])), 2.0**64, 2.0**62, 2.0**72
ORDERS = np.geomspace(2, 2**12, 3000)


def loss(name, leaves, proofs, calls, wide=0, fail=False):
    (b, top, n, *_), (kind, t, N, a) = ROWS[name], (name.split()[0], *map(int, name.split()[1:]))
    f, sets, kappa = t // 2, (6 if kind == "planes" else 1 if a == t else a), (b * 2**14 / STEP / 7)**2 / 4.0**14
    both = lambda one, half: max(min(a, t - f) * one, a * (one / 2 + half))  # sums of D^2 / 4^m: pingo_terms.py
    c0 = 0.51 * J * (leaves * both(1 + 256.51 / 4.0**wide, 0.001) + proofs * both(46.6, 15) + QP * sets * max((t - f) * kappa, t * (kappa / 2 + 64 / 4.0**14))) / 4.0**43
    edge, z = max(2.0**-9, t * (258 * leaves + 53 * proofs + 128 * sets * QP) * 2.0**-85.9), LACK[name]
    sampler = QA * a * 2.0**-81.6 + 2.0**-66 + calls * (a * a - a + f + 1) * 1280 * 2.0**-105.1
    x = np.geomspace(2, 2**28, 3000)
    inner = z + a * QA * CUT + (2 * a + 2) * QA * 2.0**-109 + 0.51 * calls * x * 2.0**-85.4 + (1 - 1 / x) * (2.0**-14 * (kind == "ramp") - 192 * log(2))
    total = ORDERS * c0 + edge + (1 - 1 / ORDERS) * (sampler + (1 - 2.0**-14) * inner.min())
    best = ORDERS[total.argmin()]  # with 'fail': log2 of the term for a failed proof under the power, at the order that serves the core
    return (best * c0 + edge) / log(2) + (1 - 1 / best) * (log2(leaves * t) - 158.9) if fail else total.min() / log(2) + 192


LACK = {name: exact(int(name.split()[3]), min(int(name.split()[1]) // 2, int(name.split()[3]) - 1), v[0])[2] for name, v in ROWS.items()}
for name in ROWS:
    most = cap_of(name.split()[0], *map(int, name.split()[1:3]))
    q, ahead, three = (most + 1) * QB, most * (QB + 4 * QP) + QB, lambda *x: "; ".join(f"{loss(name, *x, w):.2f}" for w in (0, 2))
    print(f"{name} | {three(q, q, 8 * QB)} | {three(ahead, q, 8 * QB)} | {three(QA, QA, QA)} | {three(QA, q, 8 * QB)} | {loss(name, QB, QB, QB):.2f}"
          f" | {log2(q * int(name.split()[3])) - 159:.1f}; {loss(name, ahead, q, 8 * QB, fail=True):.1f}")
assert abs(loss("ramp 17 25 17", QB, QB, QB) - 0.56) < 0.02 and abs(loss("ramp 5 7 3", QB, QB, QB) - 0.34) < 0.02  # the printed losses of Pingo
(b, top, n, first, second) = ROWS["ramp 17 25 17"]
print("17 of 25, kB at 3.2; 3.5 with masks two bits wider:", show(frontier(17, 8, 17, top, passes(first, second), n, wider=2, most=24), (3.2, 3.5)))
e = lambda m, w: 2.0**(bits(m, 17, 8, w) - 1) + 17 * comb(16, 8) * 2.0**(m + w) + 2.0**32
print("   bits of (R1) and (R7) at 17 signers:", ceil(log2(1031 * e(9, 45)**2 + 2**29)), ceil(log2(e(57, 43) + 257**2 * 49 * e(14, 43) * 2**24.01 * e(9, 45))))
print(f"   field values per proof and per call: 2^{log2(17 * 2.0**-245):.1f}, 2^{log2(2 * (17 * 9 + 18) * 19 * 2.0**-255):.1f}")

print("\n6. Streams, MB: T, f, T' | a prover's masks for one eager attempt, ahead; after the message | a call, and its part for leaves | a signature at 3.2; 3.5 rounds; Pingo at five"
      " | after the message at 3.2 | seconds for the bare permutations on four lanes at 3.2: all; after the message; Pingo; Pingo after the message, with the masks of leaves expanded ahead | signatures from a pool at 3.2")
from _unit_times import rate
entry = lambda m: 4 + 2 * (m + 43) / 8
for name in ("ramp 5 7 3", "ramp 7 10 4", "ramp 9 13 7", "ramp 13 19 13", "ramp 17 25 17", "cover 7 10 7", "cover 9 13 9"):
    (b, top, n, first, second), t, a = ROWS[name], int(name.split()[1]), int(name.split()[3])
    f, n0, get = t // 2, comb(t - 1, t // 2), lambda r, k, pts=found[name]: other(pts, r, k)
    c = passes(first, second)
    pingo = frontier(t, f, a, top, c, n, most=0)  # no eager attempt: 1/c calls and 2.5 - 1/c blocks at five rounds
    assert abs(get(5, 9, pingo) * c - 1) < 1e-9 and abs(get(5, 10, pingo) + 1 / c - 2.5) < 1e-9
    ahead, after = n0 * (257 * entry(9) + entry(31)), n0 * (sum(k * entry(m) for m, k in ENTRIES.values()) - 257 * entry(9) - entry(31) + 19 * 32)
    others = (a - a / t) * comb(t - 2, f) / n0
    call = others * (ahead + after) + 2 * (f + 1) * 32 * n0
    total = lambda r, pts=found[name]: a / t * (get(r, 10, pts) * ahead + get(r, 8, pts) * after) + get(r, 9, pts) * call
    late = a / t * get(3.2, 8) * after + get(3.2, 9) * call
    seconds = [x / rate("keccak-24-four") for x in (total(3.2), late, total(5, pingo), (call - others * ahead + a / t * after) / c)]
    print(f"{t}, {f}, {a} | {ahead / 1e6:.3g}; {after / 1e6:.3g} | {call / 1e6:.3g}, {others * ahead / 1e6:.3g} | {total(3.2) / 1e6:.4g}; {total(3.5) / 1e6:.4g}; {total(5, pingo) / 1e6:.4g}"
          f" | {late / 1e6:.4g} | {'; '.join(f'{x:.2g}' for x in seconds)} | {POOL / get(3.2, 7):.0f}")

sys.exit(bool(failed))
