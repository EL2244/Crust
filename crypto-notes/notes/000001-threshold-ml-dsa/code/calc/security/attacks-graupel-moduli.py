"""Single checks of Graupel over composite moduli, each with its guard and without (security/composite-moduli.md).

Run: python3 attacks-graupel-moduli.py   (about three minutes on four cores)
  1. A shift in one factor of a modulus against one random combination, and against claims of the form of round 28.
     The chances at the primes of the table follow from the rule that small primes test.
  2. False bits modulo the product of the eight primes of a dispute, against the test that masked sums of cells stay
     within 2^102 (the range test of the form with disputes). The cheater picks cells and masks before the vectors are drawn.
  3. The last coin of key generation. Three parties hold ideal shares, keys and products over a field of p^3 elements,
     for eight forms and the four coins. The play forms their check shares of round 30, by the code of
     _graupel_keygen.py, and the sum that K6 tests. The coordinator returns a false form, reads the true coin, and
     hashes candidates for a false one until the weighted errors of the long row cancel. At the prime of the engine the
     search is too long to run, so small primes give the rule. Two whole runs there show that the rule's absence
     changes no honest run, and that a false coin with no search fails.
"""
from itertools import product
from multiprocessing import Pool

from _graupel_keygen import *

rng = np.random.default_rng(1)
print("1. the fraction of trials in which a false value passes")
for M, p in ((31 * 1000003, 31), (P4, P)):
    hits = (rng.integers(0, M, 10**6).astype(object) * (M // p) % M == 0).mean()
    print(f"   one combination modulo {M}, shift of M/{p}: {hits:.5f}, against 1/{p} = {1 / p:.5f}")
    assert abs(hits * p - 1) < 0.1
for p, count in product((31, 101), (1, 2)):
    x = rng.integers(0, p, 16)
    alpha, beta = rng.integers(0, p, (count, 10**6)), rng.integers(0, p, (count, 10**6, 16), dtype=np.int16)
    hits, rule = (alpha * (beta @ x) % p == 0).all(axis=0).mean(), (2 / p - 1 / p**2)**count
    print(f"   claims alpha <beta, x> at the prime {p}, {count} of them: {hits:.5f}, against (2/p - 1/p^2)^{count} = {rule:.5f}")
    assert abs(hits / rule - 1) < 0.1
worst = lambda count: max(count(p) * math.log2(2 / p) for p in QS)
print(f"   at the 34 primes, the largest (2/p)^claims is 2^{worst(lambda p: 6 if p < 2**27 else 5):.3f} with five or six claims, and "
      f"2^{worst(lambda p: 5):.3f} with five at each; the least prime has {math.log2(min(QS)):.2f} bits (scaled)")

primes = [QS[i] for i in LOCK]
whole = math.prod(primes)
bits = [sum(b * (whole // p) * pow(whole // p, -1, p) for b, p in zip(pick, primes)) % whole for pick in product((0, 1), repeat=8)]
false = [x for x in bits if x > 1]
assert all(x * (x - 1) % p == 0 for x in false for p in primes)
print(f"2. solutions of x^2 = x modulo {math.log2(whole):.1f} bits: {len(bits)}, of which {len(false)} are neither 0 nor 1 and meet the claim at "
      f"all eight primes; the least has size 2^{math.log2(min(min(x, whole - x) for x in false)):.1f}")
short = lambda value: (value + 2**102) % whole <= 2**103
for text, cells, mask in (("one false bit x, mask 0", lambda x: (x, 0), lambda x: 0), ("one false bit x, mask -x", lambda x: (x, 0), lambda x: -x),
                          ("the pair x and 1 - x, mask 0", lambda x: (x, 1 - x), lambda x: 0), ("true bits", lambda x: (1, 0), lambda x: 0)):
    passes = np.array([[[short(a * cells(x)[0] + b * cells(x)[1] + mask(x)) for b in (0, 1)] for a in (0, 1)] for x in false])
    draw = rng.integers(0, 2, (2, len(false), 400, 33))
    run_of = np.logical_and.accumulate(passes[np.arange(len(false))[:, None, None], draw[0], draw[1]], axis=2).mean(axis=(0, 1))
    print(f"   {text}: passes the first 1, 4, 8 and all 33 vectors in", ", ".join(f"{run_of[k - 1]:.4f}" for k in (1, 4, 8, 33)), "of the trials")
    assert run_of[32] == (text == "true bits") and (text == "true bits" or abs(run_of[7] * 2**8 - 1) < 0.2)
print("   rule: a false bit passes k vectors with chance at most 2^-k, so all 33 with 2^-33 (scaled)")


def search(p, n, own_keys, moves=True):
    """One run. Gives whether K6 passes on the false form, and the count of hashed candidates."""
    field = Field(p, next(r for r in range(2, p) if pow(r, (p - 1) // 3, p) != 1))
    draw, sid = np.random.default_rng([p, n]), seed(f"run {p}", 64, n)
    forms, coins = draw.integers(0, p, 8), draw.integers(0, p, (16, 3))
    shares = deal_rows(field, draw, 3, forms, coins)
    error = np.array([1] + [0] * 7)
    returned, true = (sum(s["row"] for s in shares.values()) + error) % p, sum(s["coins"] for s in shares.values()).ravel() % p
    weights = lambda omega: uniform(G("keygen/forms", sid, coin_bytes(omega), 0), p, 3 * 56).reshape(56, 3)
    tries = 0
    while True:
        step = np.array([tries // p**k % p for k in range(12)])
        omega, tries = (true[36:] + step) % p, tries + 1
        wt = weights(omega)
        if not moves or not ((wt[0] + (0 if own_keys else step @ wt[44:])) % p).any():
            break
    said = np.concatenate([true[:36], omega])
    less = -field.total(field.times(wt[:8], returned[:, None]))
    opened = [check_share(field, s, wt[:8], less, said, None if own_keys else wt[8:]) for s in shares.values()]
    return not field.total(opened).any(), tries


print("3. a false form passes K6")
with Pool(4) as pool:
    for p, runs in ((13, 200), (31, 60), (61, 16)):
        ends = pool.starmap(search, [(p, n, False) for n in range(runs)])
        mean = np.mean([t for _, t in ends])
        report("play", f"dropped: {KG_RULES['small rows']}; p = {p}, all {runs} runs, after {mean:.0f} hashes in the mean (p^3 = {p**3})",
               all(ok for ok, _ in ends) and 0.6 < mean / p**3 < 1.6)
    for text, moves in (("a search until the long row's errors cancel", True), ("the true coin", False)):
        count = sum(ok for ok, _ in pool.starmap(search, [(13, n, True, moves) for n in range(600)]))
        report("control", f"all rules, p = 13, {text}: {count} of 600 runs pass, where 2/p^3 gives {1200 / 13**3:.2f}; over 3 pass", count > 3)
engine = Engine(2, 3, "coins in the long row", 1)
ends = [outcome({i: engine.party(i, drop=["small rows"]) for i in (1, 2, 3)},
                on_replies=lambda at, back: [r.update(sum=(r["sum"] + step) % PM) for r in back.values() if at == 29]) for step in (0, 1)]
print(f"whole runs at the prime of the engine, 2 of 3, 1 component, this rule dropped: the true coin ends at {ends[0] or 'the store'}, and a false coin alone at {ends[1]}")
print(f"rule: each hash passes with chance p^-3, which is 2^-{3 * math.log2(PM):.1f} at the prime of the engine (scaled)")
