"""The margins and limits that Sections A, F, G and I quote beside the figures of bounds.py and costs.py."""

from math import ceil, log2, sqrt

import bounds
import costs
from bounds import B, CLASSICAL, DECODE, K0, M, MAIN, P, PARTS, QUANTUM, V_ROWS, Quantum, bits, work

CALL, PRODUCT = 76800, 12000  # XOR and AND gates of one permutation call; gates assumed for one product
LEAST_N = ceil(2**13.7)


def claim_sizes():
    print("Section A: where TurboSHAKE's claim is applied")
    s, T = CLASSICAL[0], 2.0**100 + DECODE
    Qp = T * 2.0 ** -s["b"]
    # the best delta in Lemma 10(a), at p0 = 1
    delta = sqrt(2 * s["K"] * Qp * T / work(s["sigma1"], s["K"]))
    runs = ceil(1.5 * s["K"] / delta)
    print(f"  first set at T = 2^100: delta = {delta:.4f}, finder's time 2^{log2(T * (1 + runs * Qp)):.1f}")
    for s in CLASSICAL:
        used = [(s["sigma1"], s["K"])] + ([(s["sigma2"], s["K2"])] if s["mode"] == "N" else [])
        used = [f"2^{log2(2 * work(*x)):.1f} for {x[1] + 1} inputs at {x[0]} bits" for x in used if x[1] > 1]
        if s["a"] is bounds.work_factor:
            used.append(f"2^{log2(2 * work(512, 1)):.1f} for a collision at 512 bits")
        if used:
            print(f"  mode {s['mode']}, {s['target']} bits, {s['a'].__name__}: 2W = " + ", ".join(used))
    sets = [s for s in CLASSICAL if s["mode"] == "1" and s["K"] == 128]
    before = [bits(s) for s in sets]
    for shift in 8, 16:
        bounds.work = lambda sigma, K: work(sigma, K) / (2.0**shift if K > 1 else 1)
        lost = " ".join(f"{x - bits(s):.1f}" for x, s in zip(before, sets))
        bounds.work = work
        print(f"  bits lost in mode 1 at K = 128 if these work factors were 2^{shift} times smaller: {lost}")


def many_keys():
    print("\nSection F: 2^27 keys of 256 bits, with outputs shown")
    hit, eras = 27 - 256, 10
    layers = 2 + 3 * eras
    print(f"  quantum search 2^{-hit / 2:.1f} calls; 4Q^2 passes it at Q = 2^{(-hit / 2 - 2) / 2:.2f}")
    print(f"  one layer: t 2^{hit} classically, 4(t+1) 2^{hit / 2:.1f} quantumly")
    quantum = log2(4 * layers) + hit / 2
    print(
        f"  {eras} eras, {eras * 127 * 4096 * 75 / 86400 / 365.25:.1f} years, {layers} layers: "
        f"t 2^{hit + log2(layers):.0f}, (t+1) 2^{quantum:.1f}, and 2^{quantum + 64:.1f} at t = 2^64"
    )


def store():
    print("\nSection G: one use of the store of Lemma 17, constants and addressing left out")
    table = 2**12 * 96 * 8  # bits of a registration's table
    word = log2(table * MAIN.t_star(QUANTUM[1]["points"]))
    print(f"  longest inputs: 2^{log2(2**7 * 128):.0f} bits at level 1, 2^{log2(table):.1f} for a registration's table")
    print(f"  word of {word:.0f} bits, s = {word**2 / CALL:.2f} L, or 2^{log2(word**2 / CALL * table):.1f} at that L")


def answers_from_bits():
    print("\nSection I: positions drawn with 16 more bits")
    strata = [s["n"] // s["t"] for s in CLASSICAL + QUANTUM]
    assert all(x & (x - 1) for x in strata)
    grow = lambda t: (1 + 2.0**-16) ** t
    print(f"  strata of {min(strata)} to {max(strata)} points; e2 grows by at most {grow(QUANTUM[1]['t']):.4f}")
    lost = []
    for s in CLASSICAL + [dict(s, a=bounds.quadratic) for s in QUANTUM]:
        # a block proof opens fewer than 2^9 positions at a level
        new = dict(s, e2=s["e2"] * grow(s["t"]), eS=s["eS"] * grow(2**9))
        if s["mode"] == "N":
            new["link"] = s["link"] * grow(s["t2"])
        lost.append(bits(s) - bits(new))
    print(f"  most classical bits lost: {max(lost):.4f}")
    for s in QUANTUM:
        assert s["error"] * grow(s["t"]) <= MAIN.allowed
        print(
            f"  {s['c'].__name__}: e1 + e2 <= 2^{log2(s['error'] * grow(s['t'])):.2f}, allowed 2^{log2(MAIN.allowed):.2f}"
        )
    cell = lambda more: max(B + s["t"] * (ceil(log2(s["n"] // s["t"])) + more) for s in QUANTUM)
    gates = 4000 * cell(16) / cell(0)
    T = MAIN.T + MAIN.q * (gates / CALL - 1 / 16)
    print(
        f"  cell of J: {cell(16)} bits in place of {cell(0)}, {gates:.0f} gates in place of 4000, "
        f"log2 T up by {log2(T / MAIN.T):.2f}"
    )


def sponge(sigma, t, steps=1000):
    """The first bound of Theorem M(b) on the sponge page for one digest and capacity 512, at the worst split of t."""
    p, pc = 2.0**-sigma, 2.0**-512
    out = 0
    for i in range(steps + 1):
        t1 = t * i / steps
        a = sqrt(1.34 * t1**3 * (p + pc))
        if p > 2**20 * t * pc:
            u = 1.74 * (t - t1) * sqrt(p + t * pc)
        else:
            u = 1.74 * 2 / 3 * ((p + t * pc) ** 1.5 - (p + t1 * pc) ** 1.5) / pc
        out = max(out, a * a + 6 * a * u + 3 * u * u)
    return out


def capacity():
    print("\nSection I: the first quantum set, with the capacity term")
    s = QUANTUM[0]
    n, t = s["points"], MAIN.t_star(s["points"])
    print(f"  collapsing at 512 bits: {sponge(512, t) / (t**3 * 2.0**-512):.2f} t^3/2^512")
    print(f"  condition 3: {sponge(s['sigma1'], (MAIN.ell + 64 / MAIN.target) * MAIN.T):.4f}, allowed 0.02")
    old = 3 * n * bounds.lemma_13(512, t) + bounds.collision(512, t)
    print(f"  condition 4: {old:.2f} under Lemma 13, {3 * n * sponge(512, t) + 2.68 * t**3 * 2.0**-512:.2f} here")


def decoding():
    print("\nSection I: decoding in steps 1 and 3 of Section H, estimated")
    s = QUANTUM[1]
    w = costs.wallet(s)
    tables = w["segment"], w["calls"] * costs.TRACE
    width = next(2**i for i in range(27) if sum(ceil(x / 16 / 2**i) for x in tables) <= 2**7)
    rows = ceil(2 * V_ROWS * (K0 + 3 * s["t"] + P) / 16 / width) + 1
    honest = rows * 4 * width * log2(4 * width * 1024) ** 2
    print(
        f"  an honest part in a batch of 1,024: {rows} rows of {4 * width} symbols a slot, 2^{log2(honest):.1f} products, "
        f"log2 T up by {log2(1 + PARTS * honest * PRODUCT / CALL / MAIN.T):.2f}"
    )
    assert rows * 2**28 <= 2**30
    for name, each in ("near-linear", 28**2), ("quadratic", 2**28):
        total = 2.0**30 * 2**30 * each
        print(
            f"  at the caps, {name}: 2^{log2(total):.1f} products, "
            f"times up by 2^{log2(1 + total * PRODUCT / CALL / MAIN.T):.1f}"
        )


def limits():
    print("\nSection I: budgets from which Theorem 2 gives nothing")
    first = lambda fails: next(x for x in range(6000, 7000) if fails(2.0 ** (x / 100))) / 100
    for c in bounds.lemma_13, bounds.square_root:
        at = first(lambda budget: not Quantum(budget, 0.45).fourth(c, LEAST_N))
        print(f"  {c.__name__}: condition 4 fails at the least n from 2^{at:.2f}")
    print(f"  8 q_G^2 e_S reaches 1 at q_G = 2^{log2(1 / (8 * bounds.E_S)) / 2:.1f}")
    e1 = (2 * M + 14) * 2.0**-127
    print(f"  e1 >= 2^{log2(e1):.1f}")
    for target in 0.5, 1:
        at = first(lambda budget: Quantum(budget, target).allowed < e1)
        print(f"  p* = {target}: condition 1 fails from 2^{at:.2f}")


def ledger():
    print("\nSection I: batches for 480 bytes, Tachyon's curve data with two new notes")
    memo, plain = {}, costs.block_proof

    def block_proof(s, slots, unique):
        key = id(s), slots, unique
        if key not in memo:
            memo[key] = plain(s, slots, unique)
        return memo[key]

    costs.block_proof = block_proof
    for s in [CLASSICAL[i] for i in (0, 2, 3, 5, 6)] + QUANTUM:
        share = block_proof(s, 1024, s["mode"] == "Q")[0] / 1024
        reg = costs.registration(s["reg"][0]) + 64 + costs.stub(s) + share
        name = s["c"].__name__ if s["mode"] == "Q" else f"{s['target']} bits, sigma={s['sigma']}"
        print(
            f"  mode {s['mode']}, {name}: {costs.break_even(s, 0, 480)}, with map, label and a registration per 100 "
            f"{costs.break_even(s, costs.MAP + reg / 100, 480)}"
        )
    first = CLASSICAL[0]
    size = block_proof(first, 256, False)[0]
    years = 2**27 * (costs.GRIND + 1e6 * costs.aggregator_ms(first)) / 1e9 / 86400 / 365.25
    print("\nSection I: filling a registry")
    print(f"  block proof for 256 renewals: {size / 1000:.0f} kB, {size / 256:.0f} bytes each")
    print(f"  grinding and aggregating 2^27 renewals: {years:.1f} core-years")


if __name__ == "__main__":
    for part in claim_sizes, many_keys, store, answers_from_bits, capacity, decoding, limits, ledger:
        part()
