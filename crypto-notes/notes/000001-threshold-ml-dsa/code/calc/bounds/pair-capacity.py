"""Figures for proofs/lower-bounds/pair-capacity.md: the calls of one pair of signers under the exact Gaussian test.

Run: python3 pair-capacity.py              prints each figure and asserts it
     python3 pair-capacity.py --controls   changes one input at a time; each change must break an assertion

Sections 1 to 3 evaluate the two displays of the theorem. Section 4 bounds the loss of private lists by soft covering,
at short shifts for single attempts and at shift zero for batches.
All in floating point. The terms in tail lie below the range of a float, so one line bounds them by their logarithm.
"""
import math
import sys

K, LN2 = 2816, math.log(2)
IN = dict(attempts=2.0 ** 60, p0=0.5, length=555.0, shift=8.4e-4, step=2.0 ** -24, bits=1900)
PARTS = {"ratio 160": ((K, 160.0),), "ratios 36.1 and 90.1": ((1280, 36.1), (1536, 90.1))}
C0, IOTA, EPS0 = 1.0022, 511 / 512, 2.0 ** -139


def terms(parts, events, batch):
    """a, v, the new term and the other terms in bits per coordinate, and bits per pass under (a) and under (b)."""
    j, p0, y, b = IN["attempts"], IN["p0"], IN["length"], IN["shift"]
    chi = b * b / (4 * K)
    top, low = max(g for _, g in parts), min(g / (1 + g) for _, g in parts)
    cap = b * b / (2 * low * chi) + sum(n / 2 * math.log1p(chi * g) for n, g in parts)
    a = -math.log(2 - 2 ** (1 - IOTA) * C0 - 2 * EPS0) if events else -math.log(2 * math.exp(-0.5) - 1)
    loss = (C0 / IOTA + EPS0 * j * cap if events else 0.5) * (1 + 1 / chi) / (j * p0)
    v = (math.expm1(IN["step"] / K * y * y / 2) + math.sqrt(8.1 * a * batch / (j * p0 * IN["step"]))) ** 2
    up, down = math.exp(chi * y * y / 2) * (1 + chi), math.exp(-K * chi / 2) / (1 + chi)
    one = sum(n / 2 * math.log1p(g) for n, g in parts)
    both = sum(n * math.log((2 + 2 * g) / (2 + g)) for n, g in parts)
    new, other = up * (1 + top) * K * v / 2, loss - one * math.expm1(-K * chi * chi / 2)
    return (a, v, new / K / LN2, other / K / LN2, (one - new - other) / LN2,
            (down * both - 2 * K * (up - down) - 2 * loss) / LN2)


def moment(parts, share, s):
    """log2 of E exp(s i) on a pass, where the known lists hold this share of the nonce's variance."""
    al = [(n, share * g / (1 + g)) for n, g in parts]
    return -sum(n / 2 * (s * math.log2(1 - x) + math.log2(1 - s * s * x)) for n, x in al)


def lists(parts, t, batch):
    """Bits of choice for a pair and a pass, with a private list at each of t signers, for half a nat."""
    p0, k = IN["p0"], 0
    for m in range(1, t):
        def need(s):
            e = moment(parts, m / t, s)
            each = e + math.log2(p0 + (1 - p0) * 2 ** -e)
            return (batch * each + math.log2(IN["attempts"] / batch * math.comb(t - 1, m) * (t - 1) * 2 / s)) / (s * m)
        k = max(k, min(need(2 ** (-e / 8)) for e in range(1, 200)))
    return t * k / (batch * p0)


def rows():
    j, y, b = IN["attempts"], IN["length"], IN["shift"]
    yield "1. the shift bound lies under 9 * 0.05226 / 555", int(b <= 9 * 0.05226 / y), 1
    yield "1. conditions on delta and eta", int(IN["step"] <= min(b * b, 0.001) and math.expm1(IN["step"] / K * y * y / 2) <= 0.001), 1
    yield "1. the constant 8.1", int(8 * 1.004 * math.exp(0.001) < 8.1), 1
    yield "1. log2 of J^2 K^2 tail is under -2,400", int(2 * math.log2(j * K) + (-K + b * b * y * y / (4 * K)) / LN2 + K / 2 < -2400), 1
    for name, parts in PARTS.items():
        want = WANT[name]
        for events in (False, True):
            a, v, new, other, one, both = terms(parts, events, 2.0 ** 10)
            what = f"{name}, {'bound on events' if events else 'half a nat'}"
            yield f"1. {what}: a under 1.55, v under 4e-7, terms under 1e-4 and 1e-9", int(a < 1.55 and v < 4e-7 and new < 1e-4 and other < 1e-9), 1
            yield f"1. {what}: bits for a pass, all calls charged to one end", math.floor(one), want[0]
            yield f"2. {what}: bits for a pass, any rule", math.floor(both), want[1]
        got = {e: terms(parts, False, 2.0 ** e)[4] for e in range(10, 31)}
        yield f"3. {name}: bits for a pass in batches of 2^17, 2^20 and 2^26", tuple(math.floor(got[e]) for e in (17, 20, 26)), want[2]
        yield f"3. {name}: void from a batch of 2^", min(e for e in got if got[e] <= 0), 27
        e = moment(parts, 1 / 2, 1 / 4)
        loss = j * 4 * 2 ** (e - IN["bits"] / 4) * (IN["p0"] * math.exp(b * b) + 2 ** -e / (1 - IN["p0"]))
        yield f"4. {name}: two lists, loss over all attempts in nats, at most", math.ceil(loss * 100) / 100, want[3]
        yield f"4. {name}: bits of choice for a pass", round(2 * IN["bits"] / IN["p0"]), 7600
        yield f"4. {name}: in batches of 2^16, 2 and 17 signers, to the next hundred", tuple(100 * math.ceil(lists(parts, t, 2.0 ** 16) / 100) for t in (2, 17)), want[4]


WANT = {"ratio 160": (10321, 2790, (10306, 10196, 2321), 0.48, (2900, 6200)),
        "ratios 36.1 and 90.1": (8335, 2742, (8326, 8264, 3808), 0.01, (2900, 5800))}

if __name__ == "__main__":
    if "--controls" in sys.argv:
        for key, value in (("attempts", 2.0 ** 50), ("p0", 0.25), ("length", 5000.0), ("shift", 1e-4), ("step", 2.0 ** -34), ("bits", 1850)):
            old, IN[key] = IN[key], value
            broken = sum(got != want for _, got, want in rows())
            IN[key] = old
            print(f"control {key} = {value:g}: {broken} figures change")
            assert broken > 0
    else:
        bad = 0
        for name, got, want in rows():
            bad += got != want
            print(f"{'pass' if got == want else 'FAIL'} {name}: {got}")
        assert bad == 0
