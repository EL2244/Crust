"""Core-SVP prices by the method of the ML-KEM and ML-DSA round-3 submissions.

Pure Python, no dependencies. The formulas are those printed in
  [ADPS16]  Alkim, Ducas, Poeppelmann, Schwabe, "Post-quantum key exchange: a new hope", section 6;
  [Kyber]   CRYSTALS-Kyber round-3 specification, section 5.1;
  [Dil]     CRYSTALS-Dilithium round-3 specification, appendix C;
  [BG14]    Bai, Galbraith, "Lattice decoding attacks on binary LWE" (rescaling of unequal widths);
  [ACPS09]  Applebaum, Cash, Peikert, Sahai (normal form: secret and error change places).
A price is log2 of the cost of one sieve call in the block size that the attack needs.
"""
from math import e, erf, inf, log, log2, pi, sqrt

EXPONENT = {"classical": 0.292, "quantum": 0.265}
SIEVE_OUTPUT = 0.2075  # one sieve call in dimension b gives 2^(0.2075 b) short vectors
MIN_BLOCK = 50


def log_delta(b):
    """log2 of the root Hermite factor of BKZ with block size b."""
    return (log2(pi * b) / b + log2(b / (2 * pi * e))) / (2 * (b - 1))


def _kept(widths, count):
    """Sum of log2(sigma) over the count narrowest coordinates; widths is [(sigma, how many)], sorted."""
    total = 0.0
    for sigma, c in widths:
        take = min(c, count)
        total += take * log2(sigma)
        count -= take
        if count == 0:
            break
    return total


def _dimensions(n, widths):
    """Lattice dimensions worth trying. The attacker keeps the narrowest coordinates of secret and error."""
    top = min(sum(c for _, c in widths), 4 * n + 4096)
    step = max(1, n // 2048)
    return list(range(n + step, top, step)) + [top]


def primal(n, lq, widths):
    """Least block size for the primal attack: sqrt(b) <= delta^(2b-d-1) Vol^(1/d) after scaling to unit widths."""
    widths = sorted(widths)
    best = None
    for kept in _dimensions(n, widths):
        d = kept + 1
        vol = ((kept - n) * lq - _kept(widths, kept)) / d
        ok = lambda b: 0.5 * log2(b) <= (2 * b - d - 1) * log_delta(b) + vol
        hi = d if best is None else min(d, best[0] - 1)
        if hi < MIN_BLOCK or not ok(hi):
            continue
        lo = MIN_BLOCK - 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (lo, mid) if ok(mid) else (mid, hi)
        best = (hi, d)
    return best


def dual(n, lq, widths, model, log_adv=0.0):
    """Least cost of the dual attack that reaches advantage 2^log_adv (0: constant advantage, as printed)."""
    widths = sorted(widths)
    c = EXPONENT[model]
    best = (inf, None, None)
    for d in _dimensions(n, widths):
        vol = (n * lq + _kept(widths, d)) / d - lq

        def cost(b):
            log_tau = (d - 1) * log_delta(b) + vol
            if log_tau > 20:
                return inf
            log_eps = 2 - 2 * pi ** 2 * 4 ** log_tau / log(2)
            return c * b + max(0.0, 2 * (log_adv - log_eps) - SIEVE_OUTPUT * b)

        lo, hi = MIN_BLOCK, d if best[0] == inf else min(d, int(best[0] / c) + 1)
        if hi <= lo or cost(hi) == inf:
            continue
        while hi - lo > 2:  # the cost falls steeply and then rises with slope c
            m1, m2 = lo + (hi - lo) // 3, hi - (hi - lo) // 3
            c1, c2 = cost(m1), cost(m2)
            lo, hi = (lo, m2) if c1 < c2 else (m1, hi)
        for b in range(lo, hi + 1):
            if cost(b) < best[0]:
                best = (cost(b), b, d)
    return best


def lwe(n, lq, widths, model):
    """Price of LWE with n unknowns; widths lists the standard deviations of secret and error coordinates."""
    out = {}
    p = primal(n, lq, widths)
    if p:
        out["primal"] = {"bits": EXPONENT[model] * p[0], "beta": p[0], "d": p[1]}
    c, b, d = dual(n, lq, widths, model)
    if b:
        out["dual"] = {"bits": c, "beta": b, "d": d}
    return out


def _profile_head(lq, rows, w, b):
    """Length (log2) of the first vector and number of touched coordinates, for a randomized basis ([Dil] C.3)."""
    slope = 2 * log_delta(b)
    k = sqrt(2 * rows * lq / slope)
    if k <= w:
        return k * slope, min(w, int(k) + 1)
    return rows * lq / w + slope * (w - 1) / 2, w


def sis(rows, cols, lq, bound, norm, model):
    """Price of SIS for a rows x cols matrix over Z_q, in the infinity or Euclidean norm."""
    c = EXPONENT[model]
    if log2(bound) >= lq - (1 if norm == "linf" else 0):
        return {"lattice": {"bits": 0.0, "beta": 0, "d": 0}}
    best = (inf, None, None)
    step = max(8, rows // 256)
    cols = min(cols, 6 * rows + 4096)  # lattice reduction leaves further columns untouched
    for w in list(range(rows + step, cols, step)) + [cols]:
        for b in range(MIN_BLOCK, w + 1):
            if c * b >= best[0]:
                break
            head, used = _profile_head(lq, rows, w, b)
            if norm == "l2":
                cost = c * b if head <= log2(bound) else inf
            else:
                p = erf(bound / (2 ** head / sqrt(used) * sqrt(2)))
                cost = c * b + max(0.0, -used * log2(p) - SIEVE_OUTPUT * b) if p > 0 else inf
            if cost < best[0]:
                best = (cost, b, w)
    return {"lattice": {"bits": best[0], "beta": best[1], "d": best[2]}}


if __name__ == "__main__":
    # Calibration on the block sizes printed in the round-3 specifications.
    q, u = log2(8380417), lambda eta: sqrt(eta * (eta + 1) / 3)
    rows = []
    for name, k, l, eta, z1, z2, printed in [
        ("ML-DSA-44", 4, 4, 2, 350209, 380930, (423, 423, 417)),
        ("ML-DSA-65", 6, 5, 4, 724481, 1048184, (624, 638, 602)),
        ("ML-DSA-87", 8, 7, 2, 769537, 1048336, (863, 909, 868)),
    ]:
        got = (primal(256 * l, q, [(u(eta), 256 * (k + l))])[0],
               sis(256 * k, 256 * (k + l + 1), q, z1, "linf", "classical")["lattice"]["beta"],
               sis(256 * k, 256 * (k + l), q, z2, "linf", "classical")["lattice"]["beta"])
        rows.append((name, got, printed))
    for name, k, s, printed in [("ML-KEM-512", 2, sqrt(1.5), 406), ("ML-KEM-768", 3, 1.0, 626), ("ML-KEM-1024", 4, 1.0, 878)]:
        rows.append((name, (primal(256 * k, log2(3329), [(s, 256 * (2 * k + 1))])[0],), (printed,)))
    worst = 0
    for name, got, printed in rows:
        print(name, "computed", got, "printed", printed)
        worst = max(worst, max(abs(a - b) for a, b in zip(got, printed)))
    print("largest gap in block size:", worst)
    raise SystemExit(0 if worst <= 4 else 1)
