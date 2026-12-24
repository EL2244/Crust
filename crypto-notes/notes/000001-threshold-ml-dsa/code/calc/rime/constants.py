"""The figures that proofs/rime.md and specs/rime.md mark as computed, apart from the sampler's (sampler.py).

Run: python3 constants.py

The first six lines print a value beside its bound. Each row is tested on Lambda and on the conditions in row(), and a
row of suite 1 also on the four further bounds that the proof states after Theorem 1. As a control, ln M of
one row is lowered by 2 percent, and the bound on Lambda must then fail.
"""
import sys
from math import comb, lcm
from mpmath import mp, mpf, exp, log, sqrt, erfc, pi, binomial

mp.prec = 400
q, A, QS = 8380417, 4096, mpf(2)**64
ES = (1 + mpf(2)**-110) / (1 - mpf(2)**-110)
D0 = mpf(2)**-58
lg = lambda x: float(log(x, 2))
Phi = lambda x: erfc(-x / sqrt(2)) / 2
phi = lambda x: exp(-x * x / 2) / sqrt(2 * pi)

# T N K V lnMZ nom tilt -off nb
ROWS = {
"stock pieces (suite 1; suite 2 has smaller K)": """
2 2 12 222800000 6652000000 18950000 32 32711544669 5
2 3 14 225500000 30320000000 98850000 32 31857919919 6
2 4 17 228200000 33810000000 118700000 32 32546188428 7
2 5 18 230900000 36810000000 138400000 32 32667521254 7
3 3 31 161200000 5749000000 18950000 32 32810328916 5
3 4 48 166900000 29300000000 118700000 32 32387274638 7
3 5 75 170700000 321900000000 1503000000 30 30623116821 9
4 4 83 128000000 5206000000 19770000 34 33694018438 5
4 5 213 133900000 29160000000 144200000 32 31197568697 7
5 5 244 107200000 4839000000 19770000 34 33711198307 5
""",
"stock pieces at ML-DSA-87 (suite 3)": """
2 2 9 194400000 4255000000 8484000 32 35083440358 4
2 3 10 199400000 19470000000 42420000 32 35750234031 5
2 4 11 201900000 21630000000 50900000 32 36238786560 6
2 5 12 204500000 23620000000 59390000 32 36509369500 6
3 3 18 139600000 3651000000 8484000 32 35197256991 4
3 4 25 144900000 18540000000 50900000 32 36213016757 6
3 5 35 146700000 201900000000 644800000 32 36939939972 8
4 4 38 111300000 3301000000 8484000 32 35304631174 4
4 5 76 116700000 18350000000 59390000 32 36626407359 6
5 5 86 93400000 3061000000 8484000 32 35337917170 4
""",
"rebalanced Gaussian pieces": """
2 2 9 210000000 4565000000 8840000 36 40888982674 6
2 3 10 213400000 20830000000 43120000 34 40361934214 7
2 4 11 216100000 23010000000 51530000 34 40579990539 7
2 5 12 218400000 25370000000 61610000 34 40688733096 7
3 3 17 151400000 3894000000 8737000 36 40901049006 6
3 4 25 156700000 20290000000 53940000 34 40536916440 7
3 5 37 161800000 230200000000 733300000 34 40936507709 9
4 4 36 120600000 3502000000 8683000 36 40897845931 6
4 5 83 127300000 20820000000 67540000 34 40642490976 7
5 5 81 101200000 3289000000 8972000 36 40619952429 6
""",
}


def costs(nu, lnM, zeta):
    """The clipped mass, G and the costs of a flag and of a release at a shift of length nu (Lemma 8)."""
    M, m, s = exp(lnM), nu * nu / 2 - lnM, nu / sqrt(1 - zeta)
    plus = s * phi(m / s) + m * Phi(m / s)
    G = (exp(-A * m + A * A * s * s / 2) * Phi(m / s - A * s) - Phi(m / s) + A * plus) / M
    clip = ES * (plus + M * D0)
    flag = 3 * mpf(2)**-110 + ES * clip
    cost_flag = A * A * flag * flag / (2 * (M - 1)) * exp(A * flag * max(1, 1 / (M - 1)))
    cost_rel = exp(2 * A * clip) * ES * M * (G + A * A * D0 * D0 * M * exp(nu * nu) / 2)
    return clip, G, cost_flag, cost_rel


# smoothing width, tau, root of the filter's bound, square of the key check's ratio, its cap, lengths of the two parts
SETS = {65: (1183, 49, 64, 112896, 4, 1280, 1536), 87: (941, 60, 78, 208860, 5, 1792, 2048)}


def row(T, N, K, V, lnMZ, nom, tilt, off, nb, spoil, level=65):
    width, tau, filter_root, spread, cap, n1, n2 = SETS[level]
    L = lcm(*range(1, min(T, N - T + 1) + 1))
    Z = 64 * L * L * V
    lnM, zeta, budget = mpf(lnMZ) / Z * spoil, mpf(width**2) / V, mpf(off) / 2**30
    M, nu0, m0 = exp(lnM), sqrt(mpf(2 * nom) / Z), budget / tilt
    ratio = filter_root / sqrt(spread)
    xmax = m0 + ratio * (cap - m0) + (1 - ratio) * mpf("0.01") / tilt + mpf(2)**-20
    numax = nu0 * sqrt(xmax)
    # G is nondecreasing, so a cell is bounded by G at its right end and the weight at its left end.
    # Cells are halved until each bound lies within a factor 1.0005 of the best value seen.
    G = lambda x: costs(nu0 * sqrt(x), lnM, zeta)[1]
    cells, best, sup = [(xmax * i / 64, xmax * (i + 1) / 64) for i in range(64)], mpf(0), mpf(0)
    best = max(G(hi) * exp(-tilt * hi) for lo, hi in cells)
    while cells:
        lo, hi = cells.pop()
        right = G(hi)
        best = max(best, right * exp(-tilt * hi))
        if right * exp(-tilt * lo) <= best * mpf("1.0005"):
            sup = max(sup, right * exp(-tilt * lo))
        else:
            cells += [(lo, (lo + hi) / 2), ((lo + hi) / 2, hi)]
    mean = 8 * ES * exp(budget + mpf("0.01")) * sup
    clip, G, flag, rel = costs(numax, lnM, zeta)
    psi = max(h * M**(1 - h) for h in range(1, T + 1))
    Lam = (1 + mpf(2)**-74)**8 * QS * K * (psi * exp(256 * T * rel + 2 * A * clip) * (mean + 3 * A * A * D0 * D0)
                                          + T * (flag + A * (ES - 1)))
    # The integer e of Accept, term by term: Sample stays within 13 deviations, and a share within 2^nb.
    W = tau * 2**nb
    size = 2 * L * 13 * W * (n1 * sqrt(32 * V) + 8 * n2 * sqrt(V)) + (n1 + 2 * n2) * W * W + lnMZ
    conditions = size < 2**54 and clip <= 0.5 and ES * M * exp(numax**2) <= 6 and 2**30 <= Z <= 2**46 and budget < cap * tilt \
        and zeta <= mpf("0.5") and K > T and tilt <= 64
    return dict(M=M, nu0=nu0, numax=numax, clip=clip, flag=flag, rel=rel, mean=mean, Lam=Lam, zeta=zeta, ok=conditions)


def floor(T, N, K, Lam, lam_s, M):
    """Theorem 1 for the released win with all advantages 0, at f = 0 and the counts that section 4 names."""
    two = mpf(2)
    Qh, Qrun, Qg, Qoff, Qc, Qa = two**128, two**24, two**24, two**92, two**68, QS * K
    once = Qoff**2 / two**385 + 3 * Qh**2 / two**513 + (Qrun**2 + N * Qh + (N + mpf("0.01")) * Qh * Qrun) / two**256
    run = Qh / two**256 + N * N / two**512
    Y = two**-219 + (1 + ES**2 / (M - 1)) * 2331 * Qa * ES / two**6000
    core = Qa * ES * (Qh + 8 * Qa) / two**6000 + exp(Lam / A) * (ES**((T + 2) * Qa) * (Qa / two**443 + Y))**(1 - mpf(1) / 4080)
    return once + Qg * (run + Qc * Qh / two**384 + two**-219 + two**-540 + exp(lam_s) * core**(1 - two**-14))


def main():
    bad = []

    def check(name, value, bound):
        print(f"{name}: 2^{value:.2f}, bound 2^{bound}")
        if not value <= bound:
            bad.append(name)

    sizes = [0] * 1024
    for w in range(q):
        sizes[(w + (w >> 10)) >> 13] += 1
    assert (min(sizes), max(sizes)) == (8177, 8185)
    for T in range(1, 11):
        assert all((((2 * x + T) * q >> 11) % q * 2**16 + q // 2) // q % 2**16 == 32 * (2 * x + T) % 2**16 for x in range(1024))
    check("a given string is a challenge input (Lemma 6)", 48 + 1536 * lg(mpf(64 * 8185) / q), -6000)
    p0 = 1 - (mpf(254 * 49 * 48) / (255 * 4096))**8
    assert p0 > mpf("0.9885")
    check("2,330 simulated trials fail (Lemma 11)", 2330 * lg(1 - (p0 - mpf(2)**-71) / (8 * ES)), -443)
    challenges = binomial(256, 49) * mpf(2)**49
    mean, x = mpf(2)**384 / challenges, mpf(2)**-74
    check("the table of SampleInBall is not balanced", lg(2 * challenges) - float(x * x * mean / (2 + x) / log(2)), -540)
    check("Sample fails", lg(64 * comb(44, 4)) - 144, -120.9)
    check("a polynomial of a piece fails", lg(sum(binomial(1088, k) * (mpf(9) / 16)**k * (mpf(7) / 16)**(1088 - k) for k in range(256))), -354)
    low, extra, a = 2**80 // q, 2**80 % q, 2**14
    moment = (extra * (mpf(low + 1) * q / 2**80)**a + (q - extra) * (mpf(low) * q / 2**80)**a) / q
    check("divergence of a mask coefficient", lg(log(moment) / (a - 1)), -105.1)
    for name, text in ROWS.items():
        print(name)
        for line in text.split("\n")[1:-1]:
            T, N, K, *rest = map(int, line.split())
            level = 87 if "87" in name else 65
            r, (n1, n2) = row(T, N, K, *rest, 1, level), SETS[level][5:]
            QA = QS * K
            lam_s = (QA * T + 1) * ((n1 + n2) * mpf(2)**mpf("-92.43") + mpf(2)**mpf("-118.1")) + QA * comb(T, 2) * n1 * mpf(2)**mpf("-105.1")
            print(f"  {T} of {N}: M {float(r['M']):.4f}  nu0 {float(r['nu0']):.4f}  numax {float(r['numax']):.4f}  clip {lg(r['clip']):.2f}"
                  f"  flag {lg(r['flag']):.2f}  release {lg(r['rel']):.2f}  mean {lg(r['mean']):.2f}  Lambda {float(r['Lam']):.1f}"
                  f"  Lambda_s {float(lam_s):.4f}  1/(M-1) {float(ES**2 / (r['M'] - 1)):.3f}"
                  f"  smoothing 2^{lg(ES**((T + 2) * QA) - 1):.1f}"
                  + (f"  bound at zero advantage 2^{lg(floor(T, N, K, r['Lam'], lam_s, r['M'])):.1f}"
                     f"  released {float(K * p0 * r['M']**-T):.1f} to {float(K / r['M']):.1f}") * (level == 65))
            if not (r["ok"] and r["Lam"] <= (1635 if "suite 1" in name else 1643)):
                bad.append(f"{name}, {T} of {N}")
            if "suite 1" in name and not (lam_s < mpf("0.01") and ES**((T + 2) * QA) < 1 + mpf(2)**-34 and ES**2 / (r["M"] - 1) < mpf("1.69")
                                          and floor(T, N, K, r["Lam"], lam_s, r["M"]) < mpf(2)**-101):
                bad.append(f"{name}, {T} of {N}, further bounds")
    control = row(*map(int, next(iter(ROWS.values())).split("\n")[2].split()), mpf("0.98"))["Lam"]
    print(f"control: Lambda {float(control):.0f} with a lower M at 2 of 3, {'seen' if control > 1643 else 'not seen'}")
    bad += ["control"] * (control <= 1643)
    print("sizes in bytes: T of N, pieces, key generation at party 1 without its acknowledgement (4627 more), recovery data with a name of four bytes")
    for line in next(iter(ROWS.values())).split("\n")[1:-1]:
        T, N = map(int, line.split()[:2])
        held = comb(N - 1, T - 1)
        certification = 32 * (N + held) + 64 + 4627
        rounds = [96 + 64 * (N - 1), 1568 + 32 + 4627,
                  64 * (2 * N - 1) + 64 + 4416 * held + (N - 1) * (1568 + 32 * comb(N - 2, T - 1)), 48, certification]
        data = 4 + 9 + 2592 * N + 64 + 96 + 32 * N * (N + 1) + 4416 * comb(N, T - 1) + N * certification
        print(f"  {T} of {N}: {comb(N, T - 1)}, {sum(rounds)}, {data}")
    print("adaptive factors: T of N, weak, released")
    for T, N in ((2, 3), (3, 5), (4, 5), (5, 5)):
        print(f"  {T} of {N}: {comb(N, T - 1)}, {sum(comb(N, f) for f in range(T))}")
    print("failed: " + ", ".join(bad) if bad else "all bounds hold")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
