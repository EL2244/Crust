"""Byte model of the compressed form, and its values at the prototype's parameters.

shared_bytes() estimates the part of a compressed posting that all slots share: the argument Sigma of
Section E, the paths to the query points, and the contraction of the folded table. It searches the
parameters of Sigma in the range of Lemma (compression), as the prototype does, and takes the shortest.
Two terms are allowances and not exact counts: 0.6 digests per query in a batch of Merkle paths, and
150 bytes per posting for headers and counters. parameters.py uses the same model for the design.
"""

from math import ceil, lgamma, log, log2


def log_binomial(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def shared_bytes(*, log_n, bits, L, digest, m, ell, tau, t, N, D, cells, folds, D_e, contraction, z_q=24, unique=False):
    """Bytes shared by the 2^log_n slots of a posting, and the parameters of Sigma that give them.

    bits is log2 of 1/epsilon; L and digest are sizes in bytes; cells counts the places of a row that
    constraints read; contraction is the number of posted elements of the contracted table.
    """
    # The replaced messages, as (wires, bytes per wire): z over K, the folds, P and u over L.
    messages = [(ell + tau, 8)] + [(2 * (A - 1), L) for A in folds] + [((D + 1) * m + 1, L), (ell, L)]

    def queries(log_inv_rate):
        gain = 1 - log2(1 + 2**-log_inv_rate) if unique else log_inv_rate / 2 - log2(1.05)
        return ceil((bits - z_q) / gain)

    def paths(q, depth):
        return digest * q * (depth - log2(q) + 0.6)

    round2 = 2 * L + 4  # a sumcheck round of degree 2: two coefficients and a counter
    best = sum(w * size << log_n for w, size in messages)
    choice = "all messages clear"
    for kappa2 in range(10):
        k1 = log_n + kappa2
        for r1 in range(3, 9):  # rate 2^-r1 at level 1
            if log_n + r1 > 16 or k1 < 4 or k1 + r1 > 23:
                continue
            t1 = queries(r1)
            level1 = L * (cells + 19) + round2 * kappa2  # the values v_i, and the rounds of step 5
            for w, size in messages:
                rows = -(-w >> kappa2)
                committed = t1 * rows * size + paths(t1, k1 + r1) + L * (w >> kappa2) + digest + 3 * L
                level1 += min(w * size << log_n, committed)
            for k2 in [0] + list(range(4, k1 + 1)):  # 0: the pair of step 6 is sent in the clear
                for r2 in range(4, 11):
                    if k1 + r2 > 24:
                        continue
                    if k2 == 0:
                        level2 = 2 * L << k1
                    else:
                        t2 = queries(r2)
                        level2 = (t2 + 1) * (2 * L << k1 - k2) + paths(t2, k2 + r2) + (2 * L << k2) + round2 * k2
                    if level1 + level2 < best:
                        best = level1 + level2
                        choice = f"k1={k1} rate1=2^-{r1} t1={t1}"
                        choice += f" k2={k2} rate2=2^-{r2} t2={t2}" if k2 else " one level"
    session_paths = digest * t * log2(N / t)
    table = L * contraction + D_e * round2
    slot_rounds = log_n * ((D + 1) * L + 4)
    return best + session_paths + table + slot_rounds + 150, choice


def prototype_payment(log_n, log_N, z_x, unique=False):
    """(t, ell, tau, bytes per payment) for the prototype at 2^26 records."""
    m, D, D_e, L, public = 22, 17, 16, 16, 405
    cells, N, need = 1332 + 2 * D_e, 1 << log_N, 128 + log_n
    t = 10
    while True:
        ell = cells + L // 2 * (D + 1) + t + 1
        tau = 50
        # The prototype's multipliers are structured, which costs log2(m + 2) bits per coefficient.
        while (tau + 1) * (64 - log2(m + 2)) < need + log_binomial(N, ell + 2 * tau + 1):
            tau += 1
        if t * log2(N // t * t / (ell + 3 * tau + t)) >= need - z_x:
            break
        t += 1
    shared, _ = shared_bytes(
        log_n=log_n,
        bits=128,
        L=L,
        digest=32,
        m=m,
        ell=ell,
        tau=tau,
        t=t,
        N=N,
        D=D,
        cells=cells,
        folds=(16, 8, 8),
        D_e=D_e,
        contraction=512,
        z_q=z_x - 2,
        unique=unique,
    )
    return t, ell, tau, round(public + t * (2 * m + L + 8) + shared / 2**log_n)


if __name__ == "__main__":
    print("Model at the prototype's parameters: 2^26 records, N = 2^15, z_x = 26")
    print("batch    t   ell  tau  bytes (Johnson)  bytes (unique decoding)")
    for log_n in (0, 6, 8, 10):
        t, ell, tau, johnson = prototype_payment(log_n, 15, 26)
        print(f"{2**log_n:5} {t:4} {ell:5} {tau:4} {johnson:16} {prototype_payment(log_n, 15, 26, True)[3]:24}")
