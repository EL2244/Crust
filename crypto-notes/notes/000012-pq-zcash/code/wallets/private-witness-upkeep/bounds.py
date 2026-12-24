# Oracle-model lower bounds in bits: retained state per spend, blind upkeep per note, download per hidden member.
# Query counts and errors are assumed inputs; dl(Q) is the privacy loss against Q classical queries, nu the loss from
# replacing proofs by short fingerprints, which also adds 2^75 queries for computing their statements.
from math import log2, e

h = lambda x: 0 if x <= 0 or x >= 1 else -x * log2(x) - (1 - x) * log2(1 - x)
G = [x / 8 for x in range(8, 2400)]


def pruning(dl, q1, qA, eps, nu=0):
    best = (0, 0, 0, 0)
    for lt in G:
        for r in range(2, 140):
            Q = 2 * r * 2 ** (q1 + lt) + 3 * 2**qA + (nu > 0) * 2**75
            x = 3 * 2 ** (qA - lt) + 2.0**-r + dl(Q) + eps + 3 * nu
            if x < 0.5 and (1 - 2 * x) * log2((1 - x) / x) > best[0]:
                best = ((1 - 2 * x) * log2((1 - x) / x), lt, r, log2(Q))
    return best


def retrieval(dl, nS, eps, ks=range(1, 90), nu=0, A=2**24):
    best = (0, 0, 0, 0)
    for k in ks:
        for ld in G[:400]:
            tau = 2**-ld / 2**k
            Q = 400 * 2**nS * 2 ** (27 + k) / tau**2 + 2 ** (27 + k) + (nu > 0) * 2**75
            ep = 2**k * (eps + nu) / (1 - nu)
            s = ep + 2**k * tau / (1 - nu) + dl(Q) + 2 * nu + 2 * (ep + nu)
            if s <= 0.5:
                v = ((A - 1) * ((1 - s) * k - h(s)) - k - 1) / A
                if v > best[0]:
                    best = (v, k, ld, log2(Q))
    return best


print("== privacy loss Q/2^lam")
for lam in (256, 216, 128):
    dl = lambda Q: Q / 2**lam
    for q1, qA, le in ((16, 45, 40), (16, 45, 108), (49, 45, 40), (16, 75, 40), (75, 75, 40)):
        print(
            "pruning lam",
            lam,
            "q1",
            q1,
            "qA",
            qA,
            "eps 2^-%d" % le,
            "bits %.1f theta 2^-%.1f r %d Q 2^%.1f" % pruning(dl, q1, qA, 2.0**-le),
        )
    x = min(3 * 2 ** (45 - lt) + 2.0**-r + dl(2 * r * 2 ** (49 + lt)) + 2**-40 for lt in G for r in range(4, 80))
    print("upkeep lam", lam, "bits per note %.4f" % (1 - h(x)))
    for nS, le in ((46, 108), (75, 108), (46, 40)):
        print(
            "inclusion lam",
            lam,
            "nS",
            nS,
            "eps 2^-%d" % le,
            "bits %.2f kappa %d log 1/(k tau) %.2f Q 2^%.1f" % retrieval(dl, nS, 2.0**-le),
        )
    for nS in (46, 75):
        print(
            "exclusion lam",
            lam,
            "nS",
            nS,
            "bits %.4f kappa %d log 1/(k tau) %.2f Q 2^%.1f" % retrieval(dl, nS, 2.0**-40, [1]),
        )
print("== other losses: pruning at eps 2^-40 and 2^-108, inclusion at eps 2^-108")
for name, dl in (("Q/2^256", lambda Q: Q / 2**256), ("Q^2/2^256", lambda Q: min(1, Q / 2**128) ** 2)):
    for nn, nu in (("0", 0), ("2^-80", 2.0**-80)):
        print(
            name,
            "nu",
            nn,
            "%.1f %.1f %.1f"
            % (
                pruning(dl, 16, 45, 2.0**-40, nu)[0],
                pruning(dl, 16, 45, 2.0**-108, nu)[0],
                retrieval(dl, 46, 2.0**-108, nu=nu)[0],
            ),
        )
print(
    "members per MiB at 108 and 236 bits",
    8 * 2**20 // 108,
    8 * 2**20 // 236,
    "; h(p)<=40p from p=2^%.2f" % (log2(e) - 40),
)
