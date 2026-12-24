"""Section B.13: round errors of the registry's eight shapes, in bits."""
from math import ceil, comb, log2, sqrt

Q = 2.0 ** 192
SHAPES = {  # The strings of A.3, without the domain byte.
    "P_S": "8,25,1,1,8,1,200,5,12,35,19,3,11,17,18/38,325,3",
    "P_L": "8,25,1,1,8,1,112,5,12,36,18,4,11,16,13/26,188,3",
    "A": "12,52,1,1,8,1,288,6,13,43,20,5,12,16,19/60,475,4",
    "J": "12,52,1,0,0,1,432,6,11,68,19,5,12,17,19/82,690,4",
    "W": "17,106,1,0,0,1,704,7,11,198,17,4,10,82,14,4,9,30,12/77,956,5",
    "D": "13,106,1,0,0,1,512,7,12,59,18,5,11,20,17/83,759,4",
    "rel": "12,52,1,1,8,1,376,6,14,39,21,5,13,15,18/85,629,3",
    "S": "11,52,1,0,0,1,448,6,14,36,18,4,13,16,14/93,781,4",
}


def johnson(n, D, M):
    """Agreement, list size and bad challenges by Theorem 5.12 of ePrint 2026/2056."""
    A = ceil(sqrt(n * D) * (1 + 1 / (2 * M)))
    return A, n * (A - D) / (A * A - n * D), 8 / 3 * n * n * (M + 0.5) ** 3 / D


def fifth_power(n, D, M):
    """The same, by the bound stated as Theorem 4.12 of ePrint 2026/680."""
    rho, m = (D + 2) / n, M + 0.5
    A = int(n * sqrt(rho) * (1 + 1 / (2 * M))) + 1
    bad = n * (2 * m ** 5 + 3 * m * (1 - A / n) * rho) / (3 * rho ** 1.5) + m / sqrt(rho)
    return A, n * (A - D) / (A * A - n * D), bad


def level(bound, n, D, t, g):
    """List size, query error and fold error at the best M in 4..1024."""
    def at(M):
        A, L, bad = bound(n, D, M)
        return L, 2.0 ** -g * ((A - 1) / n) ** t, (bad + 2 * L) / Q
    return min(map(at, range(4, 1025)), key=lambda x: max(x[1:]))


def analyze(text):
    head, pin = ([int(x) for x in part.split(",")] for part in text.split("/"))
    nb, Ln, k, (rho, A, mm) = head[0], head[2], head[6], pin
    ks, d, t, g = (head[7 + i::4] for i in range(4))
    J, r, mu, w = len(ks) - 1, rho - 1, 1 << mm, 3 << ks[-1]
    m = [nb + 8 - sum(ks[:l + 1]) for l in range(J + 1)]
    n = [t[l] << d[l] for l in range(J + 1)]
    D = [(k << (m[l] - m[J])) - 1 for l in range(J + 1)]
    assert A >= k + 3 * r + 1
    L, queries, folds = zip(*(level(johnson, n[l], D[l], t[l], g[l]) for l in range(J)))
    L += (1, 1)
    wide = ks[0] == 7
    err = {
        "weighting the constraints": L[0] * (Ln + 2) * 2 ** (nb + 2) / Q,
        "sumcheck rounds": L[0] * (2 if wide else 126) / Q,
        "rounds of the wide shapes": wide * L[0] * max(2 ** (3 * (nb - 5)), 765) / Q,
        "ring switch": L[0] * 2 ** 31 / Q,
        "folding a codeword": max(folds),
        "out-of-domain point": max([L[l + 1] * (L[l + 1] - 1) / 2 * 2 ** m[l] / Q
                                    for l in range(J - 1)], default=0),
        "queries": max(queries),
        "batching the queries": max((t[l] + 1) * L[l + 1] / Q for l in range(J + 1)),
        "last level: seeds": 2.0 ** (rho * (log2(w) - 64) + log2(comb(n[J], k + 2 * r + 1))
                                     - log2(comb(A - rho, k + r))),
        "last level: zeta": (r + k / mu) / Q,
        "last level: queries": 2.0 ** -g[J] * ((max(A, k + 3 * mu - 1 + r) - 1) / n[J]) ** t[J],
        "batching a step's claims": 160 / Q,
    }
    return err, [  # The columns of the second table.
        max(err.values()),
        err["last level: seeds"],
        max(queries + folds),
        max(max(level(fifth_power, n[l], D[l], t[l], g[l])[1:]) for l in range(J)),
        max(2.0 ** -g[l] * ((1 + (D[l] + 1) / n[l]) / 2) ** t[l] for l in range(J)),
        2.0 ** -g[J] * sqrt(D[J] / n[J]) ** t[J],
    ]


results = {name: analyze(text) for name, text in SHAPES.items()}
print("Each kind of round, least over the shapes")
for kind in results["W"][0]:
    print(f"  {kind:26} {-log2(max(err[kind] for err, _ in results.values())):7.2f}")
print("\n                            levels before the last     last queries")
print("shape    weakest    seeds  2026/2056  2026/680  unique    at Johnson")
for name, (_, row) in results.items():
    print(f"{name:5}" + "".join(f"{-log2(x):10.2f}" for x in row))
