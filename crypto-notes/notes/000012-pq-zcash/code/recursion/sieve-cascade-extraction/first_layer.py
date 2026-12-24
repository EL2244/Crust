#!/usr/bin/env python3
"""The seal of flat-block-seal as a hidden first layer (Proposition 3).

Searches aligned shapes for a block of 7,500 payments, checks every round error in exact rationals,
and counts the bytes published, the body, the hash calls of the check and the sum Sigma of Theorem 2.
Work is in the units of the seal's cost model, 30 ns. A Keccak permutation costs KECCAK units (keccak_rate.out).
"""

from fractions import Fraction as Fr
from itertools import product
from math import ceil, isqrt, log2, prod

Q = 2**128
N, NU_VARS = 7680, 13  # instances, and the variables that index them
U, SLOT = 43008, 6928  # field elements per instance, and those that hold the wallet proof
DEPTH, NU_L, N_Z = 4, 22, 53  # the seal's circuit of depth 4 (gate_form.out)
PER_PROOF = 1391722  # the seal's model speed, 42 ms per wallet proof
TAIL = 16 * N * SLOT // 4**6  # six sieve levels of four rows
KECCAK = 2
SMALL = 10  # grinding bits of a short hidden round with no other need for them
# the proof's long form; the circuit, with the proof aligned
assert 128 * SLOT >= 886656 and 128 * U >= 5331064 + 63 + 128


def nonce(g):
    return (g + 1.6) / 8


class Hash:
    def __init__(self, digest, rate, arity):
        self.digest, self.rate, self.arity = digest, rate, arity

    def calls(self, size):
        return size // self.rate + 1


def aligned(rs):
    """N = r_0 ... r_{i-1} rbar and r_i = rbar 2^c for some i."""
    for i, r in enumerate(rs):
        rbar, rem = divmod(N, prod(rs[:i]))
        if rem == 0 and r % rbar == 0 and (r // rbar) & (r // rbar - 1) == 0:
            return True
    return False


def level(h, r, k, low_bits, g_root):
    """Options (calls, work, data) for a level with r rows of length k, by Lemma 5 of the seal with strata."""
    R = ceil(log2(r))
    nv = R - 1 + low_bits
    out = []
    for q, gf, eta in product(range(8, 90), (20, 22, 24, 26, 28), (4, 10, 30)):
        lo = max(q, ceil(q * log2(1.5 * k / q) / log2(h.arity)))
        # T: total depth of the q strata
        for T in range(lo, lo + int(20 * q / log2(h.arity)), max(1, q // 6)):
            n = h.arity ** (T // q) * (q + T % q * (h.arity - 1))
            if not 15 < 128 + q * log2(n * k) / 2 - q * log2(q) - T * log2(h.arity) < 36:
                continue
            a0 = isqrt(n * (k - 1)) * (1000 + eta) // 1000 + 1
            G = 2**gf
            d, D = -(-5 * n // (2 * G)), 3 * G // 10
            a = a0 + R * d
            g = 128 + q * log2((a - 1) / q) - T * log2(h.arity)
            if a0 > n or a - 2 * R * d < k or not 20 < g < 36:
                continue
            L = n * (a0 - k + 1) // (a0 * a0 - n * (k - 1))
            log_theta = log2(0.29 * G / R) - 128
            s = [ceil((3 * (128 + log2(L / D)) - i * log_theta + 0.01) / (128 - log2(nv))) for i in range(1, R + 1)]
            g = ceil(10 * g + 0.01) / 10
            g0 = max(g_root, ceil(gf + log2(0.29)))
            msgs = [2 * s[0]] + [2 + 2 * s[i] - s[i - 1] for i in range(1, R)]  # answers; folds 2 to R
            nodes = T + ceil((q - 1) / (h.arity - 1))
            calls = q * h.calls(16 * r) + nodes + sum(h.calls(16 * m) for m in msgs)
            body = q * 16 * r + T * (h.arity - 1) * h.digest + 16 * sum(msgs)
            work = (
                n * (KECCAK * (h.calls(16 * r) + 1 / (h.arity - 1)) + r * log2(k) * 0.035)
                + r * k * (2 + 0.07 * log2(k))
                + 2 ** (g + 2.2)
                + R * 2 ** (gf + 1.2)
                + 2 ** (g0 + 1.2)
            )
            tree = n + ceil((n - 1) / (h.arity - 1))
            out.append(
                (
                    calls,
                    work,
                    dict(
                        r=r,
                        k=k,
                        n=n,
                        q=q,
                        T=T,
                        a0=a0,
                        L=L,
                        d=d,
                        D=D,
                        s=s,
                        nv=nv,
                        gf=gf,
                        g=g,
                        g0=g0,
                        body=body,
                        tree=tree,
                        calls=calls,
                    ),
                )
            )
    out.sort(key=lambda x: x[:2])
    front = []
    for x in out:
        if not front or x[1] < front[-1][1] * 0.98:
            front.append(x)
    return front


def certify(h, x):
    """The conditions and errors of the seal's Lemma 5, exactly."""
    n, k, q, R, G = x["n"], x["k"], x["q"], len(x["s"]), 2 ** x["gf"]
    a, theta = x["a0"] + R * x["d"], Fr(29 * G, 100 * R * Q)
    assert x["a0"] ** 2 > n * (k - 1) and x["a0"] <= n and a - 2 * R * x["d"] >= k
    assert all(Fr(Q * x["L"], x["D"]) ** 3 * Fr(x["nv"], Q) ** t <= theta ** (i + 1) for i, t in enumerate(x["s"]))
    assert R * theta * Q <= 2 ** x["g0"]
    assert (Fr(n, x["d"]) + x["D"] + 2) / Q + R * theta <= Fr(G, Q)
    query = Fr(a - 1, q) ** q / h.arity ** x["T"] + Fr(1, Q)
    assert (query * Q) ** 10 <= 2 ** round(10 * x["g"])


def search(name, h, budget, g_root, tail):
    left = 2**budget - 7500 * PER_PROOF
    best, memo = None, {}
    for J in (3, 4, 5):
        for rs in product((8, 16, 30, 32, 60, 64), repeat=J):
            last, rem = divmod(N * U, prod(rs))
            if rem or not 32 <= last <= 1024 or not aligned(rs):
                continue
            cur, k = [(h.calls(16 * last), 0, [])], N * U
            for i, r in enumerate(rs):
                k //= r
                low = sum(ceil(log2(x)) for x in rs[i + 1 :]) + ceil(log2(last))
                if (r, k, low) not in memo:
                    memo[r, k, low] = level(h, r, k, low, g_root)
                nxt = sorted(
                    ((c + x[0], w + x[1], p + [x[2]]) for c, w, p in cur for x in memo[r, k, low] if w + x[1] <= left),
                    key=lambda x: x[:2],
                )
                cur = []
                for x in nxt:
                    if not cur or x[1] < cur[-1][1] * 0.995:
                        cur.append(x)
            if cur and (best is None or cur[0][0] < best[0]):
                best = cur[0] + (last,)
    calls, work, plan, last = best
    for x in plan:
        certify(h, x)
    ground = NU_VARS + DEPTH * (NU_VARS + NU_L)  # rounds of steps 4 and 5, with one bit of grinding
    clear = 16 * (2 * ground + 3 * DEPTH + 7) + 24 * (2 * N_Z + 2) + (ground + 1) / 4
    clear += sum(32 + nonce(x["gf"]) for x in plan)  # the first fold of each level
    grinds = [SMALL] * (1 + tail)  # the pin round, and the round that sends the tail
    sigma = sum(2.0**-g for g in grinds)
    # root, later folds, and the round before its queries
    for x in plan:
        grinds += [x["g0"]] + [x["gf"]] * (len(x["s"]) - 1) + [x["g"]]
        sigma += x["tree"] * 2.0 ** -x["g0"] + (len(x["s"]) - 1) * 2.0 ** -x["gf"] + 2.0 ** -x["g"]
    digests = sum(h.digest + nonce(g) for g in grinds)
    calls += h.calls(TAIL) * tail
    body = sum(x["body"] for x in plan) + 16 * last + TAIL * tail
    rounds = len(grinds) + len(plan) + ground + DEPTH + 7 + N_Z + 2
    print(f"{name}: budget 2^{budget}, last vector {last}")
    for x in plan:
        print(
            f"    r {x['r']} k {x['k']} log2 n {log2(x['n']):.2f} q {x['q']} path nodes {x['T']} L {x['L']} d {x['d']} pins {x['s']}"
            f" grinding: root {x['g0']} folds {x['gf']} query {x['g']}; calls {x['calls']}"
        )
    print(
        f"    rounds {rounds}, of which {len(grinds)} send a digest; clear bytes {clear:.0f}, digests and nonces {digests:.0f},"
        f" published {clear + digests:.0f}"
    )
    print(
        f"    check {calls} calls, log2 of 12,800 bits per call {log2(12800 * calls):.2f}; body {body} bytes;"
        f" log2 of tree nodes {log2(sum(x['tree'] for x in plan)):.1f}; Sigma {sigma:.2f}"
    )
    print(
        f"    committed {16 * N * U / 1e9:.1f} GB, encoded {sum(16 * x['r'] * x['n'] for x in plan) / 1e9:.0f} GB,"
        f" work {(work + 7500 * PER_PROOF) * 30e-9:.0f} core-seconds"
    )


if __name__ == "__main__":
    print(f"word {16 * N * SLOT} bytes, tail {TAIL} bytes")
    for s, budget, g_root in (("S", 35, 29), ("M", 38, 33)):
        search(f"{s}, 512-bit digests", Hash(64, 136, 2), budget, g_root, True)
        search(f"{s}, 384-bit digests", Hash(48, 136, 2), budget, g_root, True)
        search(f"{s}, heuristic tower", Hash(32, 168, 5), budget, 0, False)
