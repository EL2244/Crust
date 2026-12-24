"""One key signs one message under the s and the f set of a level (Section "Three misuses").

    python3 two_sets.py [path/to/faest-ref]

With equal rho the two trees share their root and iv, so a leaf that the f signature hides can
be computed from the s signature. The search below sees only the public key and the signatures.
"""

import random
from multiprocessing import Pool

from signers import Faest, library, sign
from faest import B

LEVELS = ("128", "192", "256", "EM-128", "EM-192", "EM-256")
RUNS = 4


def known_nodes(F, msg, pk, sig, limit):
    """The tree keys that a signature opens, expanded below the inner nodes before limit."""
    *_, opening, ch3, ivp, _ = F.parse(sig)
    iv = F.H(4, ivp + F.H(8, pk[0] + pk[1] + msg, 2 * F.lb), 16)
    nodes = opening[F.nlc * F.tau * F.lb :]
    revealed = F.revealed(F.hidden(F.decode(ch3)))
    known = {a: nodes[t * F.lb : (t + 1) * F.lb] for t, a in enumerate(revealed)}
    for a in range(limit):
        if a in known:
            children = F.prg(known[a], iv, a, 2 * F.lam)
            known[2 * a + 1], known[2 * a + 2] = children[: F.lb], children[F.lb :]
    return known, iv


def recover(S, F, msg, pk, sig_s, sig_f):
    """The key, or None."""
    theirs, _ = known_nodes(S, msg, pk, sig_s, F.L - 1)
    ours, iv = known_nodes(F, msg, pk, sig_f, F.L - 1)
    c, _, _, d, _, _, ch3, _, _ = F.parse(sig_f)
    for i, hidden in enumerate(F.decode(ch3)):
        if F.pos(i, hidden) in theirs:
            leaves = ours | {F.pos(i, hidden): theirs[F.pos(i, hidden)]}
            seeds = [F.leaf(leaves[F.pos(i, j)], iv, i, F.uh(iv))[0] for j in range(F.N[i])]
            witness = d ^ ([0] + c)[i] ^ F.conv(seeds, iv, i + 2**31)[0]
            k = B(witness & ((1 << F.lam) - 1), F.lb)
            if F.owf(k, pk[0]) == pk[1]:
                return k
    return None


def run(job):
    mode, level, number = job
    coins = random.Random(repr(job)).randbytes
    S, F = Faest(level + "s"), Faest(level + "f")
    k, pk = F.keygen(coins)
    msg, zero, secret = coins(20), bytes(F.lb), coins(F.lb)
    # H_3 hashes k || mu || rho, so a name appended to rho is appended to its input.
    rho_s, rho_f = {
        "deterministic": (zero, zero),
        "secret constant rho": (secret, secret),
        "fresh rho": (secret, coins(F.lb)),
        "deterministic, name in H_3": (zero + S.name.encode(), zero + F.name.encode()),
    }[mode]
    sig_s, sig_f = sign(S.name, msg, k, pk, rho_s), sign(F.name, msg, k, pk, rho_f)
    return recover(S, F, msg, pk, sig_s, sig_f) == k


if __name__ == "__main__":
    print("Signer:", "faest-ref" if library else "first/faest.py")
    total = len(LEVELS) * RUNS
    with Pool(4) as pool:
        for mode, expected in (
            ("deterministic", total),
            ("secret constant rho", total),
            ("fresh rho", 0),
            ("deterministic, name in H_3", 0),
        ):
            found = sum(pool.map(run, [(mode, l, n) for l in LEVELS for n in range(RUNS)], 1))
            assert found == expected
            print(f"PASS {mode}: key recovered in {found} of {total} runs", flush=True)
