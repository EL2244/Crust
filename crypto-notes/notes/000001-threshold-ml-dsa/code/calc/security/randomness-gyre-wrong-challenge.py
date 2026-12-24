"""Gyre on an untrusted log: one wrong challenge at one honest party in one attempt gives the key to f corrupt parties.

Run: python3 randomness-gyre-wrong-challenge.py
Models: the opening of psi and psi' from Shamir shares of degree f (O1 and step 13 of specs/gyre-async.md), with no echo
of the challenge. The prepared attempt is ideal. Party i sends each party k the sum over g of k^g v_g for each column of
f + 1 of its points. It multiplies by a challenge c' that the attacker can compute (another build), or by c with one
sign flipped at a place that the attacker does not know. The attacker holds f parties and knows the opened values, so
it knows what i should have sent. The error is linear in c' - c times i's share of s1.
Control: party i uses the true challenge.
"""
from _gyre_model import *
from _linear_mod_q import solve_all


def play(f, kind, fault, seed):
    rng = np.random.default_rng(seed)
    key, corrupt, i = Key(rng), list(range(1, f + 1)), f + 1
    a = Attempt(key, rng)
    c, psi, psi2, _ = a.run(b"approved")
    guesses = [sample_in_ball(b"fault")] if kind == "build" else [c * (1 - 2 * (np.arange(N) == x)) for x in np.flatnonzero(c)]
    wrong = guesses[rng.integers(len(guesses))]

    def share(v):
        co = [v % Q] + [rng.integers(0, Q, v.shape) for _ in range(f)]
        return {x: sum(pow(x, d, Q) * co[d] % Q for d in range(f + 1)) % Q for x in corrupt + [i]}

    S, X1, X2 = share(key.s1), share(a.xi), share(a.x)
    pad = -(L + K) * N % (f + 1)
    columns = lambda *parts: np.pad(np.concatenate([p.reshape(*p.shape[:-2], -1) for p in parts], -1) % Q,
                                    [(0, 0)] * (parts[0].ndim - 2) + [(0, pad)]).reshape(*parts[0].shape[:-2], -1, f + 1)
    point = lambda x, ch: columns(X1[x] + 8 * mul(ch, S[x]), X2[x] - 16 * mul(ch, key.t - apply(key.A, S[x])))
    V = np.array([[pow(k, g, Q) for g in range(f + 1)] for k in corrupt])
    sent = point(i, wrong if fault else c) @ V.T % Q

    w = lagrange([0] + corrupt, i)
    true = (w[0] * columns(psi, psi2) + sum(w[j + 1] * point(k, c) % Q for j, k in enumerate(corrupt))) % Q
    error = (sent - true @ V.T) % Q
    unit = np.eye(L * N, dtype=np.int64).reshape(-1, L, N)
    images = np.concatenate([apply(key.A, part) for part in np.split(unit, 20)])
    M = (columns(8 * unit, 16 * images) @ V.T % Q).reshape(L * N, -1).T
    Y = np.array([(error - columns(np.zeros((L, N), np.int64), -16 * mul(x - c, key.t)) @ V.T % Q).ravel() for x in guesses]).T
    keep = min(len(Y), L * N + 40)
    rows = np.sort(rng.permutation(len(Y))[:keep]) if f > 1 else np.arange(len(Y))[-keep:]
    for x, product in zip(guesses, solve_all(M[rows], Y[rows])):
        s1 = centre(interpolate(corrupt + [i], [S[k] for k in corrupt] + [divide(product.reshape(L, N), x - c) % Q], 0))
        if np.abs(s1).max() <= ETA:
            return len(Y), bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)
    return len(Y), False


for kind, word in (("build", "wrong challenge"), ("sign", "one sign of the challenge flipped")):
    for f in (1, 8):
        for fault in (True, False):
            count, got = play(f, kind, fault, 1)
            report("event" if fault else "control", f"f = {f}, {count} equations, {word if fault else 'true challenge' + ', 49 places tried' * (kind == 'sign')}", got)
