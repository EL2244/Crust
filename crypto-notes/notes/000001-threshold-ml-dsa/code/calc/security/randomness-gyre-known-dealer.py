"""Gyre: one known dealer beside f corrupt ones fixes all secret bits of the nonce.

Run: python3 randomness-gyre-known-dealer.py
Models: a variant of Gyre with dealing keys drawn raw, so that a dealer's values are a stream on its draw alone. The
attacker holds f dealers, knows the draw of one honest dealer, and sees the opened squares and psi of one attempt,
passed or not. Each row gives one equation mod q in its signs. Sharing, products and links are ideal.
Mend: the stream also reads the dealer's lasting seed (rule 1 of security/randomness-gyre-chain.md). The attacker lacks
that seed, so it knows the values of f dealers alone.
"""
from _gyre_model import *


def dealing(seed, draw, k, rows):
    """The values of dealer k, as draws below q from SHAKE256."""
    b = np.frombuffer(shake256(seed + draw + bytes([k]), 3 * (rows + rows // 200 + 20)), dtype=np.uint8).astype(np.int64)
    v = b[0::3] | b[1::3] << 8 | (b[2::3] & 127) << 16
    return v[v < Q][:rows]


def play(f, dealers, hedged, seed):
    rng = np.random.default_rng(seed)
    key, parties, outputs = Key(rng), list(range(1, dealers + 1)), dealers - f
    rows = -(-BITS // outputs)
    lasting, draw = ({k: rng.bytes(64) for k in parties} for _ in range(2))
    dealt = {k: dealing(lasting[k] if hedged else b"", draw[k], k, rows) for k in parties}
    a = extract(dealt, parties, outputs)
    r = root(a * a % Q)
    c, psi, _, _ = Attempt(key, rng, nonce_from_bits((a == r).astype(np.int64))).run(b"approved")

    known = parties[:f + 1]
    seen = {k: dealt[k] for k in known[:f]} | {f + 1: dealing(b"", draw[f + 1], f + 1, rows)}
    P = [1]  # the polynomial that vanishes at the unknown dealers
    for k in parties[f + 1:]:
        P = [(x - k * y) % Q for x, y in zip([0] + P, P + [0])]
    target = sum(sum(P[g] * pow(k, g, Q) for g in range(outputs)) % Q * seen[k] % Q for k in known) % Q
    terms, signs = r.reshape(rows, outputs) * np.array(P) % Q, all_signs(outputs)
    guess, several = np.zeros((rows, outputs), dtype=np.int64), {}
    for row in range(rows):
        hits = np.flatnonzero((signs @ terms[row] - target[row]) % Q == 0)
        if len(hits):
            guess[row] = signs[hits[0]] == 1
        if len(hits) > 1:
            several[row] = hits
    for pick in itertools.islice(itertools.product(*several.values()), 256):
        for row, hit in zip(several, pick):
            guess[row] = signs[hit] == 1
        if key_from_nonce(key, nonce_from_bits(guess.reshape(-1)), psi, c, rng):
            return True
    return False


for f, dealers in [(1, 3), (1, 4), (8, 17)]:
    for seed in (1, 2):
        report("event", f"f = {f}, {dealers} dealers, one known source, seed {seed}", play(f, dealers, False, seed))
        report("mend", f"f = {f}, {dealers} dealers, hedged dealing, seed {seed}", play(f, dealers, True, seed))
