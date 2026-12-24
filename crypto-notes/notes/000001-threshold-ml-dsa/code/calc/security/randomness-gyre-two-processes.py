"""Gyre: two processes of one party under one process id show all secret bits of the nonce.

Run: python3 randomness-gyre-two-processes.py
Models: a form of Gyre on a log without the test that a process's own dealing is the one that counts
(rule D13 of specs/gyre-async.md). Both processes of party i deal, one dealing counts, and the second process multiplies
with points of its own dealing. In the second run of the squaring step, which any corrupt party can force, each
process sends party k the sum over g of k^g v_g for each column of f + 1 products (M1). The attacker holds f parties
with their points, and sees both sums, the opened squares and psi. Links and proofs are ideal. So are the masks, which
both processes share. This takes a list of more than T members, so that the second dealing of i can be left out.
Mend: a process whose dealing does not count stays silent. The attacker then has one message and its repeat, whose
difference is 0 and fits each choice of signs.
"""
from _gyre_model import *


def play(f, dealers, i, mended, seed):
    rng = np.random.default_rng(seed)
    key, parties, outputs = Key(rng), list(range(1, dealers + 1)), dealers - f
    corrupt = [k for k in parties if k != i][-f:]
    rows = -(-BITS // outputs)
    rows += -rows % (f + 1)
    places = [0, i] + corrupt

    def deal():
        co = rng.integers(0, Q, (f + 1, rows))
        return {x: sum(pow(x, d, Q) * co[d] % Q for d in range(f + 1)) % Q for x in places}

    dealt = {k: deal() for k in parties}
    other = deal()
    point = {x: extract({k: dealt[k][x] for k in parties}, parties, outputs) for x in places}
    a = point[0]
    r = root(a * a % Q)
    c, psi, _, _ = Attempt(key, rng, nonce_from_bits((a == r).astype(np.int64))).run(b"approved")
    columns = len(a) // (f + 1)
    masks = rng.integers(0, Q, (columns, f + 1))
    masks[:, 0] = 0
    V = np.array([[pow(k, g, Q) for g in range(f + 1)] for k in corrupt])

    def sent(own):
        """What a process of i that made the dealing own sends to the corrupt parties."""
        if mended and own is not dealt[i]:
            return None
        p = extract({k: (own if k == i else dealt[k])[i] for k in parties}, parties, outputs)
        return ((p * p % Q).reshape(columns, f + 1) + masks) % Q @ V.T % Q

    first, second = sent(dealt[i]), sent(other)
    difference = ((first if second is None else second) - first) % Q

    # The point of a at i is base + w0 (+-r), and the second process holds it plus i^g delta, one delta a row.
    w = lagrange([0] + corrupt, i)
    base = sum(w[j + 1] * point[x] % Q for j, x in enumerate(corrupt)) % Q
    signs, guess, delta = all_signs(f + 1), np.zeros(len(a), dtype=np.int64), {}
    todo, last = list(range(columns)), None
    while todo and todo != last:  # a column with two new rows, or one value of a new row, waits for a later pass
        last, current, todo = todo, todo, []
        for u in current:
            at = np.arange(u * (f + 1), (u + 1) * (f + 1))
            row, scale = at // outputs, np.array([pow(i, int(g), Q) for g in at % outputs])
            new = [x for x in sorted(set(row)) if x not in delta]
            if len(new) > 1 or (new and (row == new[0]).sum() < 2):
                todo.append(u)
                continue
            cand = (base[at] + w[0] * (signs * r[at] % Q)) % Q
            old, fresh = np.array([delta.get(x, 0) for x in row]) * scale % Q, np.isin(row, new) * scale % Q
            c0 = ((2 * cand * old + old * old) % Q @ V.T - difference[u]) % Q
            c1 = ((2 * cand * fresh % Q + 2 * old * fresh) % Q @ V.T) % Q
            c2 = (fresh * fresh % Q @ V.T) % Q
            if new:  # c0 + c1 d + c2 d^2 = 0 for each corrupt party: remove d^2, solve for d, test all
                d = (c0[:, 1] * c2[0] - c0[:, 0] * c2[1]) % Q * inverse(c1[:, 0] * c2[1] - c1[:, 1] * c2[0]) % Q
                hits = np.flatnonzero(((c0 + c1 * d[:, None] % Q + c2 * (d * d % Q)[:, None]) % Q == 0).all(1))
                delta[new[0]] = int(d[hits[0]]) if len(hits) else 0
            else:
                hits = np.flatnonzero((c0 == 0).all(1))
            if len(hits):
                guess[at] = signs[hits[0]] == 1
    return key_from_nonce(key, nonce_from_bits(guess), psi, c, rng)


for f, dealers, i in [(2, 5, 1), (2, 7, 3), (8, 17, 1), (8, 21, 9), (8, 25, 5)]:
    report("event", f"f = {f}, {dealers} dealers, party {i} doubled", play(f, dealers, i, False, 1))
    report("mend", f"f = {f}, {dealers} dealers, the second process stays silent", play(f, dealers, i, True, 1))
