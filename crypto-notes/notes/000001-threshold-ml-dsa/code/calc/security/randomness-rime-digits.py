#!/usr/bin/env python3
"""Stamped one-round Rime: a token answers twice, after a search for two contents whose digits agree in part.
Run: python3 randomness-rime-digits.py      (about five minutes on four cores)

Party 1 is honest and runs the reference in suite 10 at 2 of 3, beside the corrupt party 2 and a corrupt coordinator. The
dropped rule is that no state is copied: the state after Bind serves two requests of Sign. Core and free part cancel, so
the difference of two answers on attempt j is (c - c') s + sum over a of (d_a - d'_a) p_a over the integers, for the
first part s of the hidden piece. Three searches remove the columns p_a in part.
 Root: if all m digits of one attempt agree at one root of X^256 + 1 modulo 7,681, then s shows at this root.
 Rank: the same follows if, at one root, the differences of the digits of J attempts are linearly dependent. Here J = 2.
 Parity: modulo 2, X^256 + 1 is a power of X + 1, which divides c - c'. If all digits of one attempt agree modulo
    (X + 1)^2, the parity of each polynomial of s shows. Mixed parity takes sums of up to J attempts with weights 1, X
    and 1 + X. Here J = 2.
Real: ring, widths, digits, tests, masks and steering. Cut: the row keeps only its first m columns, so that a search ends.
With so few columns the other attempts would give s with no search, and the plays leave them unused. The last part
scales the counts to the printed rows, with their measured trials for a content."""
import copy
from itertools import combinations
from multiprocessing import Pool

from _rime_sums import *

KEY, S, PRIME = born(10, 2, 3, "digits"), (1, 2), 7681
PSI = next(x for x in range(2, PRIME) if pow(x, 256, PRIME) == PRIME - 1)
ROOTS = np.array([[pow(PSI, (2 * r + 1) * i, PRIME) for r in range(256)] for i in range(256)], np.int64)


def at_roots(x): return (np.reshape(x, (-1, 256)).astype(np.float64) % PRIME @ ROOTS).astype(np.int64) % PRIME
def low_terms(x): return np.stack([np.reshape(x, (-1, 256)).sum(1) % 2, np.reshape(x, (-1, 256))[:, 1::2].sum(1) % 2], 1)  # x modulo 2 and (X + 1)^2


def with_columns(m):
    g = copy.copy(KEY.g)
    g.P = replace(g.P, bases=g.P.bases[:m])
    shares = {i: copy.copy(KEY.shares[i]) for i in S}
    for a in shares.values():
        a.g = g
    return g, shares


def contents(g, digest):
    """Messages whose content passes at the counter 0, with the digits."""
    tr = shake(g.pk, 64) + bytes([0, 66]) + digest + le(0, 2)
    name = hashlib.shake_256(core.suite_head(g.P.suite, b"content").ljust(64, b"\0") + le(64, 8) + digest + le(67, 8))
    for number in range(2**40):
        message, h = b"approved %d" % number, name.copy()
        h.update(shake(tr + message, 64) + bytes(3))
        if h.digest(1) == b"\0" and (c := stamped.content(g, digest, 0, b"", message)).passes:
            yield message, c.u


def turned(x, w): return x * (w & 1) + core.rotate(np.asarray(x), 1).reshape(np.shape(x)) * (w >> 1)  # x times 1, X or 1 + X, for w = 1, 2 or 3


def places(kind, K):
    """Attempts, weights and root of each place at which two contents can agree. Weights that differ by a unit are listed once."""
    if kind == "root":
        return [([j], [1], r) for j in range(K) for r in range(256)]
    return [([j], [1], 0) for j in range(K)] + [(J, w, 0) for J in combinations(range(K), 2) for w in ((1, 1), (1, 2), (1, 3), (3, 1)) if kind == "mixed parity"]


def agreeing(kind, stream, m):
    """Pairs of contents that agree at a place, in the order in which the later one appears: the number of contents so far, both messages and the place."""
    messages, table, where = [], np.zeros(0, np.int64), places(kind, KEY.P.K)

    def numbers(u):
        if kind == "root":
            return np.concatenate([PRIME**np.arange(m) @ at_roots(d) for d in u])
        low = {(j, w): low_terms(turned(np.array(d), w)).flatten() @ 2**np.arange(2 * m) for j, d in enumerate(u) for w in (1, 2, 3)}
        return [np.bitwise_xor.reduce([low[x] for x in zip(J, w)]) for J, w, _ in where]
    while True:
        batch, done, found = [next(stream) for _ in range(max(4, len(messages) // 2))], len(messages), []
        messages += [message for message, _ in batch]
        table = np.concatenate([table.reshape(-1, len(where)), np.array([numbers(u) for _, u in batch])])
        for place in range(len(where)):
            order = np.argsort(table[:, place], kind="stable")
            found += [(order[e + 1], order[e], place) for e in np.flatnonzero(np.diff(table[order, place]) == 0) if order[e + 1] >= done]
        for late, early, place in sorted(found):
            yield late + 1, messages[early], messages[late], *where[place]


def dependent(stream, m):
    """Pairs of contents whose differences on attempts 0 and 1 are dependent at a root: the number of pairs tested so far, both messages and the place."""
    messages, table, tested = [], np.zeros((0, 2, m, 256), np.int64), 0
    for message, u in stream:
        x = at_roots(u[:2]).reshape(1, 2, m, 256)
        d = table - x
        hits = np.all([(d[:, 0, a] * d[:, 1, b] - d[:, 0, b] * d[:, 1, a]) % PRIME == 0 for a, b in combinations(range(m), 2)], 0)
        for early, root in zip(*np.nonzero(hits)):
            yield tested + early + 1, messages[early], message, [0, 1], [int(d[early, 1, 0, root]), -int(d[early, 0, 0, root])], root
        tested, table = tested + len(messages), np.concatenate([table, x])
        messages.append(message)


def play(job):
    kind, how, m, number = job
    (g, shares), name = with_columns(m), f"{kind}/{how}/{m}/{number}"
    P, signer = g.P, stamped.StampedSigner(shares[1])
    hd = signer.offer(fresh(f"{name}/offer", 48))
    reply = signer.commit(hd + fresh(f"{name}/salt") + core.set_code(S), fresh(f"{name}/next", 48))
    own = fresh(f"{name}/seed", 48)
    cms, total = [reply[:64], stamped.committed_seed(g, 2, own)[0]], reply[64:-64]
    seeds = [signer.bind(hd + b"".join(cms) + total), own]
    digest = stamped.batch_digest(g, S, cms, total, [stamped.committed_seed(g, l, x)[1] for l, x in zip(S, seeds)])
    stream = contents(g, digest)
    if how == "no search":
        pairs = ((2, next(stream)[0], next(stream)[0], [0], [1], 0) for _ in range(99))
    else:
        pairs = dependent(stream, m) if kind == "rank" else agreeing(kind, stream, m)
    parity = kind.endswith("parity")
    mix = lambda values: sum(turned(x, w) if parity else x * w for x, w in zip(values, weights))
    for count, first, second, attempts, weights, root in pairs:  # The first pair on which c - c' does not vanish too.
        cs = [stamped.content(g, digest, 0, b"", message) for message in (first, second)]
        picks = [stamped.picks_of(g, total, c) for c in cs]
        if all(pick[j] for pick in picks for j in attempts):
            step = mix([picks[0][j].c - picks[1][j].c for j in attempts])
            if low_terms(step)[0, 1] if parity else at_roots(step)[0, root]:
                break
    kept, answers = copy.copy(signer.states[hd]), []
    known = sum(core.weight(P, 1, S, U) * x[:P.n1] for U, x in shares[2].pieces.items() if 1 not in U) * pow(P.L, -1, q) % q
    for message, c, pick in zip((first, second), cs, picks):
        if answers and how != "no copy":
            signer.states[hd] = copy.copy(kept)
        try:
            z = responses(P, signer.sign(hd + b"".join(seeds) + le(0, 2) + b"\0" + message, yes))
        except Abort:
            return count, 0, 0, 1
        if not all(j in z for j in attempts):
            return count, 0, 0, 0
        lb = core.H(P, b"challenges", [c.ssid, b"".join(p.ctilde if p else bytes(64) for p in pick)])
        answers.append(mix([core.centred(unmasked({2: shares[2]}, 1, S, lb, j, z[j]) - core.times(pick[j].c, known)) for j in attempts]))
    gap, hidden = answers[0] - answers[1], shares[1].pieces[2,][:P.n1]
    if parity:
        return count, 1, (low_terms(gap)[:, 1] == low_terms(hidden)[:, 0]).all(), 0
    return count, 1, (at_roots(gap)[:, root] * pow(int(at_roots(step)[0, root]), -1, PRIME) % PRIME == at_roots(hidden)[:, root]).all(), 0


def mixes(K, J): return sum(comb(K, i) * (3**i - 1) // 2 for i in range(1, J + 1))


def rule(kind, m, K, J=2):
    """log2 of the mean count. For a chance x that two contents agree at some place, the first pair comes after the root of
    pi / (2 x) contents. Differences on J attempts are dependent at one of 256 roots in one pair of 7681^(m - J + 1) / 256."""
    if kind == "rank":
        return (m - J + 1) * log2(PRIME) - 8
    return (log2(pi / 2) + (m * log2(PRIME) - log2(256 * K) if kind == "root" else 2 * m + 1 - log2(mixes(K, 1 if kind == "parity" else J)))) / 2


if __name__ == "__main__":
    rows = [(10, T, N) for T in range(2, 5) for N in range(T, 6)]
    with Pool(4) as pool:
        print("search | play | m | plays | mean count up to the pair (contents, and pairs for rank), and the rule | answered twice | all seven values right | refused")
        for kind, how, m, plays in [("root", "copy", 2, 24), ("root", "copy", 3, 4), ("root", "no search", 2, 8), ("root", "no copy", 2, 4), ("rank", "copy", 2, 24), ("rank", "copy", 3, 16),
                                    ("parity", "copy", 7, 20), ("parity", "copy", 10, 16), ("mixed parity", "copy", 8, 16), ("mixed parity", "copy", 11, 16),
                                    ("parity", "no search", 7, 16), ("parity", "no copy", 7, 4)]:
            count, twice, right, refused = map(sum, zip(*pool.map(play, [(kind, how, m, number) for number in range(plays)], 1)))
            print(f"{kind} | {how if how == 'copy' else 'control, ' + how} | {m} | {plays} | 2^{log2(count / plays):.1f},",
                  f"{'none' if how == 'no search' else f'2^{rule(kind, m, KEY.P.K):.1f}'} | {twice} | {right} | {refused}")
            assert right == twice > 0 and abs(log2(count / plays) - rule(kind, m, KEY.P.K)) < 0.8 if how == "copy" else right <= (kind == "parity")
        narrow = dict(zip(rows, pool.map(narrow_rate, rows, 1)))
    print("\nThe printed rows, as log2 of the cost of one gain. A trial is two calls of SHAKE256. Each cost holds the accept tests, two for each attempt that is used, since a refusal spends the token.")
    print("Rank takes J = K, and counts tests of one pair at one root. It is played at J = 2 alone. Mixed parity takes J = 2. Trials for a content come from 96 draws, within about 0.15.")
    print("T of N | m | K | trials for a content | root: trials; entries | rank: trials; tests | parity: trials; less m | mixed parity: trials; less m; entries")
    for row in rows:
        P = suites.params(suites.suite_of(10), *row[1:])
        m, K, entry, accept = len(P.bases), P.K, log2(256 / narrow[row]), -2 * log2(rate(P))
        root, parity, rank = (rule(kind, m, K, K) for kind in ("root", "parity", "rank"))
        mixed = rule("mixed parity", m, K) + 2 * accept
        print(f"{P.T} of {P.N} | {m} | {K} | {entry:.1f} | {entry + root + accept:.1f}; {root + log2(256 * K) + accept:.1f} | {entry + (rank + 1) / 2 + K * accept:.1f}; {rank + 8 + K * accept:.1f} |",
              f"{entry + parity + accept:.1f}; {entry + parity + accept - m:.1f} | {entry + mixed:.1f}; {entry + mixed - m:.1f}; {mixed + log2(mixes(K, 2)):.1f}")
