"""Three of four lasting ML-KEM seeds, read beside a record, give the key if batches leave the fourth holder out (security/randomness-seeds.md).

Run: python3 randomness-seeds-fewer-keys.py   (about a minute)
The seeds of both ends open a pair key. If they open all pair keys of a panel, each message of a product shows without its pad.
Models: the set-up, inputs and kept places on bits (Algorithm 2 of specs/seed-engine.md, one slot), and the additions that make a
nonce at f = 1 in Yedoma (Algorithm 2 of specs/yedoma.md, columns 18 to 22 and 0 to 12) and in Nunatak on cores (Algorithm 2 of
specs/nunatak-cores.md, the 18 columns below the top). Nobody is corrupt in the recorded runs. ML-KEM, hashes and streams are
ideal, and all other places of a batch are left out. In Yedoma the reader takes signatures that the stock verifier accepts, and
in Nunatak on cores the sums of the step that opens the nonce, on uniform challenges. It also takes t, which all holders know, and
in Yedoma the three top digits that a batch opens. The dealer changes from batch to batch.
Control: the same seeds on batches in which the holder with the unread seed prepares. Then two unknown pads leave only the sum
of the three messages, which is the reply, so all values fit.
"""
from itertools import combinations

from numba import njit

from _mldsa65 import *
from _seed_setup import *


def bare(n, f, read, panel):
    """Sums of the messages of one kept bit that no unknown piece of its mask enters, among the senders whose points hold unknown pieces."""
    shut = [U for U in combinations(range(n), f) for maker, _, held in [makers(n, U)] if maker not in read or len(set(held) & set(read)) < 2]
    basis = []
    for U in shut:
        v = sum((MUL[weight(panel, j), phi(U, j)] & 1) << i for i, j in enumerate(panel))
        v = reduce(lambda v, b: min(v, v ^ b), basis, int(v))
        basis += [v] * (v > 0)
    return sum(any(j not in U for U in shut) for j in panel) - len(basis)


print("1. 2f + 1 of N holders prepare. Equations on each kept bit of one slot, by the number of seeds that are read, at the best sets")
for n, f in ((4, 1), (5, 1), (6, 2), (7, 2), (8, 3), (10, 3)):
    most = {k: max(bare(n, f, read, panel) for read in combinations(range(n), k) for panel in combinations(read, 2 * f + 1)) for k in range(2 * f + 1, n)}
    print(f"   N = {n}, f = {f}: " + ", ".join(f"{k} seeds {v}" for k, v in most.items()))


# Four holders, f = 1. A column names its digit, the place whose carry comes in (or -1), and whether that carry is complemented.
COLUMNS = {"cores": [(i, i - 1, 0) for i in range(18)],
           "yedoma": [(18 + i, i - 1, 0) for i in range(5)] + [(0, 4, 1)] + [(i, 4 + i, 0) for i in range(1, 13)]}
SETS = [(u,) for u in range(4)]
without = lambda j: [U for U in SETS if j not in U]
word = lambda form, x: np.minimum(x + x // 1023, 2**23 - 1) >> 5 if form == "cores" else x
full_adder = lambda x, y, z: MUL[x ^ z, y ^ z] ^ z
pad = lambda pairs, panel, j, g, n: add([bits(pair(pairs, j, l), ("pad", g), n) for l in panel if l != j])


def residues(seeds, name, leader, n):
    """The residue of the set of the leader, and that of the leader. None where a seed is missing."""
    piece = {U: draw(k, (name, "source"), n, Q) for U, k in seeds.items()}
    return piece.get((leader,)), sum(piece[U] for U in without(leader)) % Q if set(without(leader)) <= set(piece) else None


def batch(form, pairs, seeds, name, panel, leader, n):
    """The honest run. Each preparer reads its own seeds and pair keys. It gives the messages."""
    of_set, dealt = (word(form, x) for x in residues(seeds, name, leader, n))
    point = lambda j, label, family: add([bits(seeds[U], (name, label), n) * phi(U, j) for U in family if j not in U])
    inputs, kept, carry, g = {}, [], [], name
    for digit, z, flip in COLUMNS[form]:
        e = inputs[digit] = (dealt >> digit & 1).astype(np.uint8) ^ add([bits(seeds[U], (name, "input", digit), n) for U in without(leader)])
        mask, sent = {j: point(j, len(kept), SETS) for j in panel}, {}
        for j in panel:
            x = (of_set >> digit & 1).astype(np.uint8) * phi((leader,), j)
            y = e ^ add([bits(seeds[U], (name, "input", digit), n) * phi(U, j) for U in without(leader) if j not in U])
            sent[j] = MUL[weight(panel, j), full_adder(x, y, carry[z][j] ^ flip if z >= 0 else 0) ^ mask[j]] & 1 ^ pad(pairs, panel, j, g, n)
        reply = add(sent.values())
        kept.append(sent)
        carry.append({j: mask[j] ^ reply for j in panel})
        g = H(g, reply.tobytes())
    return inputs, kept


def tables(form, pairs, seeds, name, panel, leader, n, inputs, kept):
    """The reader. For each place and lane, bit 4x + 2y + z is set if these values of the three wires fit the messages."""
    (lost,) = set(SETS) - set(seeds)

    def wire(e, label, family):  # the value of a wire fixes its one unknown piece
        have = [(U, bits(seeds[U], label, n)) for U in family if U != lost]
        total, part = add([e] + [b for _, b in have]), {j: add([e] + [b * phi(U, j) for U, b in have]) for j in panel}
        return lambda j, v: part[j] ^ (total ^ v) * phi(lost, j) * (lost in family)
    opened = all(p in pairs for p in combinations(panel, 2))
    out, carry, g = np.zeros((len(kept), n), np.uint8), [], name
    for k, ((digit, z, flip), sent) in enumerate(zip(COLUMNS[form], kept)):
        reply = add(sent.values())
        y, new = wire(inputs[digit], (name, "input", digit), without(leader)), wire(reply, (name, k), SETS)
        seen = [sent[j] ^ pad(pairs, panel, j, g, n) for j in panel] if opened else [reply]
        for v in range(8):
            a, b, c = v >> 2, v >> 1 & 1, v & 1
            form_at = lambda j: full_adder(a * phi((leader,), j), y(j, b), carry[z](j, c ^ flip) ^ flip if z >= 0 else 0)
            due = [MUL[weight(panel, j), form_at(j) ^ new(j, int(a + b + c > 1)) ^ reply] & 1 for j in panel]
            out[k] |= np.logical_and.reduce([s == t for s, t in zip(seen, due if opened else [add(due)])]).astype(np.uint8) << v
        carry.append(new)
        g = H(g, reply.tobytes())
    return out


@njit
def alive(table, columns, total, step, known, lost_is_set, cores):
    """Which values of a coefficient of c s1 in [-196, 196] fit. The two residues sum to total - step * value."""
    out, carry = np.zeros((len(total), 393), np.bool_), np.zeros(len(columns), np.int64)
    for l in range(len(total)):
        for d in range(393):
            u = (total[l] - step * (d - 196) - known[l]) % 8380417
            x, y = (u, known[l]) if lost_is_set else (known[l], u)
            if cores:
                x, y = min(x + x // 1023, 2**23 - 1) >> 5, min(y + y // 1023, 2**23 - 1) >> 5
            out[l, d] = True
            for k in range(len(columns)):
                a, b = x >> columns[k, 0] & 1, y >> columns[k, 0] & 1
                c = carry[columns[k, 1]] ^ columns[k, 2] if columns[k, 1] >= 0 else 0
                if not table[k, l] >> (4 * a + 2 * b + c) & 1:
                    out[l, d] = False
                    break
                carry[k] = (a + b + c) >> 1
    return out


def least_squares(A, t, challenges, fits):
    """Weighs the values that fit by the last estimate, and solves again. It stops when t - A s1 is short."""
    times = lambda p: np.array([np.concatenate([-p[N - j:], p[:N - j]]) for j in range(N)]).T.astype(float)
    C, d, s, v = [times(c) for c in challenges], np.arange(-196., 197.), np.zeros((L, N)), 20 / 3
    for _ in range(5):
        tau, v = TAU * v + 0.05, 0
        for i in range(L):
            gram, right = np.eye(N) * 3 / 20, np.zeros(N)
            for c, fit in zip(C, fits):
                mu = c @ s[i]
                w = np.where(fit[i], -(d - mu[:, None])**2 / (2 * tau), -np.inf)
                w = np.exp(w - w.max(1, keepdims=True))
                m = w @ d / w.sum(1)
                p = np.maximum(w @ d**2 / w.sum(1) - m * m, 0.05)
                gain = np.maximum(1 / p - 1 / tau, 0)
                gram, right = gram + c.T @ (gain[:, None] * c), right + c.T @ np.where(gain > 0, m / p - mu / tau, 0)
            inverse_gram = np.linalg.inv(gram)
            s[i], v = inverse_gram @ right, v + np.trace(inverse_gram) / (L * N)
        guess = np.rint(s).astype(np.int64)
        if np.abs(centre(t - apply(A, guess))).max() <= ETA:
            return guess


def play(form, unread, count, absent, store=False):
    """The seed of holder 'unread' stays secret, and holder 'absent' does not prepare."""
    rng = np.random.default_rng([unread, absent, store])
    key = Key(rng)
    d, pairs, seeds, sent = set_up(4, SETS, rng)
    panel, record, turn = [j for j in range(4) if j != absent], [], 0
    while len(record) < count:
        turn, name, n = turn + 1, rng.bytes(32), 1280 if form == "cores" else 1502
        leader = panel[turn % 3]
        s = sum(residues(seeds, name, leader, n))
        if form == "cores":
            c = sample_in_ball(rng.bytes(48))
            shown = c, (s + 8 * zmul(c, key.s1).ravel()) % Q
        else:
            V = (s % 2**23 + 8193 + (s >> 23) * 8191) % 2**23  # its top three digits open, and lines with a top other than 0 fill the nonce
            message, at = b"approved %d" % turn, np.flatnonzero(V >> 20)[:1280]
            sig = len(at) == 1280 and stock_attempt(key, message_hash(key.pk, message), (V[at] % 2**20 - GAMMA1 + 1).reshape(L, N))
            if not sig:
                continue
            assert verify(key.pk, message, sig)
            shown = V >> 20, sig
        record.append((name, leader, n, batch(form, pairs, seeds, name, panel, leader, n), shown))

    # From here on: the record, the group (rho and t) and what is read.
    read = {j: d[j] for j in range(4) if j != unread}
    if store:  # the store of the member of the set whose seed the unread holder makes, and the seeds of the two others
        (u,) = next(U for U in SETS if makers(4, U)[0] == unread)
        del read[u]
    mine, known = rebuild(4, SETS, read, sent)
    if store:
        mine, known = mine | {p: k for p, k in pairs.items() if u in p}, known | {U: seeds[U] for U in without(u)}
    challenges, fits = [], []
    for name, leader, n, messages, shown in record:
        if form == "cores":
            (c, total), at, step = shown, np.arange(n), 8
        else:
            (h, sig), step = shown, 1
            ct, z, _ = sig_decode(sig)
            c, at = sample_in_ball(ct), np.flatnonzero(h)[:1280]
            total = (2**20 * h[at] + z.ravel() + GAMMA1 - 1 - 8193) % Q
        of_set, dealt = residues(known, name, leader, n)
        table = np.ascontiguousarray(tables(form, mine, known, name, panel, leader, n, *messages)[:, at])
        fits.append(alive(table, np.array(COLUMNS[form]), total, step, (dealt if of_set is None else of_set)[at], of_set is None, form == "cores").reshape(L, N, 393))
        challenges.append(c)
    s1 = least_squares(key.A, key.t, challenges, fits)
    return np.exp2(np.log2(np.sum(fits, -1)).mean()), s1 is not None and bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)


print("2. Four holders, f = 1, three prepare. In brackets the values of 393 that fit at a coefficient of c s1 (geometric mean)")
for form, text, count in (("yedoma", "Yedoma, 3 of 4, %d signatures", 6), ("cores", "Nunatak on cores, 2 of 4, %d openings", 10)):
    for unread in range(4):
        left, got = play(form, unread, count, unread)
        report("event", f"{text % count}, all seeds but that of absent holder {unread} ({left:.0f}): key and forgery", got)
    for unread in range(4):
        left, got = play(form, unread, count, unread, True)
        report("event", f"{text % count}, one store and two seeds, with holder {unread}, who makes the missing seed, absent ({left:.0f}): key and forgery", got)
    for unread in range(4):
        left, got = play(form, unread, count, (unread + 1) % 4)
        report("control", f"{text % count}, all seeds but that of holder {unread}, who prepares ({left:.0f})", got)
