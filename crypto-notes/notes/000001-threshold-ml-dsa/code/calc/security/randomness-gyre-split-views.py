"""Gyre through a coordinator: two views of one batch give the key, with no bad source, once a list may hold T + f + 1 members.

Run: python3 randomness-gyre-split-views.py
Real: members hold Shamir shares and take the steps of specs/gyre.md on messages. These are the test of the list (B.2),
parts under pads in groups of 2f + 1 (B.3, B.10), rounds 1 to 3 of A.5 for 1,300 slots, echoes of T tags (B.4, B.6) and
shares of psi (A.7). SHAKE256 stands for cSHAKE256.
Ideal: the dealing (a uniform tape, pad keys and tag keys), the check of B.4, which passes exactly on true openings, and
the rest of the circuit, which gives the challenge (_gyre_model.py).
The move: the coordinator holds f members, who play on both sides. It gives T - f honest members the true squares, and
they lock and release psi. It gives the other honest members false squares. Both views open alpha (296 + S) - l1 and
alpha (941781 + S') - l2 under the same masks, and the true view opens the product of both. These fix the bits of a slot.
Controls, under all rules: the list of T + f + 1 is refused. A list of T + f leaves one view a member short. Either the
false view lacks one for a group, and the member that fills it pads on another V, or the true view lacks one for its
echo (at T = 2f + 1 already for a group), and psi stays shut. Two more events keep the cap and show that these controls
can fail. One drops V from the pads, which then read the batch and the round. The other lowers the echo to T - 1 tags.
"""
import copy

from _gyre_model import *

SLOTS, HALF = 1300, (Q + 1) // 2
SQUARES = 23 * SLOTS + 3


def H(*parts):
    return shake256(repr(parts).encode(), 64)


def stream(seed, count):
    b = np.frombuffer(shake256(seed, 3 * (count + count // 200 + 20)), dtype=np.uint8).astype(np.int64)
    v = b[0::3] | b[1::3] << 8 | (b[2::3] & 127) << 16
    return v[v < Q][:count]


def group(active, block, f):
    return sorted(active[(block - 1 + k) % len(active)] for k in range(2 * f + 1))


class Member:
    """One process. values holds its points of the tape and of s1. At the point 0 it is the ideal box."""

    def __init__(s, point, T, f, drop, values, pad, tag):
        s.point, s.T, s.f, s.drop, s.pad, s.tag = point, T, f, drop, pad, tag
        s.a, s.alpha, s.l, s1 = np.split(values, [SQUARES, SQUARES + SLOTS, SQUARES + 3 * SLOTS])
        s.s1, s.taken, s.stage = s1.reshape(L, N), [], "new"

    def join(s, M, sid):
        if s.point not in M or len(M) < s.T or len(M) > s.T + s.f and "cap" not in s.drop:
            return False
        s.P, s.sid, s.V, s.stage = M, sid, H("test", sid, M), "rounds"
        return True

    def gates(s):
        """Its points of x y - l for the open round."""
        if len(s.taken) == 0:
            return s.a * s.a % Q
        if len(s.taken) == 1:
            S = s.bits[:, 13:].sum(1)
            both = np.stack([296 + S, 941781 + S + 13 - s.bits[:, :13].sum(1)], 1) % Q
            return ((s.alpha[:, None] * both).reshape(-1) - s.l) % Q
        return s.products[0::2] * s.products[1::2] % Q

    def parts(s, active, views=None):
        """An answer for all blocks. views is passed to cheaters alone, who pad toward each peer on that peer's V."""
        if s.stage != "rounds" or len(s.taken) > 2 or len(active) <= 2 * s.f or not set(active) <= set(s.P):
            return {}
        g, m, out = s.gates(), len(s.P), {}
        for b in range(1, m + 1):
            G, at = group(active, b, s.f), slice((b - 1) * len(g) // m, b * len(g) // m)
            if s.point in G:
                y = lagrange(G, 0)[G.index(s.point)] * g[at] % Q
                for k in set(G) - {s.point}:
                    V = (s.sid, len(s.taken)) if "view" in s.drop else views[k] if views else s.V
                    y = (y + (1 if s.point < k else -1) * stream(s.pad[k] + H("pads", V, G, b), len(y))) % Q
                out[b] = y
        return out

    def take(s, sums):
        if len(s.taken) == 0:
            kept = np.flatnonzero(sums)[:23 * SLOTS]
            if len(kept) < 23 * SLOTS or (power(sums[kept], (Q - 1) // 2) != 1).any():
                s.stage = "void"
                return
            s.bits = ((1 + s.a[kept] * inverse(root(sums[kept]))) % Q * HALF % Q).reshape(SLOTS, 23)
        elif len(s.taken) == 1:
            s.products = (sums + s.l) % Q
        else:
            kept = np.flatnonzero(power(sums, (Q - 1) // 2) == Q - 1)[:L * N]
            if len(kept) < L * N:
                s.stage = "void"
                return
            s.xi = ((s.bits[kept] << np.arange(23)).sum(1) % Q).reshape(L, N)
        s.taken.append(sums)
        if s.point:
            s.V = H("sums", s.V, sums.tobytes())

    def echo(s, kind):
        return {l: H(s.tag[l, s.point], kind, s.sid, s.V) for l in s.P if l != s.point and len(s.taken) == 3}

    def closes(s, kind, tags):
        if 1 + sum(x == H(s.tag[s.point, i], kind, s.sid, s.V) for i, x in tags.items() if i in s.P and i != s.point) < s.T - ("quorum" in s.drop):
            return False
        s.V = H("closed", s.V)
        return True

    def lock(s, tags, check):
        if s.stage == "rounds" and len(s.taken) == 3 and s.closes("ends", tags) and check(s.taken):
            s.stage = "locked"

    def ask(s, message):
        if s.stage != "locked" or message != b"approved":
            return {}
        s.V, s.stage = H("message", s.V, message), "asked"
        return s.echo("use")

    def release(s, tags, c):
        if s.stage != "asked" or not s.closes("use", tags):
            return None
        s.stage = "spent"
        return (s.xi + 8 * mul(c, s.s1)) % Q


def deal(T, f, m, drop, key, rng):
    """The ideal dealing. It gives the members and the ideal check, which gives the box if all openings are true."""
    secret = np.concatenate([rng.integers(0, Q, SQUARES + 3 * SLOTS), key.s1.reshape(-1) % Q])
    co, points = rng.integers(0, Q, (f, len(secret))), range(1, m + 1)
    pad = {(i, k): rng.bytes(32) for i in points for k in points if i < k}
    tag = {(l, i): rng.bytes(32) for l in points for i in points if l != i}
    value = lambda x: (secret + sum(pow(x, d + 1, Q) * co[d] % Q for d in range(f))) % Q
    mine = lambda i: ({k: pad[min(i, k), max(i, k)] for k in points if k != i}, {p: x for p, x in tag.items() if i in p})

    def check(taken):
        box = Member(0, T, f, drop, secret, {}, {})
        for sums in taken:
            if (box.gates() != sums).any():
                return False
            box.take(sums)
        return box

    return {i: Member(i, T, f, drop, value(i), *mine(i)) for i in points}, check


def opened(members, cheaters):
    """The coordinator asks these processes for parts and adds them. None if a part is missing. Each V hashes what it has sent."""
    active, views = sorted(members), {i: x.V for i, x in members.items()}
    got = {i: x.parts(active, views if i in cheaters else None) for i, x in members.items()}
    x = members[active[0]]
    if any(b not in got[i] for b in range(1, len(x.P) + 1) for i in group(active, b, x.f)):
        return None
    return np.concatenate([sum(got[i][b] for i in group(active, b, x.f)) % Q for b in range(1, len(x.P) + 1)])


def candidates(squares, false_root, true, second, X, lam, w0, a0, alpha0):
    """For each slot, the bits that fit both views. A member j of the true view in the second group adds lam alpha_j (S_j - S'_j),
    where its point of a value is w0 times the value plus a part that the cheaters' points give (a0, alpha0)."""
    kept = np.flatnonzero(squares)[:23 * SLOTS]
    r = root(squares[kept])
    step = (inverse(r) - inverse(false_root[kept])) % Q * HALF % Q  # a bit less its false form is a times step
    w, e = (r * step % Q).reshape(SLOTS, 23), (a0[kept] * step % Q).reshape(SLOTS, 23)
    e1, d = e[:, 13:].sum(1) % Q, (true - second) % Q
    e2, hi, lo, found = (e1 - e[:, :13].sum(1)) % Q, all_signs(10), all_signs(13), {}
    for u in range(SLOTS):
        D, have = hi @ w[u, 13:] % Q, lo @ w[u, :13] % Q
        E = lam * ((e1[u] + w0 * D) % Q) % Q
        al = (d[2 * u] + alpha0[u] * E) % Q * inverse(D - w0 * E) % Q
        aj = lam * ((alpha0[u] + w0 * al) % Q) % Q
        want = (D - (d[2 * u + 1] + aj * e2[u]) % Q * inverse(al - aj * w0)) % Q
        order = np.argsort(have)
        at = np.minimum(np.searchsorted(have[order], want), len(have) - 1)
        for h in np.flatnonzero(have[order][at] == want):
            for j in np.flatnonzero(have == want[h]):
                S = int((hi[h] == 1).sum())
                if al[h] * al[h] % Q * ((296 + S) * (941781 + S + 13 - int((lo[j] == 1).sum())) % Q) % Q == X[u]:
                    found.setdefault(u, []).append(np.concatenate([lo[j], hi[h]]) == 1)
    return found


def play(T, f, m, size, drop, seed):
    """size counts the true view with the cheaters. Gives a few words on the run, and whether the key came out."""
    rng = np.random.default_rng(seed)
    key = Key(rng)
    members, check = deal(T, f, m, drop, key, rng)
    order = [int(x) for x in rng.permutation(sorted(members))]
    C, A, B = order[:f], order[f:size], order[size:]
    for i in C:
        members[i].drop = drop | {"cap"}
    joined = [i for i, x in members.items() if x.join(sorted(members), b"sid")]
    if len(joined) < m:
        return f"{m - len(joined)} members refuse the list", False

    squares = opened(members, C)
    false_root = rng.integers(1, Q // 2 + 1, SQUARES)
    true, false = {i: members[i] for i in A + C}, {i: members[i] for i in B} | {i: copy.deepcopy(members[i]) for i in C}
    [x.take(squares) for x in true.values()]
    [x.take(np.where(squares, false_root * false_root % Q, 0)) for x in false.values()]
    fill = A[:2 * f + 1 - len(false)]
    second = opened(false | {j: members[j] for j in fill}, C)
    words = f"{len(A)} and {len(B)} honest members in the views"
    for _ in range(2):  # from here on all members are given the true sums, and all tags are relayed
        sums = opened(true, C)
        if sums is None:
            return words + ", the true view fills no group", False
        [x.take(sums) for x in members.values()]
    relay = lambda tags, l: {i: x[l] for i, x in tags.items() if l in x}
    tags = {i: x.echo("ends") for i, x in members.items()}
    [x.lock(relay(tags, l), check) for l, x in members.items()]
    tags = {i: x.ask(b"approved") for i, x in members.items()}
    box = check(members[C[0]].taken)
    assert (box.xi == nonce_from_bits(box.bits.reshape(-1))).all()  # the tests of round 3 keep the slots below q
    c, whole, _, _ = Attempt(key, rng, box.xi).run(b"approved")
    shares = {l: members[l].release(relay(tags, l), c) for l in A + B}
    shares = {l: y for l, y in shares.items() if y is not None} | {i: (members[i].xi + 8 * mul(c, members[i].s1)) % Q for i in C}
    psi = interpolate(list(shares), list(shares.values()), 0) if len(shares) > f else None
    assert psi is None or (psi == whole).all()

    lam, w0, a0, alpha0 = 0, 0, np.zeros(SQUARES, dtype=np.int64), np.zeros(SLOTS, dtype=np.int64)
    for j in fill:
        G, w = sorted(list(false) + fill), lagrange([0] + C, j)
        lam, w0 = lagrange(G, 0)[G.index(j)], w[0]
        a0, alpha0 = (sum(y * getattr(members[i], name) % Q for y, i in zip(w[1:], C)) % Q for name in ("a", "alpha"))
    _, products, X = members[C[0]].taken
    found = candidates(squares, false_root, products, second, X, lam, w0, a0, alpha0)
    words += f", {len(found)} of {SLOTS} slots solved, {len(shares) - f} honest shares of psi"
    if psi is None:
        return words, False
    guess, several = np.zeros((SLOTS, 23), dtype=np.int64), {u: v for u, v in found.items() if len(v) > 1}
    for u, v in found.items():
        guess[u] = v[0]
    for pick in itertools.islice(itertools.product(*several.values()), 256):
        for u, v in zip(several, pick):
            guess[u] = v
        if key_from_nonce(key, nonce_from_bits(guess.reshape(-1)), psi, c, rng):
            return words, True
    return words, False


for T, f in [(3, 1), (4, 1), (5, 2), (17, 7)]:
    for kind, m, size, drop, rules in [("event", T + f + 1, T, {"cap"}, "no cap"), ("control", T + f + 1, T, set(), "all rules"),
                                       ("control", T + f, T, set(), "all rules"), ("control", T + f, T - 1, set(), "all rules"),
                                       ("event", T + f, T, {"view"}, "no V in pads")] + [
                                       ("event", T + f, T - 1, {"quorum"}, "echo on T - 1 tags")] * (T > 2 * f + 1):
        words, got = play(T, f, m, size, drop, 1)
        report(kind, f"T = {T}, f = {f}, {m} listed, {rules}: {words}", got)
