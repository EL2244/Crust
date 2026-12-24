"""One message under an honest two-thirds: a false share looks like a rejection, and f + 1 shares give the key (proofs/product-form-test.md, section 5).

Run: python3 attacks-token-false-share.py   (about two minutes)

Steps. N = 3f + 1 parties hold Shamir shares at degree f of the key, and for each token of the nonce y, of a uniform vector M and of a table
of Poisson counts: one for each position j and each value of c_j, with rate |phi_j| + c_j phi_j, and one that tops the offsets up to a public total.
A request lists exactly 2f + 1 signers. The challenge selects one count for each position, and F is their sum. Each signer sends its share of
y + c s1 plus the product of its shares of F and M, times its Lagrange weight at degree 2f, under pairwise masks keyed on the request.
The messages add up to z + F M: a response if F = 0, and a uniform vector otherwise.

The move keeps these rules. A corrupt signer adds a uniform vector to its message. The sum is then uniform, as after a rejection, and the masks
hide who sent what. So only sets with no such signer sign, and a failed set names nobody. Part 1 reads only the sum of the messages. Part 2 lists
all cases over a small field, on the same function for a message: the view of the coordinator beside one honest signer has the same distribution
after a rejection and after a false share of either other signer. Control for part 2: with no masks these views differ.

Real: ring, hashes, sharing, hints and the verifier of ML-DSA-87, at 67 of 100 with a ternary key. Ideal: a dealer makes key, tokens and the keys of
masks, and a seeded generator stands for their PRF. The token has no columns and the test has no terms in c c*, since the move does not touch them.
What the test hides is not measured here.
"""
import itertools
import math
import sys
from collections import Counter
from fractions import Fraction

from _integer_ring import coefficients, values
from _mldsa65 import lagrange
from _tokens import *

PARTIES, F, WIDTHS, TOTAL = 100, 33, (100000, 12000), 0.9
POWERS = np.array([[pow(i, d, Q) for d in range(F + 1)] for i in range(1, PARTIES + 1)])


def share(secret, rng):
    secret = np.asarray(secret).reshape(-1) % Q
    return POWERS @ np.vstack([secret, rng.integers(0, Q, (F, len(secret)))]) % Q


def message(weight, z, count, M, pads, p):
    """A signer's message from its shares and its signed pads."""
    return ((z + count * M) % p * weight + sum(pads)) % p


class Signer:
    def __init__(p, key, i, s1, pair_keys):
        p.key, p.i, p.s1, p.pair_keys, p.tokens = key, i, s1, pair_keys, {}

    def answer(p, request):
        request = wire(request)
        signers = request["signers"]
        if len(set(signers)) != 2 * F + 1 or len(signers) != 2 * F + 1 or p.i not in signers or digest(request["w"]) not in p.tokens:
            raise Refused
        y, M, counts = p.tokens.pop(digest(request["w"]))
        c = p.key.f.challenge(message_hash(p.key.pk, request["message"]), high(request["w"]))[1]
        count = (counts[:-1].reshape(N, 3)[np.arange(N), c + 1].sum() + counts[-1]) % Q
        weight = lagrange([j + 1 for j in signers], 0)[signers.index(p.i)]
        name = stream(16, request["message"], signers, digest(request["w"]))
        pad = lambda j: np.random.default_rng(list(stream(16, p.pair_keys[j], name))).integers(0, Q, y.shape) * (1 if p.i < j else -1)
        return message(weight, y + mul(c, p.s1), count, M, (pad(j) for j in signers if j != p.i), Q)


def deal_token(key, s, parties, rng):
    y = gauss(rng, key, WIDTHS)
    w2 = np.array([WIDTHS[0]] * key.f.l + [WIDTHS[1]] * key.f.k)[:, None]**2.0
    phi = (coefficients(values(y) * np.conj(values(s))) / w2).sum(0)
    counts = np.append(rng.poisson(np.abs(phi)[:, None] + phi[:, None] * np.array([-1, 0, 1])), rng.poisson(max(0, TOTAL - np.abs(phi).sum())))
    w, l = key.f.image(key.A, y), key.f.l
    for p, a, b, c in zip(parties, share(y[:l], rng), share(rng.integers(0, Q, l * N), rng), share(counts, rng)):
        p.tokens[digest(w)] = wire((a.reshape(l, N), b.reshape(l, N), c))
    return w


def sessions(key, s, parties, cheaters, pick, runs, rng):
    """Sessions that sign, and for those that do not, the share of coefficients of the sum below gamma_1."""
    signed, short = 0, []
    for n in range(runs):
        request = dict(message=b"approved %d" % n, w=deal_token(key, s, parties, rng), signers=pick())
        z = sum(parties[i].answer(request) + (rng.integers(0, Q, (key.f.l, N)) if i in cheaters else 0) for i in request["signers"])
        z = centre(z)
        sig = key.f.finish(key, message_hash(key.pk, request["message"]), high(request["w"]), z)
        signed += bool(sig and key.verify(request["message"], sig))
        short.append((np.abs(z) < GAMMA1).mean())
        for p in parties:
            p.tokens.clear()
    return signed, [x for x in short if x < 1]


def views(p, count, cheater, masked):
    """The distribution of what the coordinator and signer 1 see, over F_p with f = 1 and one coefficient. Signers 1 to 3, and z = 2."""
    seen, xs = Counter(), (1, 2, 3)
    weights = lagrange(xs, 0, p)
    for a, b, M, d, u in itertools.product(range(p), repeat=5):
        z, f, m, lie = (lambda x: 2 + a * x), (lambda x: count + b * x), (lambda x: M + d * x), (lambda x: u * (x == cheater))
        for m12, m13, m23 in itertools.product(range(p if masked else 1), repeat=3):
            pads = {1: (m12, m13), 2: (-m12, m23), 3: (-m13, -m23)}
            seen[z(1) % p, f(1) % p, m(1) % p, m12, m13, tuple((message(w, z(x), f(x), m(x), pads[x], p) + lie(x)) % p for x, w in zip(xs, weights))] += 1
    return seen


def distance(a, b):
    assert a.total() == b.total()
    return Fraction(sum(abs(a[k] - b[k]) for k in a.keys() | b.keys()), 2 * a.total())


good = True


def line(text, holds):
    global good
    good &= bool(holds)
    print("ok  " if holds else "FAIL", text, flush=True)


rng, f = np.random.default_rng(0), Format(87)
s = rng.integers(-1, 2, (f.l + f.k, N))
key, shares = PublicKey.of(f, rng.bytes(32), s), share(s[:f.l], rng).reshape(PARTIES, f.l, N)
pair = {(i, j): rng.bytes(16) for i in range(PARTIES) for j in range(i)}
parties = [Signer(key, i, wire(shares[i]), {j: pair[max(i, j), min(i, j)] for j in range(PARTIES) if j != i}) for i in range(PARTIES)]
among = lambda first, n: sorted(int(i) for i in first + rng.choice(PARTIES - first, n, replace=False))

print(f"1. Sessions at 67 of 100: signed for the stock verifier; uniform sums, and their share of coefficients below gamma_1 ({2 * GAMMA1 / Q:.4f} if uniform)")
signed, short = sessions(key, s, parties, (), lambda: among(0, 67), 60, rng)
line(f"control, nobody lies: {signed} of 60; {len(short)} at {np.mean(short):.4f}", signed > 10 and abs(np.mean(short) - 2 * GAMMA1 / Q) < 0.005)
signed, short = sessions(key, s, parties, range(10), lambda: among(10, 67), 30, rng)
line(f"ten parties lie, and none of them is listed: {signed} of 30; {len(short)} at {np.mean(short):.4f}", signed > 4)
signed, short = sessions(key, s, parties, range(10), lambda: [0] + among(10, 66), 30, rng)
line(f"one of them is listed: {signed} of 30; {len(short)} at {np.mean(short):.4f}", signed == 0 and len(short) == 30 and abs(np.mean(short) - 2 * GAMMA1 / Q) < 0.005)
signed, short = sessions(key, s, parties, range(10), lambda: among(0, 67), 30, rng)
line(f"random sets: {signed} of 30; {len(short)} at {np.mean(short):.4f}", signed == 0)
w, refused = deal_token(key, s, parties, rng), 0
for n in 34, 66, 68:
    try:
        parties[0].answer(dict(message=b"approved", w=w, signers=list(range(n))))
    except Refused:
        refused += 1
line(f"lists of 34, 66 and 68 signers that are refused: {refused}", refused == 3)

print("2. All cases over F_5: distance between the views after a rejection (F = 1) and after a false share on a pass (F = 0)")
for masked in True, False:
    rejected = views(5, 1, None, masked)
    d = [distance(rejected, views(5, 0, x, masked)) for x in (2, 3)] + [distance(rejected, views(5, 0, None, masked))]
    line(f"{'under masks' if masked else 'control, no masks'}: signer 2 lies {d[0]}, signer 3 lies {d[1]}; a true pass {d[2]}",
         d[2] > 0 and (d[0] == d[1] == 0 if masked else min(d[:2]) > 0))

print("3. Sets of 67 among 100 with none of j liars: j; log2 of the exact share; log2 of the share in 4,000,000 random sets")
hits = Counter()
for _ in range(40):
    places = rng.permuted(np.tile(np.arange(PARTIES, dtype=np.uint8), (100000, 1)), axis=1)[:, :10] >= 67
    hits.update({j: int(places[:, :j].all(1).sum()) for j in (1, 3, 5, 8, 10)})
for j in 1, 3, 5, 8, 10:
    exact = math.comb(PARTIES - j, 67) / math.comb(PARTIES, 67)
    line(f"{j}; {math.log2(exact):.1f}; {math.log2(hits[j] / 4e6):.1f}", abs(hits[j] - 4e6 * exact) < 4 * math.sqrt(4e6 * exact))

print("4. Shares of s1, interpolated at 0: found, and a new message signed")
for n in F + 1, F:
    xs = among(0, n)
    guess = centre(sum(w * shares[i] % Q for i, w in zip(xs, lagrange([i + 1 for i in xs], 0))))
    won = bool((guess == s[:f.l]).all() and key.forges(guess, rng))
    line(f"{'control, ' if n == F else ''}{n} shares: {won}", won == (n > F))
sys.exit(not good)
