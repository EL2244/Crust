"""A jointly made token that two sets of signers spend gives the key, though each set tests its nonce
(proofs/lower-bounds/leak.md on reused preprocessing).

Run: python3 attacks-token-spent-by-two-sets.py   (about two minutes on four cores)

Steps. A token is m jointly secret vectors v_i of deviation sigma / sqrt(m), made ahead of the message and of the signer set. A request names a
message, a token and T signers. A hash of it gives m signed monomials b_i, and the nonce is y = sum_i b_i v_i. Each signer consents to a token
once. If all T consent, z = y + c s is released when c s is no longer than a bound and z passes Gaussian rejection, which removes the shift c s.

The move keeps these rules. T - 1 signers and the coordinator are corrupt. They spend a token beside one honest signer, and again beside another
(in parts 2 and 3 only if the first response is released). The two nonces have the cross-covariance sigma^2 K with K = (1/m) sum_i b_i b'_i*, which is public. Each test
removes its own shift and leaves the other's: the pair has mean (-K c' s, -K* c s). Least squares at each root of X^256 + 1 gives s, from the first
responses alone or from both. The mean of |K|^2 is 1/m, and it stands for the square of the correlation chi. In a second form the token has one
jointly secret vector for each party, and the nonce of a set is the sum over its T signers, which gives chi = (T - 1) / T at all roots.
A small m loses the key sooner in other ways. With chance 512^-(m - 1) the two nonces differ by one monomial, and this pair gives s at any width, as part 4
counts. A search among requests is cheaper still (randomness-binding-birthday.py), and the adversary here does not use it.
Controls: a token that is tied to one set refuses the second request, so pairs come from two tokens. Among sets of 2f + 1 of 3f + 1 with f corrupt,
no two spend one token.

Ideal: the joint making of tokens, the sharing of the key and the joint test are one box. Part 1 is at full size, with real commitments, hashes,
verifier and one test on both blocks, at widths 124,000 and 10,500. With w open and t public in full, the second block of a response is public too.
Parts 2 and 3 take narrower nonces, so that the leak shows in a run, a tail of 2^-20 in the test and one block of the key. A seeded generator stands
for the hashes there. Part 4 scales the rule that they check. Its width 24,500 for the second block fits the hints only under steering.
"""
import itertools
import math
import sys
from multiprocessing import Pool

from scipy.special import erfcinv

from _integer_ring import coefficients, values
from _tokens import *

TAU = 49


class Holder:
    """An honest signer's record of spent tokens."""

    def __init__(p, tied):
        p.tied, p.spent = tied, set()

    def consents(p, token, named, signers):
        if token in p.spent or p.tied and signers != named:
            return False
        p.spent.add(token)
        return True


def admitted(holders, token, named, signers):
    """holders maps the honest parties to their records. Corrupt parties always consent."""
    return all([holders[i].consents(token, named, signers) for i in signers if i in holders])


def full_size(tied):
    """3 of 5 with parties 0 and 1 corrupt. (second requests admitted, tokens with two released responses, with two stock signatures,
    released responses whose second block w + c t - A z misses the true one)."""
    rng, f, m, widths = np.random.default_rng(0), Format(65), 4, (124000, 10500)
    s = rng.integers(-4, 5, (f.l + f.k, N))
    key, holders = PublicKey.of(f, rng.bytes(32), s), {i: Holder(tied) for i in (2, 3, 4)}
    test, out, t = Test(key, widths, 0.075), [0, 0, 0, 0], f.image(key.A, s)
    for token in range(200):
        v = gauss(rng, key, [w / math.sqrt(m) for w in widths], (m,))
        images, got = f.image(key.A, v), []
        for signers in (0, 1, 2), (0, 1, 3):
            if not admitted(holders, token, (0, 1, 2), signers):
                break
            message = b"approved %d by %d" % (token, signers[2])
            seed = stream(2 * m, "factors", message, signers, digest(images))
            b = np.array([monomial(int(i) % 512) for i in np.frombuffer(seed, dtype="<u2")])[:, None]
            mu, w, y = message_hash(key.pk, message), mul(b, images).sum(0) % Q, small(b, v).sum(0)
            c = f.challenge(mu, high(w))[1]
            out[0] += signers[2] == 3
            if test.passes(y, small(c, s), rng):
                z = y + small(c, s)
                sig = f.finish(key, mu, high(w), z[:f.l])
                got.append(bool(sig and key.verify(message, sig)))
                out[3] += bool((centre(w + mul(c, t) - f.apply(key.A, z[:f.l])) != z[f.l:]).any())
        out[1], out[2] = out[1] + (len(got) == 2), out[2] + (sum(got) == 2)
    return out


class Box:
    """Tokens, key, test and the honest signers' records, for many tokens at once, on one block of the key. A batch of tokens has one name in the records.
    parts is 0 for the form with monomials, and T for the second form."""

    def __init__(box, s, sigma, m, parts, longest, holders, rng):
        box.shift, box.sigma, box.m, box.parts, box.longest, box.holders, box.rng = values(s), sigma, m, parts, longest / sigma, holders, rng
        box.log_m = box.longest * math.sqrt(40 * math.log(2)) + box.longest**2 / 2
        box.tokens, box.rows = {}, len(s)

    def make(box, batch, size, named):
        box.tokens[batch] = named, np.rint(box.rng.normal(0, box.sigma / math.sqrt(box.parts or box.m), (size, box.m, box.rows, N))).astype(np.int32)

    def session(box, batch, which, signers):
        """For the tokens 'which' of a batch: those released, with their exponents of b, challenges and responses."""
        (named, v), rng = box.tokens[batch], box.rng
        if min(signers) < 0 or len(set(signers)) != len(signers) or not admitted(box.holders, batch, named, signers):
            raise Refused
        v = v[which][:, signers] if box.parts else v[which]
        e = rng.integers(0, 1 if box.parts else 512, v.shape[:2])
        c = np.zeros((len(v), N))
        np.put_along_axis(c, rng.random((len(v), N), dtype=np.float32).argpartition(TAU, 1)[:, :TAU], rng.integers(0, 2, (len(v), TAU)) * 2 - 1, 1)
        place = (np.arange(N) - e[..., None]) % 512
        y = (np.take_along_axis(v, (place % N)[:, :, None], 3) * (1 - 2 * (place // N))[:, :, None]).sum(1)
        shift = np.rint(coefficients(values(c)[:, None] * box.shift))
        length, z = (shift**2).sum((1, 2)) / box.sigma**2, y + shift
        keep = (length <= box.longest**2) & (np.log(rng.random(len(v))) < length / 2 - (z * shift).sum((1, 2)) / box.sigma**2 - box.log_m)
        return np.flatnonzero(keep), e[keep], c[keep], z[keep]


ROOT = np.exp(1j * np.pi * np.outer(np.arange(512), 1 - 2 * np.arange(N)) / N)  # the values of X^e, in the order of values()
assert np.allclose(ROOT[300], values(monomial(300)))


def adversary(make, session, rows, m, parts, tokens):
    """Its sums over the tokens: numerators and weights for three estimates. It reaches the box by make and session alone."""
    T = parts or 3
    one, two, size = tuple(range(T)), (*range(T - 1), T), 8000 // (m * rows)
    top, weight, pairs = np.zeros((3, rows, N), complex), np.zeros((3, N)), 0
    for batch in range(0, 2 * (tokens // size), 2):
        make(batch, size, one)
        first, e1, c1, z1 = session(batch, np.arange(size), one)
        try:
            both, e2, c2, z2 = session(batch, first, two)
        except Refused:
            make(batch + 1, len(first), two)
            both, e2, c2, z2 = session(batch + 1, np.arange(len(first)), two)
        K = np.full((len(both), N), 1 - 1 / T) if parts else (ROOT[e1[both]] * np.conj(ROOT[e2])).mean(1)
        c, z, c2, z2 = values(c1), values(z1), values(c2), values(z2)
        c1, z1 = c[both], z[both]
        g1, g2, rest = -K * c2, -np.conj(K) * c1, 1 - np.abs(K)**2
        h1, h2 = (g1 - K * g2) / rest, (g2 - np.conj(K) * g1) / rest  # the inverse covariance times (g1, g2)
        top += [(np.conj(g1)[:, None] * z1).sum(0), (np.conj(h1)[:, None] * z1 + np.conj(h2)[:, None] * z2).sum(0), (np.conj(c)[:, None] * z).sum(0)]
        weight += [(np.abs(g1)**2).sum(0), (np.conj(h1) * g1 + np.conj(h2) * g2).real.sum(0), (np.abs(c)**2).sum(0)]
        pairs += len(both)
    return top, weight, pairs


def gather(job):
    s, sigma, m, parts, longest, tokens, tied, seed = job
    T = parts or 3
    box = Box(s, sigma, m, parts, longest, {i: Holder(tied) for i in range(T - 1, T + 2)}, np.random.default_rng(seed))

    def make(batch, size, named):
        box.tokens = {k: v for k, v in box.tokens.items() if k == batch - 1}
        box.make(batch, size, named)

    return adversary(make, box.session, len(s), m, parts, tokens)


def estimates(pool, s, sigma, m, parts, longest, tokens, tied, seed):
    """Pairs; and for first responses, both responses and a response's own shift: estimate and information of a pair."""
    got = pool.map(gather, [(s, sigma, m, parts, longest, tokens // 8, tied, [seed, i]) for i in range(8)], 1)
    top, weight, pairs = (sum(x[i] for x in got) for i in range(3))
    return pairs, [(coefficients(t / w), w.mean() / (TAU * pairs)) for t, w in zip(top, weight)]


good = True


def line(text, holds):
    global good
    good &= bool(holds)
    print("ok  " if holds else "FAIL", text, flush=True)


with Pool(4) as pool:
    print("1. Full size, 3 of 5, 200 tokens: second requests admitted; tokens with two released responses; with two stock signatures; second blocks misread")
    free, tied = pool.map(full_size, (False, True))
    line(f"any set may spend: {free}", free[0] == 200 and free[2] > 10 and free[3] == 0)
    line(f"control, tied to a set: {tied}", tied == [0, 0, 0, 0])
    for n, t, f in (5, 3, 2), (4, 3, 1), (7, 5, 2):
        sets = list(itertools.combinations(range(n), t))
        twice = 0
        for a, b in itertools.product(sets, repeat=2):
            holders = {i: Holder(False) for i in range(f, n)}
            twice += admitted(holders, 0, a, a) and admitted(holders, 0, a, b)
        line(f"{'control, ' if n == 3 * f + 1 else ''}{t} of {n} with {f} corrupt: pairs of sets that both spend one token: {twice} of {len(sets)**2}", (twice == 0) == (n == 3 * f + 1))

    print("2. One block of a stock key. Block; width; form; pairs; for the first responses and for both: share of the block in the estimate, error found")
    print("   over error by the rule sigma / sqrt(49 pairs I), and I; share of its own shift in all first responses")
    key, info = np.random.default_rng(1).integers(-4, 5, (11, N)), {}
    for block, sigma, m, parts, tokens, tied in (("s1", 3000, 4, 0, 120000, False), ("s1", 6000, 4, 0, 80000, False), ("s1", 3000, 8, 0, 120000, False),
                                                 ("s1", 4000, 16, 0, 80000, False), ("s2", 3300, 3, 2, 120000, False), ("s1", 6000, 11, 10, 24000, False),
                                                 ("s1", 3000, 4, 0, 120000, True)):
        s, form = key[:5] if block == "s1" else key[5:], f"chi = {1 - 1 / parts}" if parts else f"m = {m}"
        pairs, (first, both, own) = estimates(pool, s, sigma, m, parts, 326 * math.sqrt(len(s)), tokens, tied, sigma + m)
        norm, text, square = math.sqrt((s**2).sum()), [], (1 - 1 / parts)**2 if parts else 1 / m
        holds = abs(first[1] / square - 1) < 0.01 and (not parts or abs(both[1] * (1 - square) / (2 * square) - 1) < 0.01)
        for x, i in (first,) if tied else (first, both):
            share, found = (x * s).sum() / norm**2, math.sqrt(((x - (not tied) * s)**2).mean())
            text.append(f"{share:.2f} +- {found / norm:.2f}, {found * math.sqrt(TAU * pairs * i) / sigma:.2f}, {i:.3f}")
            holds &= abs(share - (not tied)) < 3 * found / norm < 1 and abs(found * math.sqrt(TAU * pairs * i) / sigma - 1) < 0.06
        kept, error = (own[0] * s).sum() / norm**2, sigma / math.sqrt(TAU * pairs * own[1]) / norm
        info.setdefault(form, (first[1], both[1]))
        line(f"{'control, tied to a set, first responses: ' * tied}{block}; {sigma}; {form}; {pairs}; {'; '.join(text)}; {kept:.2f} +- {error:.2f}", holds and abs(kept) < 3 * error)
    line("both responses need this share of the pairs at chi = 0.5 and 0.9: " + ", ".join(f"{info[x][0] / info[x][1]:.3f}" for x in ("chi = 0.5", "chi = 0.9")),
         all(abs(info[x][0] / info[x][1] - y) < 0.005 for x, y in (("chi = 0.5", 0.375), ("chi = 0.9", 0.095))))

    print("3. One ternary polynomial, width 560, m = 4, 2,000,000 tokens: pairs; right coefficients of 256 after rounding, from first responses and from both")
    s = np.random.default_rng(2).integers(-1, 2, (1, N))
    for tied in False, True:
        pairs, (first, both, _) = estimates(pool, s, 560, 4, 0, 112, 2000000 if not tied else 400000, tied, 3)
        right = [int((np.clip(np.rint(x[0]), -1, 1) == s).sum()) for x in (first, both)]
        sides = N + (s == 0).sum()  # a coefficient 0 can err on two sides
        rule = [round(N - sides * math.erfc(0.5 * math.sqrt(TAU * pairs * x[1] / 2) / 560) / 2) for x in (first, both)]
        line(f"control, tied to a set, 400,000 tokens: {pairs}; {right}" if tied else f"any set may spend: {pairs}; {right}; by the rule {rule}",
             max(right) < 120 if tied else right[1] == N and abs(right[0] - rule[0]) < 15)

print("4. Scaled: log2 of the pairs until all coefficients round right with chance 1/2, by the rule of part 2")
pairs = lambda sigma, n, i: math.log2((2 * sigma * math.sqrt(2) * erfcinv(math.log(2) / n))**2 / (TAU * i))
proved = math.log2(8 * 124000**2 * math.log(2 * 1280 * 128) / TAU)
line(f"s1 from first responses at width 124,000: {pairs(124000, 1280, 1):.1f} - log2 chi^2; the proved count, for a chance of 1/128: {proved:.1f} - log2 chi^2", abs(proved - 35) < 0.2)
for form, (first, both) in info.items():
    same = f"; one pair with nonces that differ by a monomial {math.log2(math.log(2)) + 9 * (int(form[4:]) - 1):.1f}" if form[0] == "m" else ""
    line(f"{form}: s1 at width 124,000 from first responses {pairs(124000, 1280, first):.1f}, from both {pairs(124000, 1280, both):.1f}; "
         f"s2 with w open, from both, at width 24,500 {pairs(24500, 1536, both):.1f}, at 10,500 {pairs(10500, 1536, both):.1f}{same}",
         form != "chi = 0.5" or abs(pairs(24500, 1536, both) - 30) < 0.5)
sys.exit(not good)
