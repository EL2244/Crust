"""Two answers on one token give the key: the two-nonce token, and a token of 16 nonces (proofs/two-nonce-token.md, section 2).

Run: python3 attacks-token-answered-twice.py   (about three minutes on four cores)

Steps of a signer. Ahead of the message it draws a wide nonce y_0 and narrow nonces y_k, each with both blocks, and publishes the token
[A | I] y_0, [A | I] y_1, ... A request holds a message and one token of each signer. A hash of the request gives the factors rho_k, the
commitment is w = sum over the tokens of D + sum_k rho_k E_k, and c comes from the message and the high bits of w as in FIPS 204. The signer
answers for an approved message only, marks the token as spent, and sends the first block of y_0 + sum_k rho_k y_k + c s^(i).
  Flooding form: the shares of s1 are uniform modulo q, a pairwise mask keyed on the request is added, and there is no test.
  Testing form: the shares are short, and the signer answers only if y_0 + c s^(i) passes Gaussian rejection, with a tail of 2^-128.
The rule is "once": a spent token is refused.

The move. The coordinator and one of two signers are corrupt. They send two requests, on two approved messages, that name one token of the
honest signer. They take off the mask and their own part, and the difference of the answers is (c_1 - c_2) s + sum_k (rho_1k - rho_2k) y_k.
  With one narrow nonce and a ternary rho this gives s modulo the odd part of rho_1 - rho_2. Pairs are joined by the Chinese remainder
  theorem, and rounding gives s. With 15 narrow nonces under signed monomials, least squares at each root of X^256 + 1 gives s.
A pair counts if both requests are answered. The count is the first at which the guess fits the public key. The judge asks that this guess is s1,
and that it signs a message that nobody approved for the stock verifier. In the testing form the hidden vector is the honest share, ternary at
ML-DSA-87. Events: the rule is dropped, or the rule is kept and the signer's memory is copied once, after a stock of tokens went out.
Control: under the rule the second request is refused, and the same solver gets answers on two different tokens.

Real: ring, hashes, hints and verifier. Ideal: a dealer makes the key and the key of the mask. Floats stand for exact Gaussians. Tokens
keep their low bits. With T - 1 corrupt signers the masks and the other shares are known, so two signers stand for that case.
"""
import sys
from multiprocessing import Pool

from _integer_ring import Congruences, coefficients, values
from _tokens import *


def factors(form, request):
    seed = stream(32, "factors", request["message"], [digest(t["D"], t["E"]) for t in request["tokens"]])
    if form["narrow"] == 1:
        b = np.frombuffer(shake256(seed, 600), dtype=np.uint8)
        return (b[b < 255][:N].astype(np.int64) % 3 - 1)[None]
    return np.array([monomial(int(i) % 512) for i in np.frombuffer(shake256(seed, 2 * form["narrow"]), dtype="<u2")])


def commitment(key, form, request):
    """(rho, mu, w1, c), from public values."""
    rho = factors(form, request)
    w = intt(sum(ntt(t["D"]) + (ntt(rho)[:, None] * ntt(t["E"]) % Q).sum(0) for t in request["tokens"]) % Q)
    mu = message_hash(key.pk, request["message"])
    return rho, mu, high(w), key.f.challenge(mu, high(w))[1]


def mask(key, pair_key, place, request):
    seed = stream(32, "mask", pair_key, request["message"], [digest(t["D"], t["E"]) for t in request["tokens"]])
    m = np.frombuffer(shake256(seed, 8 * key.f.l * N), dtype="<u8").reshape(key.f.l, N) % Q
    return (1 - 2 * place) * m.astype(np.int64)


class Signer:
    def __init__(p, key, form, place, share, pair_key, approved, dropped, rng):
        p.key, p.form, p.place, p.share, p.pair_key, p.approved, p.dropped, p.rng = key, form, place, share, pair_key, approved, dropped, rng
        p.held, p.spent = {}, set()
        p.test = form["longest"] and Test(key, form["wide"], form["longest"])

    def token(p):
        y0, y = gauss(p.rng, p.key, p.form["wide"]), gauss(p.rng, p.key, p.form["widths"], (p.form["narrow"],))
        t = dict(D=p.key.f.image(p.key.A, y0).astype(np.int32), E=p.key.f.image(p.key.A, y).astype(np.int32))
        p.held[digest(t["D"], t["E"])] = y0.astype(np.int32), y.astype(np.int32)
        return t

    def answer(p, request):
        """The response, or None if the test rejects."""
        request, l = wire(request), p.key.f.l
        name = digest(request["tokens"][p.place]["D"], request["tokens"][p.place]["E"])
        if request["message"] not in p.approved or name not in p.held or name in p.spent and "once" not in p.dropped:
            raise Refused
        p.spent.add(name)
        y0, y = p.held[name]
        rho, _, _, c = commitment(p.key, p.form, request)
        if p.test and not p.test.passes(y0, small(c, p.share), p.rng):
            return None
        z = y0[:l] + mul(rho[:, None], y[:, :l]).sum(0) + mul(c, p.share[:l])
        return (z if p.test else z + mask(p.key, p.pair_key, p.place, request)) % Q


class Approved:
    def __contains__(_, message):
        return message.startswith(b"approved ")


def deal(form, dropped, rng):
    """The public key, s1 for the judge, and two signers."""
    f = Format(form["format"])
    if form["longest"]:
        shares = rng.integers(-form["share"], form["share"] + 1, (2, f.l + f.k, N))
        s = shares.sum(0)
    else:
        s = rng.integers(-4, 5, (f.l + f.k, N))
        if form["key"]:
            s[:f.l] = np.rint(rng.normal(0, form["key"], (f.l, N)))
        r = rng.integers(0, Q, (f.l, N))
        shares = [r, (s[:f.l] - r) % Q]
    key, pair_key = PublicKey.of(f, rng.bytes(32), s), rng.bytes(32)
    return key, s[:f.l], [Signer(key, form, i, wire(shares[i]), pair_key, Approved(), dropped, np.random.default_rng(rng.integers(2**60))) for i in range(2)]


def honest_run(form, attempts):
    rng = np.random.default_rng(0)
    key, _, signers = deal(form, (), rng)
    answered = signed = 0
    for i in range(attempts):
        request = dict(message=b"approved %d" % i, tokens=[p.token() for p in signers])
        z = [p.answer(request) for p in signers]
        if all(x is not None for x in z):
            _, mu, w1, _ = commitment(key, form, request)
            sig = key.f.finish(key, mu, w1, centre(sum(z)))
            answered, signed = answered + 1, signed + bool(sig and key.verify(request["message"], sig))
    return answered, signed


class Adversary:
    """The coordinator with signer 1. It calls signer 0 through token and answer alone."""

    def __init__(a, key, form, own):
        a.key, a.form, a.own, a.own_token, a.count = key, form, own, own.token(), 0

    def ask(a, answer, token):
        """(rho, c, the honest nonces' part plus c times the hidden short vector), or None."""
        a.count += 1
        request = dict(message=b"approved %d" % a.count, tokens=[token, a.own_token])
        z = answer(request)
        if z is None:
            return None
        rho, _, _, c = commitment(a.key, a.form, request)
        if not a.form["longest"]:  # the hidden vector is then s1 itself
            z = z + mask(a.key, a.own.pair_key, 1, request) + mul(c, a.own.share)
        return rho, c, centre(z)

    def pairs(a, tokens, first, second):
        """Differences of two answers. first and second are the calls that reach the honest signer or its copy."""
        for t in tokens:
            x = a.ask(first, t)
            try:
                y = a.ask(second, t)
            except Refused:
                y = a.ask(second, next(tokens))
            if x and y:
                yield [u - v for u, v in zip(x, y)]

    def key_from(a, hidden):
        return hidden + a.own.share[:a.key.f.l] if a.form["longest"] else hidden


def play(job):
    """(pairs used, or None; wrong coefficients at the marks)."""
    form, event, seed = job
    rng = np.random.default_rng(seed)
    key, s1, (honest, own) = deal(form, ("once",) if event == "dropped" else (), rng)
    adversary = Adversary(key, form, own)
    tokens, twin = iter(honest.token, None), honest
    if event == "copy":
        tokens = iter([honest.token() for _ in range(form["stock"])])
        twin = copy.copy(honest)
        twin.held, twin.spent, twin.rng = dict(honest.held), set(), np.random.default_rng(rng.integers(2**60))
    facts, top, bottom, wrong = Congruences(), 0, 0, []
    found = None
    for n, (rho, c, d) in enumerate(adversary.pairs(tokens, honest.answer, twin.answer), 1):
        if form["narrow"] == 1:
            facts.add(c, d, rho[0])
            hidden = facts.guess
        else:
            weight = (np.abs(values(rho))**2).sum(0)
            top, bottom = top + np.conj(values(c)) * values(d) / weight, bottom + np.abs(values(c))**2 / weight
            hidden = np.clip(np.rint(coefficients(top / bottom)), -form["share"], form["share"]).astype(np.int64)
            if n % 100 == 0:
                wrong.append(int((adversary.key_from(hidden) != s1).sum()))
        if found is None and hidden is not None and key.fits(adversary.key_from(hidden)):
            guess = adversary.key_from(hidden)
            found = n if (guess == s1).all() and key.forges(guess, rng) else -1
        if n == form["most"] or found and form["narrow"] == 1:
            break
    return found, wrong


TWO = dict(format=65, narrow=1, wide=(87700, 7400), widths=(64, 16), key=0, longest=0, most=6, stock=60)
FORMS = [
    ("two nonces, flooding, s1 of deviation 1.1", {**TWO, "key": 1.1}),
    ("two nonces, flooding, stock key", TWO),
    ("two nonces, flooding, s1 of deviation 8", {**TWO, "key": 8}),
    ("two nonces, flooding, s1 of deviation 64", {**TWO, "key": 64}),
    ("two nonces, flooding, stock key, narrow nonce of deviation 1,000 under A", {**TWO, "widths": (1000, 16)}),
    ("two nonces, testing, shares in [-2, 2]", {**TWO, "share": 2, "longest": 0.058}),
]
MANY = ("16 nonces, testing, ternary shares, ML-DSA-87", dict(format=87, narrow=15, wide=(82000, 8500), widths=(4, 4), share=1, longest=0.037, most=300, stock=900))
good = True


def line(text, holds):
    global good
    good &= bool(holds)
    print("ok  " if holds else "FAIL", text, flush=True)


with Pool(4) as pool:
    print("1. Honest runs of 40 attempts: all signers answer; the stock verifier accepts")
    shown = [FORMS[1], FORMS[3], FORMS[4], FORMS[5], MANY]
    for (name, _), (answered, signed) in zip(shown, pool.starmap(honest_run, [(form, 40) for _, form in shown])):
        line(f"{name}: {answered}; {signed}", signed >= answered / 2 > 0)
    print("2. Two nonces at ML-DSA-65: pairs until s1 is found and a new message is signed, 20 keys a row, sorted")
    for name, form in FORMS:
        got = [x[0] for x in pool.map(play, [(form, "dropped", seed) for seed in range(20)])]
        line(f"rule dropped, {name}: {sorted(got, key=lambda x: x or 99)}", all(x and x > 0 for x in got))
    for name, form in FORMS[1], FORMS[5]:
        got = [x[0] for x in pool.map(play, [(form, "copy", seed) for seed in range(20, 40)])]
        line(f"rule kept, one copy after 60 tokens, {name}: {sorted(got, key=lambda x: x or 99)}", all(x and x > 0 for x in got))
    for name, form in FORMS[0], FORMS[1], FORMS[5]:
        got = [x[0] for x in pool.map(play, [(form, "none", seed) for seed in range(20)])]
        line(f"control, rule kept, {name}: keys found with 6 pairs: {sum(x is not None for x in got)} of 20", not any(got))
    print("3. One wide and 15 narrow nonces of deviation 4: pairs until s1 is found and signs; wrong coefficients of 1,792 at 100, 200 and 300 pairs")
    jobs = [(MANY[1], "dropped", seed) for seed in range(8)] + [(MANY[1], "copy", 8), (MANY[1], "copy", 9), (MANY[1], "none", 0), (MANY[1], "none", 1)]
    for (_, event, seed), (found, wrong) in zip(jobs, pool.map(play, jobs, 1)):
        text = dict(dropped="rule dropped", copy="rule kept, one copy after 900 tokens", none="control, rule kept")[event]
        line(f"{text}, key {seed}: {found}; {wrong}", found is None and min(wrong) > 1000 if event == "none" else found and found > 0)
sys.exit(not good)
