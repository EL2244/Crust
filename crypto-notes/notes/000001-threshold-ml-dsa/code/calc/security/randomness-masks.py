"""Zero-sum masks keyed by the transcript, beside one good signer: each rule is needed.

Run: python3 randomness-masks.py
Models: a signer on sums over ML-DSA-65's ring with three parties and additive key pieces. Round 1 sends the image of
the nonce and round 2 the response, each under masks from pair keys that cancel in the sum. Party 0 is corrupt, party 1 is
copied, and party 2 is good: it answers each round once, so the attacker never learns the mask of the pair (1, 2). The
attacker is the coordinator with party 0. Hashes are SHAKE256. The goal is party 1's key piece, or in the plays on verdicts
one of its polynomials, on accept bits up to a factor +-X^k. These plays first change the string of party 0 until party 1
draws a nonce whose verdict depends on the challenge, at 20 to 40 challenges a nonce. The last lines count, for each seed,
the nonces tried and those that took the whole run. The signer has no accept test but in the plays on accept bits, where a
fresh hash stands for each false sum. The local output is taken to be the bare response on a challenge that reads the
private input.
"""
import copy

import numpy as np

from _mldsa65 import *

H = lambda *parts: shake256(repr(parts).encode(), 32)
P = (1 << 44) - 17  # a larger modulus, into which one form lifts the response


def stream(key, node, shape, modulus):
    raw = np.frombuffer(shake256(H("mask", key, node), 8 * int(np.prod(shape))), dtype=np.uint64)
    return (raw % modulus).astype(np.int64).reshape(shape)


class Party:
    """Options: 'late' (the mask reads the input of its own round), 'digest' (the node takes in the private input),
    'record' (the string hashes the stored record), 'lift' (the response is reduced to [0, q) and sent modulo P)."""

    def __init__(self, i, A, piece, lasting, pair, options):
        self.i, self.A, self.piece, self.lasting, self.pair, self.options = i, A, piece, lasting, pair, options

    def start(self, draw):
        record = self.piece.tobytes() if "record" in self.options else b""
        self.seed, self.string = (H(w, self.lasting, draw, record) for w in ("seed", "string"))
        return self.string

    def masked(self, value, node, modulus):
        for j, k in self.pair.items():
            value = value + (1 if self.i < j else -1) * stream(k, node, value.shape, modulus)
        return value % modulus

    def first(self, strings, mu):
        if strings[self.i] != self.string:
            return None
        self.node, self.mu = H(strings, mu), mu
        rng = np.random.default_rng(list(H(self.seed, self.node)))
        self.y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N))
        self.w = apply(self.A, self.y)
        return self.masked(self.w, self.node, Q)

    def second(self, w, private=0, noise=None):
        old, self.node = self.node, H(self.node, w.tobytes())
        if "digest" in self.options:
            self.node = H(self.node, np.asarray(private).tobytes())
        self.c = challenge(self.mu, high(w))[1]
        z = (self.y + mul(self.c, self.piece) + private) % Q
        if noise is not None:
            z = (z + noise) % Q
        return self.masked(z, self.node if "late" in self.options else H(old, 2), P if "lift" in self.options else Q)

    def tag(self, j, w, listed):
        """The tag of the pair with j on the node of round 2. listed is the private input of party 1 that the request names."""
        return H("tag", self.pair[j], self.node, w.tobytes(), listed if "digest" in self.options else None)

    def output(self, w, private, tag):
        if tag != self.tag(2, w, private):
            return None
        return (self.y + mul(challenge(H(self.mu, private), high(w))[1], self.piece)) % Q


def world(seed, options):
    rng = np.random.default_rng(seed)
    A, keys = expand_a(rng.bytes(32)), {(a, b): rng.bytes(32) for a in range(3) for b in range(a)}
    pair = lambda i: {j: keys[max(i, j), min(i, j)] for j in range(3) if j != i}
    parties = [Party(i, A, rng.integers(-4, 5, (L, N)), rng.bytes(32), pair(i), options) for i in range(3)]
    draws = [rng.bytes(32) for _ in parties]
    strings, mu = [p.start(d) for p, d in zip(parties, draws)], rng.bytes(64)
    w = sum(p.first(strings, mu) for p in parties) % Q
    assert (w == sum(p.w for p in parties) % Q).all()
    return rng, parties, draws, strings, mu, w


def quotient(a, b, piece):
    return bool((divide(a[1] - b[1], a[0] - b[0]) == piece).all())


def two_sums(seed, options):
    """A copy after round 1 is given a false sum. The attacker removes the masks that it shares with party 1."""
    rng, (p0, p1, p2), _, _, mu, w = world(seed, options)
    out = []
    for false in (w, (w + (1 << 20)) % Q):
        sent = copy.deepcopy(p1).second(false)
        node = H(p0.node, false.tobytes() if "late" in options else 2)
        out.append((challenge(mu, high(false))[1], (sent + stream(p0.pair[1], node, (L, N), Q)) % Q))
    return quotient(*out, p1.piece)


def bisect(ask):
    """ask(shift) is party 1's message when its value is moved by the shift. Finds where the value passes q."""
    base, low, high_ = ask(np.zeros((L, N), np.int64)), np.zeros((L, N), np.int64), np.full((L, N), Q)
    for _ in range(23):
        mid = (low + high_) // 2
        wrapped = (ask(mid) - base) % P != mid
        low, high_ = np.where(wrapped, low, mid), np.where(wrapped, mid, high_)
    return (Q - high_) % Q


def moved_value(seed, options):
    """Copies at one node take private inputs of the attacker's choice, on two false sums that never close."""
    rng, (p0, p1, p2), _, _, _, w = world(seed, options)
    out = []
    for shift in (1 << 20, 1 << 21):
        z = bisect(lambda d: copy.deepcopy(p1).second((w + shift) % Q, private=d))
        out.append((challenge(p0.mu, high((w + shift) % Q))[1], z))
    return quotient(*out, p1.piece)


def restart(p, moved, draw, strings, mu):
    """Party 1 after round 1, on its old draw and a record whose piece is moved. The list holds the string that it now shows."""
    twin = copy.copy(p)
    twin.piece = (p.piece + moved) % Q if moved.any() else p.piece
    twin.first([strings[0], twin.start(draw), strings[2]], mu)
    return twin


def chosen_records(seed, options):
    """Each restart loads a record whose piece is moved by an amount that the attacker picks after the restarts before."""
    rng, (p0, p1, p2), draws, strings, mu, w = world(seed, options)
    out = []
    for false in ((w + (1 << 20)) % Q, (w + (1 << 21)) % Q):
        c = challenge(mu, high(false))[1]
        out.append((c, bisect(lambda d: restart(p1, divide(d, c), draws[1], strings, mu).second(false))))
    return quotient(*out, p1.piece)


def redrawn_noise(seed, fresh):
    """Copies add a noise of width 300 in round 2. The goal is the noise inside the message of the true run, up to a tenth of its width."""
    rng, (p0, p1, p2), _, _, _, w = world(seed, {"late"})
    draw = lambda r: np.rint(r.normal(0, 300, (L, N))).astype(np.int64)
    fixed = draw(np.random.default_rng(list(H(p1.seed, p1.node, w.tobytes()))))
    noises = [draw(rng) if fresh else fixed for _ in range(400)]
    sent = [copy.deepcopy(p1).second(w, noise=e) for e in noises]
    guess = np.mean([centre(sent[0] - s) for s in sent[1:]], axis=0)
    return bool(np.std(guess - noises[0]) < 30)


def abort_value(seed, zero):
    """No copy. The coordinator makes party 1 abort in round 2. The goal is the single message of party 2."""
    rng, (p0, p1, p2), _, _, _, w = world(seed, {"late"})
    sent2, node = p2.second(w), H(p0.node, w.tobytes())
    value = np.zeros((L, N), np.int64) if zero else stream(p1.seed, H("abort", node), (L, N), Q)
    total = p1.masked(value, node, Q) + sent2 + p0.masked(np.zeros((L, N), np.int64), node, Q)
    return bool((total % Q == (p2.y + mul(p2.c, p2.piece)) % Q).all())


def wrong_senders(seed, wrong):
    """A build of party 1 derives one public value wrongly and hashes it into its node, so party 2 never sends there."""
    rng, (p0, p1, p2), _, _, mu, w = world(seed, {"late"})
    out = []
    for false in ((w + (1 << 20)) % Q, (w + (1 << 21)) % Q):
        twin = copy.deepcopy(p1)
        twin.node = H(twin.node, wrong)
        if wrong == "senders":  # it takes two senders where three are needed
            del twin.pair[2]
        node = H(H(p0.node, wrong), false.tobytes())
        out.append((challenge(mu, high(false))[1], (twin.second(false) + stream(p0.pair[1], node, (L, N), Q)) % Q))
    return quotient(*out, p1.piece)


def output_reads(seed, options):
    """A local output behind the echo reads a private input. Two copies take two inputs and the one tag of party 2."""
    rng, (p0, p1, p2), _, _, mu, w = world(seed, options)
    tag = p2.tag(1, w, 0)
    out = [(challenge(H(mu, x), high(w))[1], copy.deepcopy(p1).output(w, x, tag)) for x in (0, 1)]
    return all(z is not None for _, z in out) and quotient(*out, p1.piece)


TWIST = np.exp(1j * np.pi * np.arange(N) / N)
spectrum = lambda a: np.fft.fft(a * TWIST)


def verdicts(p, rng, count, form):
    """Copies of party 1 after round 1 meet many false sums and test |y + c s| < gamma1 - beta. Returns the challenges and
    the bit that the attacker reads. A rejected response is replaced by a uniform value. One polynomial is sent."""
    cs, bits = np.zeros((count, N)), np.zeros(count)
    for n in range(count):
        ct = rng.bytes(48)  # stands for the hash of a false sum
        cs[n] = sample_in_ball(ct)
        shift = np.rint((np.fft.ifft(spectrum(cs[n]) * p.spectrum) / TWIST).real).astype(np.int64)
        z = p.y + shift
        ok, node = np.abs(z).max() < GAMMA1 - BETA, H(p.node, ct)
        if form == "clear":
            bits[n] = ok
            continue
        if form in ("bare", "added"):  # two copies take the private inputs 0 and 1, which have no digest
            filler = stream(p.seed, H("abort", node), (N,), Q)
            a, b = (p.masked((z[0] + x if ok else filler + x * (form == "added")) % Q, node, Q) for x in (0, 1))
            bits[n] = (a != b).any()
            continue
        filler = lambda: rng.integers(0, Q, N) if form == "fresh" else stream(p.seed, H("abort", node), (N,), Q)
        a, b = (p.masked(z[0] % Q if ok else filler(), node, Q) for _ in range(2))
        bits[n] = (a == b).all()
    return cs, bits


def half_space(cs, bits):
    """The small polynomial g such that the bit tells on which side of a bound the constant term of c g lies, by logistic
    regression. None if the rounded result does not part the bits, as when two coefficients of the nonce lie near an edge."""
    X, v = np.concatenate([cs, np.ones((len(cs), 1))], 1), np.zeros(N + 1)
    for _ in range(30):
        s = 1 / (1 + np.exp(-np.clip(X @ v, -30, 30)))
        v += np.linalg.solve(X.T @ (X * (s * (1 - s))[:, None]) + 1e-3 * np.eye(N + 1), X.T @ (bits - s) - 1e-3 * v)
    u = v[:N] / np.std(v[:N]) * np.sqrt(20 / 3)
    scale = min(np.linspace(0.85, 1.15, 301), key=lambda a: np.abs(a * u - np.rint(a * u)).sum())
    u = np.rint(scale * u).astype(np.int64)
    return conjugate(u) if (cs @ u)[bits == 0].max() < (cs @ u)[bits == 1].min() else None


turned = lambda g, k: np.concatenate([-g[N - k:], g[:N - k]])
TRIED = {}


def accept_bits(seed, form, count=20000):
    rng, (p0, p1, p2), _, strings, mu, w = world(seed, {"late"})
    p1.spectrum = spectrum(p1.piece)
    long = 0
    for attempt in range(400):
        p1.first([rng.bytes(32), *strings[1:]], mu)
        if 0.3 < verdicts(p1, rng, 40, form)[1].mean() < 0.7:
            long += 1
            if (guess := half_space(*verdicts(p1, rng, count, form))) is not None:
                break
    else:
        return False
    TRIED.setdefault("accept bits, " + form, []).append((attempt + 1, long))
    return any((sign * turned(guess, k) == s).all() for k in range(N) for sign in (1, -1) for s in p1.piece)


def two_records(seed, options, count=10000):
    """The store holds the true record and one whose piece is moved by a known d. Two restarts on one false sum differ by c d,
    or by c d - q. Where c d lies far from 0 modulo q, this tells the sign of the response."""
    rng, (p0, p1, p2), draws, strings, mu, w = world(seed, options)
    d = rng.integers(0, Q, (L, N))

    def signs(pair, count):
        cs, seen, below = np.zeros((count, N)), np.zeros((count, L, N), bool), np.zeros((count, L, N), bool)
        for n in range(count):
            false = rng.integers(0, Q, w.shape)
            cs[n] = challenge(mu, high(false))[1]
            a, b = (copy.copy(p).second(false) for p in pair)  # a restart on one draw, record and list repeats round 1
            t = mul(cs[n], d)
            seen[n], below[n] = np.abs(centre(t)) > GAMMA1 + BETA, (b - a) % P != t
        return cs, seen, below

    long = 0
    for attempt in range(200):
        listed = [rng.bytes(32), *strings[1:]]
        pair = [restart(p1, x, draws[1], listed, mu) for x in (0 * d, d)]
        _, seen, below = signs(pair, 20)
        share = (seen & below).sum(0) / np.maximum(seen.sum(0), 1)
        if (near := np.argwhere(np.abs(share - 0.5) < 0.2)).size:
            long, (row, k), (cs, seen, below) = long + 1, near[0], signs(pair, count)
            if (guess := half_space(cs[seen[:, row, k]], ~below[seen[:, row, k], row, k])) is not None:
                break
    else:
        return False
    TRIED.setdefault("two records", []).append((attempt + 1, long))
    return bool((turned(guess, k) == p1.piece[row]).all())


def run(kind, text, play, seeds=5):
    results = {play(seed) for seed in range(seeds)}
    assert len(results) == 1, text
    report(kind, f"{text}; {seeds} seeds", results.pop())


run("event", "a false sum; the mask does not read the input of its round", lambda s: two_sums(s, set()))
run("mend", "a false sum; the mask reads the whole transcript", lambda s: two_sums(s, {"late"}))
run("event", "private input outside the node, lifted response, 48 resumptions", lambda s: moved_value(s, {"late", "lift"}))
run("control", "private input outside the node, linear response", lambda s: moved_value(s, {"late"}))
run("mend", "digest of the private input in the node, lifted response", lambda s: moved_value(s, {"late", "lift", "digest"}))
run("event", "46 records with chosen shifts on one draw, lifted response, 48 restarts", lambda s: chosen_records(s, {"late", "lift"}))
run("mend", "the string hashes the record", lambda s: chosen_records(s, {"late", "lift", "record"}))
run("event", "two records on one draw, lifted response, 20,000 restarts on one nonce: one polynomial", lambda s: two_records(s, {"late", "lift"}), 3)
run("mend", "the string hashes the record", lambda s: two_records(s, {"late", "lift", "record"}), 3)
run("event", "noise drawn from the source in round 2, 400 resumptions: the noise of the true run", lambda s: redrawn_noise(s, True))
run("mend", "noise drawn on the node", lambda s: redrawn_noise(s, False))
run("event", "an abort sent as zero: the single message of the good party", lambda s: abort_value(s, True))
run("mend", "an abort sent as a uniform value", lambda s: abort_value(s, False))
run("event", "a build takes a smaller set of senders", lambda s: wrong_senders(s, "senders"))
run("control", "a build derives another value wrongly, and the true set", lambda s: wrong_senders(s, "weight"))
run("event", "a local output behind the echo reads a private input with no digest", lambda s: output_reads(s, {"late"}))
run("mend", "the digest in the node", lambda s: output_reads(s, {"late", "digest"}))
run("event", "accept bit in the clear, 20,000 resumptions on one nonce", lambda s: accept_bits(s, "clear"), 3)
run("event", "the value for a rejection drawn from the source, 40,000 resumptions", lambda s: accept_bits(s, "fresh"), 3)
run("mend", "the value for a rejection drawn on the node", lambda s: accept_bits(s, "node"), 3)
run("event", "a private input with no digest moves the response and not the value for a rejection", lambda s: accept_bits(s, "bare"), 3)
run("mend", "it moves both", lambda s: accept_bits(s, "added"), 3)
for name, counts in TRIED.items():
    print(f"nonces tried and run in full, {name}: {counts}")
