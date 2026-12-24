"""Theorem 1 of security/randomness-stateless.md, played at the sizes of ML-DSA-65 on a signer of its class.

Run: python3 randomness-stateless-hashes.py
Models: two halves A and B. The nonce of attempt 0 is y0 + delta + the sum of rho_j u_j. Each half hashes its vectors u_j from its own key and the message. The factors rho_j (signed powers
of X) and the offset delta are hashed from the first messages of both halves, which are hashes of their vectors, so they move when A moves. Ideal: a step that sums the nonce, runs the tests of FIPS 204 and shows the signature.
A line "short" stops one row before the count of the proof: the elimination then has no answer, which bounds no other attack.
First case: A is corrupt, and asks again on one approved message with a fresh vector. Second case: no vector is private to a half, and the nonce is a combination of J' vectors from the set-up.
"""
from _mldsa65 import *

draw = lambda *label: np.random.default_rng(list(shake256(repr(label).encode(), 32)))
turn = lambda u, e: np.concatenate([-u[..., N - e % N:], u[..., :N - e % N]], -1) * (1 - 2 * (e // N))  # X^e u
unit = lambda e: turn(np.eye(1, N, dtype=np.int64)[0], e)


class Signer:
    """The honest side. It keeps no state: each answer is a function of the keys and the request."""

    def __init__(s, seed, count):
        s.key, s.seed, s.count, s.width = Key(draw("key", seed)), seed, count, GAMMA1 // (count + 3)
        s.pk = s.key.pk

    def vector(s, *label): return draw(s.seed, *label).integers(-s.width, s.width, (L, N))

    def with_half(s, message, mine, pinned):
        """A brings its vector. If its piece is pinned, as by a proof on a PRF, only one vector is taken for a message."""
        if pinned and (mine != s.vector("A", message)).any():
            return None
        u = [s.vector("B", message, j) for j in range(s.count)]
        public = draw("factors", message, [shake256(x.tobytes(), 32) for x in [mine] + u])
        powers, offset = public.integers(0, 2 * N, s.count), np.zeros((L, N), dtype=np.int64)
        offset[0] = unit(int(public.integers(2 * N)))
        y = s.vector("y0", message) + offset + mine + sum(turn(x, e) for x, e in zip(u, powers))
        return stock_attempt(s.key, message_hash(s.pk, message), y), list(powers), offset

    def from_setup(s, message, attempt):
        powers = draw("factors", message, attempt).integers(0, 2 * N, (s.count, 2))  # each factor is a sum of two powers of X
        y = sum(turn(s.vector("set-up", j) // 2, e) for j, pair in enumerate(powers) for e in pair)
        return stock_attempt(s.key, message_hash(s.pk, message), y), [unit(a) + unit(b) for a, b in powers]


def eliminate(rows):
    """Each row holds public factors, c, and z less the known terms. The last unknown, slot by slot, is s1."""
    M = np.array([[ntt(f) for f in factors] + [ntt(c)] for factors, c, _ in rows])
    Z, out = np.array([ntt(z) for *_, z in rows]), np.zeros((L, N), dtype=np.int64)
    if len(rows) < M.shape[1]:
        return None
    for slot in range(N):
        for i in range(L):
            x, _ = solve(M[:, :, slot], Z[:, i, slot])
            if x is None:
                return None
            out[i, slot] = x[-1]
    return centre(intt(out))


def first_case(count, passes, pinned=False):
    signer, rows, asked = Signer(("first", count), count), [], 0
    own = lambda m: signer.vector("A", m)  # A's vector in an honest run. The approved message is one on which this run passes.
    message = next(m for m in (b"approved %d" % n for n in range(99)) if signer.with_half(m, own(m), pinned)[0])
    while len(rows) < passes:
        mine = own(message) if asked == 0 or pinned and asked % 4 == 0 else draw("fresh", asked).integers(-signer.width, signer.width, (L, N))
        asked += 1
        sig, powers, offset = signer.with_half(message, mine, pinned) or (None, 0, 0)
        if sig:
            ct, z, _ = sig_decode(sig)
            rows.append(([unit(0)] + [unit(e) for e in powers], sample_in_ball(ct), z - mine - offset))
    return forges(signer.pk, eliminate(rows), draw("forge")), f"{asked} requests, distinct challenges {len({r[1].tobytes() for r in rows})}"


def second_case(count, messages):
    signer, rows = Signer(("second", count), count), []
    for n in range(messages):
        sig, factors = next(x for x in (signer.from_setup(b"message %d" % n, a) for a in range(99)) if x[0])
        ct, z, _ = sig_decode(sig)
        rows.append((factors, sample_in_ball(ct), z))
    return forges(signer.pk, eliminate(rows), draw("forge"))


for count in (1, 2, 4):
    for kind, passes in (("event", count + 2), ("short", count + 1)):
        won, text = first_case(count, passes)
        report(kind, f"one message, y0 and {count} hashed vectors of B, {passes} passed replays: {text}", won)
won, text = first_case(1, 3, pinned=True)
report("control", f"the piece of A is pinned, so the signer lies outside the class: {text}", won)
for count in (1, 2, 4):
    report("event", f"{count} vectors from the set-up, {count + 1} messages", second_case(count, count + 1))
    report("short", f"{count} vectors from the set-up, {count} messages", second_case(count, count))
