"""What a decryption share gives away when one rule is dropped (proofs/under-encryption.md, sections 1 and 2).

Run: python3 attacks-decryption-noise.py   (about a minute)
Models: threshold decryption for 3 of 5 on the ring, keys and dealer of _verglas_gate.py. Parties 3 and 4 are corrupt.
Signer i answers on a ciphertext (b, a) with all coefficients of L_i a sk_i plus its own noise of deviation 2^60,
modulo Q. One honest signer stands beside two corrupt ones, who would know its pad, so pads are left out. The
evaluation is ideal and gives the same ciphertext for the same name.
1. "own ciphertext": the signer takes a from the request. The halves 1 and 2^64 over L_1 show its share in two answers.
2. "own noise", with noise inside: the evaluation puts the noise into the ciphertext, and the signer adds none. Its
   answer divided by a is its share.
3. "own noise", with dealt noise: the noise is dealt ahead as a sharing, and a log names the draw for each ciphertext.
   On a fork the two logs give one draw to two ciphertexts. Party 1 spends it on a and party 2 on a', each once, and
   the two sums differ by (a - a') sk.
4. "reduce first", in a form that rounds answers to multiples of 2^59: the signer rounds and then reduces. Q is odd,
   so the low bits show if the reduction moved the value, and with them the sign of the exact share x. This is a bit
   on the error e of the ciphertext only where x lies near Q/2, which chance does not bring. The play takes two
   premises that let the adversary aim: a refresh by sharings of zero in which a corrupt dealer deals last, and a
   ciphertext that opens again after each refresh. The dealer puts x at Q/2 + e - tau at all coefficients, the sign
   tells if e > tau, bisection gives e, and sk = (phase - b) / a.
With sk the adversary decrypts x and u of eleven public attempts, solves for s1 and signs a fresh message.
Controls: each move under all rules, dealt noise on one log, and play 4 with a dealer that does not aim.
"""
import numpy as np

import _mldsa65 as ml
from _verglas_gate import *

HALF, CUT = BIG // 2, 59
centred = lambda v: (v + HALF) % BIG - HALF
integers = lambda a: np.array(crt(intt(a)), dtype=object)
transform = lambda v: ntt(residues(v))
over = lambda a: np.array([ml.inverse(row, p) for row, p in zip(a, PRIMES)])


def noise(rng):
    return np.array([(int(g) << 20) + int(low) for g, low in zip(rng.normal(0, 2.0**40, RING), rng.integers(0, 1 << 20, RING))], dtype=object)


class Log:
    """Gives each new name the next draw."""

    def __init__(self):
        self.names = []

    def draw(self, name):
        self.names += [name] * (name not in self.names)
        return self.names.index(name)


class Opener:
    """An honest holder of a share."""

    def __init__(self, secret, evaluate, dropped, dealt, log, rounds):
        self.secret, self.evaluate, self.dropped, self.dealt, self.log, self.rounds = dict(secret), evaluate, dropped, dealt, log, rounds
        self.rng = np.random.default_rng([9, secret["id"]])

    def answer(self, signers, name, offered=None):
        share = (offered if "own ciphertext" in self.dropped else self.evaluate(name)[1]) * self.secret["sk"] % COL
        if self.dealt:
            share = share + self.dealt.pop(self.log.draw(name))  # a draw is spent once
        x = centred(integers(share % COL * weight(self.secret["id"], signers) % COL))
        x = x + (0 if "own noise" in self.dropped else noise(self.rng))
        nearest = lambda v: (v + (1 << CUT - 1) >> CUT) << CUT if self.rounds else v
        return centred(nearest(x)) if "reduce first" in self.dropped else nearest(centred(x))

    def zero_sharing(self):
        first, second = (np.array([self.rng.integers(0, p, RING) for p in PRIMES]) for _ in range(2))
        return {i: (first * i + second * i * i) % COL for i in range(1, 6)}

    def refresh(self, points):
        self.secret["sk"] = (self.secret["sk"] + sum(points)) % COL


def start(seed, dropped, inside=False, dealt=False, fork=False, rounds=False):
    world, made, logs = World(seed, 3, 5), {}, [Log(), Log()]

    def evaluate(name):
        if name not in made:
            b, a = world.encrypt(spread(world.rng.integers(0, PLAIN, 256)))
            made[name] = (b + (transform(noise(world.rng)) if inside else 0)) % COL, a
        return made[name]
    draws = [world.share(transform(noise(world.rng)), 3, 5) for _ in range(2 * dealt)]
    honest = {i: Opener(world.deal(i), evaluate, dropped, {k: d[i] for k, d in enumerate(draws)}, logs[fork and i == 2], rounds) for i in (1, 2, 5)}
    corrupt = {i: world.deal(i) | dict(dealt=[d[i] for d in draws]) for i in (3, 4)}
    return world, evaluate, honest, corrupt, logs


def small(key):
    return ml.centre(intt(key % COL)[0], PRIMES[0])


def with_share(world, share, corrupt):
    print(f"  the share of party 1 is {'found' if (share == world.deal(1)['sk']).all() else 'not found'}")
    return world, small(share * weight(1, [1, 3, 4]) % COL + sum(corrupt[i]["sk"] * weight(i, [1, 3, 4]) % COL for i in (3, 4)))


def chosen(dropped):
    world, _, honest, corrupt, _ = start(1, dropped)
    signers, share = [1, 3, 4], np.zeros(RING, dtype=object)
    for shift in (0, 64):
        seen = honest[1].answer(signers, "m", monomial(1 << shift, 0) * over(weight(1, signers)) % COL)
        share = share + (centred(seen - (share << shift)) + (1 << shift >> 1) >> shift)
    return with_share(world, transform(share), corrupt)


def inside(dropped):
    world, evaluate, honest, corrupt, _ = start(4, dropped, inside=True)
    return with_share(world, transform(honest[1].answer([1, 3, 4], "m")) * over(evaluate("m")[1] * weight(1, [1, 3, 4]) % COL) % COL, corrupt)


def two_openings(dropped, fork):
    world, evaluate, honest, corrupt, logs = start(2, dropped, dealt=True, fork=fork)
    sums = []
    for party, name in ((1, "m"), (2, "m'")):
        signers, seen = [party, 3, 4], honest[party].answer([party, 3, 4], name)
        draw = logs[fork and party == 2].draw(name)  # logs are public
        sums.append(transform(seen) + sum((evaluate(name)[1] * corrupt[i]["sk"] + corrupt[i]["dealt"][draw]) % COL * weight(i, signers) % COL for i in (3, 4)))
    return world, small((sums[0] - sums[1]) % COL * over((evaluate("m")[1] - evaluate("m'")[1]) % COL))


def steered(dropped, aim=True):
    world, evaluate, honest, corrupt, _ = start(3, dropped, rounds=True)
    signers, (b, a) = [1, 3, 4], evaluate("m")
    own = {i: corrupt[i]["sk"] for i in (3, 4)}
    rest = lambda: integers((b + sum(a * own[i] % COL * weight(i, signers) for i in (3, 4))) % COL)
    opened = (honest[1].answer(signers, "m") + rest()) % BIG
    plain = np.array([((v * PLAIN + HALF) // BIG % PLAIN * BIG + PLAIN // 2) // PLAIN for v in opened], dtype=object)
    low, high, turns, moved = np.full(RING, -1 << 17, dtype=object), np.full(RING, 1 << 17, dtype=object), 0, 0
    while (high - low > 1).any():  # low < e <= high
        tau = (low + high) // 2
        dealt = [honest[i].zero_sharing() for i in (1, 2, 5)]
        own = {i: (own[i] + sum(d[i] for d in dealt)) % COL for i in (3, 4)}  # only the points at 3 and 4 are read
        # Now x = plain + e - rest. A sharing g of zero with g(3) = 0 moves rest by a L_4 g(4), and so x by its negative.
        at_4 = transform(plain - rest() - HALF + tau) * over(a * weight(4, signers) % COL) % COL * aim
        last = {i: at_4 * (i * (i - 3) * over(np.full((5, 1), 4)) % COL) % COL for i in range(1, 6)}
        own[4] = (own[4] + last[4]) % COL
        for i in honest:
            honest[i].refresh([d[i] for d in dealt] + [last[i]])
        seen = honest[1].answer(signers, "m")
        even = np.array([o % (1 << CUT) == 0 for o in seen])
        positive = (seen > 0) == even
        low, high, turns, moved = np.where(positive, low, tau), np.where(positive, tau, high), turns + 1, moved + int((~even).sum())
    error = centred(integers((b + a * world.sk_hat) % COL) - plain)  # for the judge alone
    print(f"  {turns} refreshes, {moved} of {turns * RING} values show a reduction, errors read truly at {int((high == error).sum())} of {RING} coefficients")
    return world, small((transform(plain + high) - b) % COL * over(a))


def judge(world, sk):
    s1 = signing_key(sk, [world.attempt(with_nonce=True) for _ in range(11)])
    return bool((sk == world.sk).all()) and ml.forges(world.key.pk, s1, np.random.default_rng(5))


ml.report("event", "1. own ciphertext dropped, two answers: sk, s1 and a forgery", judge(*chosen(("own ciphertext",))))
ml.report("control", "1. the same requests under all rules", judge(*chosen(())))
ml.report("event", "2. own noise dropped, noise inside, one answer: sk, s1 and a forgery", judge(*inside(("own noise",))))
ml.report("control", "2. the same request under all rules", judge(*inside(())))
ml.report("event", "3. own noise dropped, dealt noise, two logs: sk, s1 and a forgery", judge(*two_openings(("own noise",), True)))
ml.report("control", "3. own noise dropped, dealt noise, one log", judge(*two_openings(("own noise",), False)))
ml.report("control", "3. own noise beside dealt noise, two logs", judge(*two_openings((), True)))
ml.report("event", "4. reduce first dropped, aimed refreshes: sk, s1 and a forgery", judge(*steered(("reduce first",))))
ml.report("control", "4. reduce first dropped, refreshes with no aim", judge(*steered(("reduce first",), aim=False)))
ml.report("control", "4. aimed refreshes under all rules", judge(*steered(())))
