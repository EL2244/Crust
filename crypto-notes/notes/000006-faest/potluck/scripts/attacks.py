#!/usr/bin/env python3
"""Runs the attacks in the paper's tables of dropped rules and of faults.

Each attack on a weakened protocol is also run on the full protocol, where it must fail. An
attack that costs 2^64 or more runs with a shortened hash or key, as its line says. All
randomness is seeded, so the output is always the same. It takes about three minutes on
four cores if the 'cryptography' package is installed.
"""
import contextlib
import dataclasses
import itertools
import math
import random
from multiprocessing import Pool
from statistics import mean

from common import sponge_collisions
from protocol_model import (CORRUPT, F, Group, Refused, at, digest_of, field_mul, finish, hidden_leaves,
                            interpolate, inverse, lagrange, last_challenge, new_key, pack, presign, scale,
                            to_bytes, to_int, unpack, xor, xor_all)

EM_128F = F.PARAMETER_SETS["EM-128f"]
M1, M2 = b"first message", b"second message"
# The probability that an opening is short enough, as sampled by
# ../../faest-v3-security/python/first/estimate_padm.py.
P_OPEN = {"128s": 0.02382, "128f": 0.63991, "EM-128s": 0.03496, "EM-128f": 0.39689}


def p_admissible(name):
    return P_OPEN[name] / 2 ** F.PARAMETER_SETS[name].w_grind


@contextlib.contextmanager
def shortened(domain, bits):
    """Makes one hash function depend on its input through this many bits only."""
    full = F.shake

    def short(d, data, length):
        if d == domain:
            data = to_bytes(to_int(full(d, data, 8)) % 2**bits, 8)
        return full(d, data, length)

    F.shake = short
    try:
        yield
    finally:
        F.shake = full


def key_from_seeds(p, pk, iv, c, d, i, seeds):
    """The key, from all leaves of repetition i: w = d + c_i + u_i."""
    u_i, _ = F.convert_to_vole(p, iv, i, seeds)
    c_i = ([0] + unpack(c, p.witness_bits // 8))[i]
    k = to_bytes((to_int(d) ^ c_i ^ u_i) % 2**128, 16)
    return k if F.public_key(p, k, pk[:16]) == pk else None


def key_from_nodes(p, pk, iv, c, d, nodes):
    tree = F.Tree(p, iv, nodes, [b""] * p.tau)
    groups = [i for i, seeds in enumerate(tree.seeds) if None not in seeds]
    return groups and key_from_seeds(p, pk, iv, c, d, groups[0], tree.seeds[groups[0]])


def valid(variant, p, pk, message, signature):
    return F.verify(variant, p, pk, message, signature.encode(p))


# Rules of the protocol. Each attack returns a description of its success, or nothing.

def two_openings(session, first, second):
    pub = session.public
    if key_from_nodes(pub.p, session.group.pk, pub.iv, pub.c, pub.d, first | second):
        return "key from one session"


def signed_once(group):
    session = group.presign()
    ticket, nodes, signature = session.sign(M1)
    assert valid(F.PRIME, group.p, group.pk, M1, signature)
    return session, ticket, nodes


def ticket_from_pads(session, message, pads):
    """The ticket, from two honest signers' pads at this message and the corrupt signer's own."""
    mu = digest_of(session.group.pk, message)
    pads = pads | {CORRUPT: at(session.corrupt.s, mu)}
    return interpolate({i: xor(at(session.s_hat[i], mu), pad) for i, pad in pads.items()})


def reuse(group, rng):
    session, _, nodes = signed_once(group)
    return two_openings(session, nodes, session.sign(M2)[1])


def split_quorum(group, rng):
    session, quorum, openings = group.presign(), (2, 3, 4, 5), []
    for message, asked in ((M1, (2, 3)), (M2, (4, 5))):
        pads = {i: scale(inverse(lagrange(i, quorum)), session.signers[i].round_1(quorum, message))
                for i in asked}
        openings.append(session.open(message, ticket_from_pads(session, message, pads)))
    return two_openings(session, *openings)


def cancel_masks(group, rng):
    """The masks for {j}, {l} and {j, l} add up to the one shared with the corrupt signer."""
    session, _, nodes = signed_once(group)
    mu, pads = digest_of(group.pk, M2), {}
    for i, j, l in ((2, 3, 4), (3, 4, 5)):
        quorums = [tuple(sorted((CORRUPT, i, *others))) for others in ((j,), (l,), (j, l))]
        answers = [xor(session.signers[i].round_1(q, M2), session.corrupt.mask(i, q, mu)) for q in quorums]
        factor = xor_all(lagrange(i, q) for q in quorums)
        pads[i] = scale(inverse(factor), xor(xor(*answers[:2]), answers[2]))
    return two_openings(session, nodes, session.open(M2, ticket_from_pads(session, M2, pads)))


def two_messages_one_mask(group, rng):
    """Two answers under one mask give the difference between the pads, hence between the tickets."""
    session, ticket, nodes = signed_once(group)
    mu_1, mu_2 = digest_of(group.pk, M1), digest_of(group.pk, M2)
    pads = {CORRUPT: xor(at(session.corrupt.s, mu_1), at(session.corrupt.s, mu_2))}
    for i, quorum in ((2, (1, 2, 4)), (3, (1, 3, 5))):
        answers = [session.signers[i].round_1(quorum, message) for message in (M1, M2)]
        pads[i] = scale(inverse(lagrange(i, quorum)), xor(*answers))
    difference = interpolate({i: xor(xor(at(session.s_hat[i], mu_1), at(session.s_hat[i], mu_2)), pad)
                              for i, pad in pads.items()})
    return two_openings(session, nodes, session.open(M2, xor(ticket, difference)))


def birthday(group, rng, bits=24, searches=200):
    session = group.presign()
    pub = session.public
    if pub.a is None:
        return None
    budget = 1 + math.ceil(math.sqrt(2 * math.log(2) * 2**bits * p_admissible("EM-128f")))
    found, calls = [], []
    with shortened(F.H_CHALL_3, bits):
        for _ in range(searches):
            seen, count = {}, 0
            for _ in range(budget):
                message = rng.randbytes(16)
                counter, digest = last_challenge(F.PRIME, pub.p, pub.chall_2, pub.a, digest_of(group.pk, message))
                count += counter + 1
                if digest in seen:
                    found.append((seen[digest], message, counter))
                seen[digest] = message
            calls.append((count, len(seen) < budget))
        signed, forged, counter = found[0]
        signature = session.sign(signed)[2]
        a = pack(F.mask_coefficients(F.PRIME, digest_of(group.pk, forged), pub.a[1:]))
        forgery = dataclasses.replace(signature, a=a, ctr=to_bytes(counter, 4))
        assert valid(F.PRIME, pub.p, group.pk, forged, forgery)
    predicted = math.log2(budget / p_admissible("EM-128f"))
    return (f"forgery; ch3 cut to {bits} bits: {sum(hit for _, hit in calls)} of {searches} searches of "
            f"{budget} challenges collide, 2^{math.log2(mean(c for c, _ in calls)):.1f} hash calls each "
            f"(formula 2^{predicted:.1f})")


def other_a(group, rng):
    session, ticket, nodes = signed_once(group)
    return two_openings(session, nodes, session.open(M1, [ticket[0] ^ 1] + ticket[1:]))


def other_message(group, rng):
    session, ticket, nodes = signed_once(group)
    return two_openings(session, nodes, session.open(M2, ticket))


def other_chall_2(group, rng):
    session, ticket, nodes = signed_once(group)
    return two_openings(session, nodes, session.open(M1, ticket, chall_2=rng.randbytes(56)))


def other_counter(group, rng):
    session, ticket, nodes = signed_once(group)
    pub = session.public
    counter, _ = last_challenge(F.PRIME, pub.p, pub.chall_2, ticket[:7], digest_of(group.pk, M1))
    return two_openings(session, nodes, session.open(M1, ticket, start=counter + 1))


def last_constraints(group, session, known=bytes(16)):
    """Signs with an invalid witness and lists the possible values of the last 16 constraints.

    The opened a_0 differs from the verifier's by Delta^7 times the hash of the constraints' values.
    Those of the 16 constraints before the last are known, and all earlier ones are zero.
    """
    p, pub = group.p, session.public
    ticket, nodes, signature = session.sign(M1)
    hidden = hidden_leaves(p, signature.digest)
    tree = F.Tree(p, pub.iv, nodes, [pub.commitments[i][j] for i, j in enumerate(hidden)])
    delta, q, q_masks = F.vole_reconstruct(p, pub.iv, hidden, tree, pub.c, pub.c_mult)
    a_0 = F.owf_verify(p, group.pk, pub.chall_2, to_int(pub.d), delta, q, q_masks, ticket[1:7])
    target = field_mul(a_0 ^ ticket[0], inverse(F.powers(delta, 8)[7]))

    def hashed(data):
        return F.zk_hash(pub.chall_2, [F.combine(F.ALPHA_POWERS, byte) for byte in data])

    # Gaussian elimination over GF(2), tracking which unknown bits make up each pivot.
    pivots, kernel = {}, []

    def reduce(value, bits):
        while value and value.bit_length() in pivots:
            value, bits = xor((value, bits), pivots[value.bit_length()])
        return value, bits

    for i in range(128):
        value, bits = reduce(hashed(to_bytes(1 << i, 16)), 1 << i)
        if value:
            pivots[value.bit_length()] = value, bits
        else:
            kernel.append(bits)
    rest, solution = reduce(target ^ hashed(known + bytes(16)), 0)
    assert rest == 0
    return [to_bytes(solution ^ F.combine(kernel, choice), 16) for choice in range(2 ** len(kernel))]


INVERSE_SBOX = bytes(F.SBOX.index(byte) for byte in range(256))
DOUBLE = bytes(map(F.double_byte, range(256)))


def mix(state):
    return F.mix_columns(state, DOUBLE.__getitem__)


def unmix(state):
    return mix(mix(mix(state)))  # MixColumns has order four.


def encrypt_rounds(state, round_keys, rounds):
    for r in rounds:
        state = xor(mix(F.shift_rows(F.sub_bytes(state))), round_keys[r])
    return state


def shift_key(group, rng, bits=16, sessions=8, orders=200):
    """The search is told all but this many bits of the key, and the offsets lie in those bits."""
    x, y = F.chunks(group.pk, 16)
    round_keys = F.expand_key(x)
    targets = []
    for _ in range(sessions):
        offset = rng.randrange(1, 2**bits) << 8
        values = last_constraints(group, group.presign(shift=(offset, 0, 0)))
        targets.append({value: offset for value in values})

    def leak(k):
        forward = encrypt_rounds(xor(k, round_keys[0]), round_keys, range(1, 10))
        backward = F.inverse_shift_rows(xor(xor(k, y), round_keys[10]))
        return bytes(xor(forward, bytes(backward).translate(INVERSE_SBOX)))

    k = interpolate({i: group._shares[i] for i in (1, 2, 3)})[0]
    hint = k & ~(2**bits - 1 << 8)
    leaks = [leak(to_bytes(hint ^ guess << 8, 16)) for guess in range(2**bits)]
    means = []
    for count in (1, sessions):
        table = {value: offset for t in targets[:count] for value, offset in t.items()}
        trials = []
        for _ in range(orders):
            order = rng.sample(range(2**bits), 2**bits)
            trial, guess = next((n, g) for n, g in enumerate(order, 1) if leaks[g] in table)
            found = to_bytes(hint ^ guess << 8 ^ table[leaks[guess]], 16)
            assert F.public_key(group.p, found, x) == group.pk
            trials.append(trial)
        means.append(math.log2(mean(trials)))
    return (f"key; {bits} bits searched: 2^{means[0]:.1f} trials after 1 session, "
            f"2^{means[1]:.1f} after {sessions} (mean of {orders} orders)")


def flip_sbox_bit(group, rng):
    """Bit 0 of the first S-box output of round 7 flips, and with it the last state of the witness."""
    x = group.pk[:16]
    round_keys = F.expand_key(x)
    into_8 = bytes(mix([1] + [0] * 15))  # the difference before the S-boxes of round 8

    def fault(k):
        state = encrypt_rounds(xor(k, round_keys[0]), round_keys, range(1, 8))
        state = F.shift_rows(F.sub_bytes(xor(state, into_8)))
        return F.extend_witness(group.p, k, x)[:-16] + bytes(state)

    keys = []
    for into_10 in last_constraints(group, group.presign(fault=fault), into_8):
        out_of_9 = F.inverse_shift_rows(unmix(into_10))
        columns = []
        for column in range(4):
            # One byte of this column of the state after round 8's ShiftRows has a difference e.
            row, candidates = -column % 4, []
            for e in range(1, 256):
                into_9 = mix([e * (r == row) for r in range(4)])
                inputs = [[b for b in range(256) if F.SBOX[b] ^ F.SBOX[b ^ i] == o]
                          for i, o in zip(into_9, out_of_9[4 * column:])]
                for values in itertools.product(*inputs):
                    byte = unmix(xor(values, round_keys[8][4 * column:4 * column + 4]))[row]
                    if INVERSE_SBOX[byte] ^ INVERSE_SBOX[byte ^ e] == into_8[row]:
                        candidates.append(values)
            columns.append(candidates)
        for choice in itertools.product(*columns):
            state = sum(choice, ())
            for r in range(8, 0, -1):
                state = F.inverse_shift_rows(unmix(xor(state, round_keys[r])))
                state = bytes(state).translate(INVERSE_SBOX)
            keys.append(bytes(xor(state, round_keys[0])))
    if any(F.public_key(group.p, k, x) == group.pk for k in keys):
        return f"key from one session, among {len(keys)} candidates"


def failed_checks(group, rng):
    opened = []
    for shift in ((1, 0, 0), (0, 1, 0)):
        try:
            group.presign(shift=shift)
        except Refused as refusal:
            opened.append(refusal.args[0])
    xi, other = opened
    k = to_bytes(other ^ field_mul(xi, xi) ^ xi ^ 1, 16)
    if F.public_key(group.p, k, group.pk[:16]) == group.pk:
        return "key from two failed checks"


RULES = [
    (1, "single use", reuse),
    (2, "masks", split_quorum),
    (2, "masks cover Q", cancel_masks),
    (2, "masks cover mu", two_messages_one_mask),
    (3, "a secret", birthday),
    (4, "mac", other_a),
    (4, "mac covers a", other_a),
    (4, "mac covers mu", other_message),
    (5, "stored ch2", other_chall_2),
    (6, "own counter", other_counter),
    (7, "key check", shift_key),
    (8, "multiplication check", flip_sbox_bit),
    (9, "omega", failed_checks),
]


def run_rule(job):
    row, rule, attack = job

    def run(dropped):
        rng = random.Random(rule)
        try:
            return attack(Group(EM_128F, rng, dropped), rng)
        except Refused:
            return None

    result = run(rule)
    assert result and not run(None), rule
    return f"  row {row}, without '{rule}': {result}"


# Faults in a single signer

class Faulty:
    """A signer in which the named values stay as they were in the first signature."""

    def __init__(self, variant, name, rng, *stuck):
        self.variant, self.p, self.rng, self.stuck, self.old = variant, F.PARAMETER_SETS[name], rng, stuck, {}
        self.k, self.pk = new_key(self.p, rng)

    def keep(self, name, value):
        return self.old.setdefault(name, value) if name in self.stuck else value

    def sign(self, message, rho=None, skip=False):
        """Returns the signature and whether it is valid."""
        variant, p, pk = self.variant, self.p, self.pk
        rho = self.keep("rho", rho or self.rng.randbytes(16))
        mu = digest_of(pk, message)
        if variant == F.V3:
            r, iv_pre = self.keep("H3", F.derive_coins(variant, p, self.k, mu, rho))
        else:
            coins = self.keep("H3", F.shake(F.H_COINS, F.variant_id(p) + self.k + mu + rho, 48))
            r, iv_pre = coins[:16], F.shake(F.H_IV_PRE, coins[16:] + mu, 16)
        r, iv_pre = self.keep("r", r), self.keep("iv_pre", iv_pre)
        binding = F.derive_binding(variant, p, pk, mu)
        iv = self.keep("iv", F.shake(F.H_IV, iv_pre + binding, 16))
        pre = presign(p, pk, F.extend_witness(p, self.k, pk[:16]), r, iv_pre, binding, iv)
        start = last_challenge(variant, p, pre.chall_2, pre.a, mu)[0] + 1 if skip else 0
        signature = finish(variant, pre, pre.a, pre.nodes, mu, start)
        return signature, valid(variant, p, pk, message, signature)

    def public_iv(self, message, signature):
        binding = F.derive_binding(self.variant, self.p, self.pk, digest_of(self.pk, message))
        return F.shake(F.H_IV, signature.iv_pre + binding, 16)

    def opened(self, signature):
        revealed = F.revealed_nodes(self.p, hidden_leaves(self.p, signature.digest))
        return dict(zip(revealed, F.chunks(signature.decom[self.p.opening_bytes(0):], 16)))

    def key_from(self, message, first, second):
        """Attacks two signatures, of which the first is valid for the message."""
        nodes = self.opened(second) | self.opened(first)
        return key_from_nodes(self.p, self.pk, self.public_iv(message, first), first.c, first.d, nodes)

    def colliding_messages(self, iv_pre, count):
        """Messages with one value of H4(iv_pre || mu), and the number tried."""
        seen = {}
        for tried in itertools.count(1):
            message = self.rng.randbytes(16)
            same = seen.setdefault(F.shake(F.H_IV, iv_pre + digest_of(self.pk, message), 16), [])
            same.append(message)
            if len(same) == count:
                return same, tried


def two_signatures(variant, name, rng, stuck, expected):
    signer = Faulty(variant, name, rng, *stuck)
    (first, ok), (second, second_ok) = signer.sign(M1), signer.sign(M2)
    found = "key" if signer.key_from(M1, first, second) else "no key"
    result = f"{found} from 2 signatures, {ok + second_ok} valid"
    assert ok and result == expected
    return result


def skipped_counter(variant, name, rng):
    signer = Faulty(variant, name, rng)
    (first, ok), (second, second_ok) = signer.sign(M1, bytes(16)), signer.sign(M1, bytes(16), skip=True)
    assert ok and second_ok and signer.key_from(M1, first, second)
    return "key from 2 signatures, 2 valid"


def offline_collision(variant, name, rng, stuck, bits=24):
    with shortened(F.H_IV, bits):
        signer = Faulty(variant, name, rng, *stuck)
        (one, other), tried = signer.colliding_messages(signer.sign(M1)[0].iv_pre, 2)
        (first, ok), (second, second_ok) = signer.sign(one), signer.sign(other)
        assert ok and second_ok and signer.key_from(one, first, second)
    return f"key from 3 valid signatures; H4 cut to {bits} bits: {tried} hashes"


def online_collision(variant, name, rng, bits=8):
    with shortened(F.H_IV_PRE, bits):
        signer, seen = Faulty(variant, name, rng, "H3"), {}
        while True:
            message = rng.randbytes(16)
            signature, ok = signer.sign(message)
            assert ok
            if signature.iv_pre in seen:
                assert signer.key_from(message, signature, seen[signature.iv_pre])
                return f"key; H7 cut to {bits} bits: {len(seen) + 1} valid signatures"
            seen[signature.iv_pre] = signature


def many_targets(variant, name, rng, stuck, messages, bits=14, count=15, orders=20):
    """Leaf keys have this many bits. Each group and each order of guesses is one experiment."""
    full, p, note = F.prg, F.PARAMETER_SETS[name], ""

    def short(seed, iv, tweak, length):
        if tweak >= p.leaves - 1 and tweak != 2**31 - 1:
            seed = to_bytes(to_int(seed) % 2**bits, 16)
        return full(seed, iv, tweak, length)

    with contextlib.ExitStack() as stack:
        F.prg = short
        stack.callback(setattr, F, "prg", full)
        signer = Faulty(variant, name, rng, *stuck)
        if messages == "same":
            messages = [M1] * count
        elif variant == F.V3:
            stack.enter_context(shortened(F.H_IV, 12))
            messages, tried = signer.colliding_messages(signer.sign(M1)[0].iv_pre, count)
            note = f", after {tried} hashes with H4 cut to 12 bits"
        else:
            messages = [rng.randbytes(16) for _ in range(count)]
        signed = [signer.sign(message) for message in messages]
        assert all(ok for _, ok in signed)
        # One guess tests the signatures that share the first one's iv.
        iv = signer.public_iv(messages[0], signed[0][0])
        targets = [s for m, (s, _) in zip(messages, signed) if signer.public_iv(m, s) == iv]
        guesses = []
        for i in range(p.tau):
            table = {F.chunks(s.decom, 32)[i]: s for s in targets}
            hits = {g: table[com] for g in range(2**bits)
                    if (com := full(to_bytes(g, 16), iv, p.leaves - 1 + i, 32)) in table}
            for _ in range(orders):
                order = rng.sample(range(2**bits), 2**bits)
                guesses.append(next(n for n, g in enumerate(order, 1) if g in hits))
            guess, s = next(iter(hits.items()))
            seeds = F.Tree(p, iv, signer.opened(s), [b""] * p.tau).seeds[i]
            seeds[seeds.index(None)] = to_bytes(guess, 16)
            assert key_from_seeds(p, signer.pk, iv, s.c, s.d, i, seeds)
    return f"key; leaf keys cut to {bits} bits, N = {count}: 2^{math.log2(mean(guesses)):.1f} guesses{note}"


KEY, NO_KEY = "key from 2 signatures, 2 valid", "no key from 2 signatures, 2 valid"
ONE_INVALID = "key from 2 signatures, 1 valid"
FAULTS = [
    *((stuck, variant, name, two_signatures, (stuck.split(", "), expected))
      for name in ("128f", "EM-128f")
      for stuck, results in (("rho", (NO_KEY, NO_KEY)), ("H3", (NO_KEY, NO_KEY)),
                             ("r, iv_pre", (NO_KEY, KEY)), ("r, iv", (ONE_INVALID, ONE_INVALID)))
      for variant, expected in zip(F.VARIANTS, results)),
    *(("nothing, one counter skipped", variant, name, skipped_counter, ())
      for name in ("128f", "EM-128f") for variant in F.VARIANTS),
    ("H3", F.V3, "EM-128f", offline_collision, (["H3"],)),
    ("r, iv_pre", F.V3, "EM-128f", offline_collision, (["r", "iv_pre"],)),
    ("H3", F.PRIME, "EM-128f", online_collision, ()),
    *((title, variant, "EM-128f", many_targets, (stuck, messages))
      for title, stuck, messages in (("nothing", [], "same"), ("iv_pre, one message", ["iv_pre"], "same"),
                                     ("iv_pre, N messages", ["iv_pre"], "different"))
      for variant in F.VARIANTS),
]


def sponge_collision(rng, calls, size):
    """A birthday search on the digest of a sponge with SHAKE's padding, a rate of 8 bytes, and this capacity and output.

    A message that fills the block with its domain byte and padding gives a digest and an inner state in one call.
    """
    table, pk, domain = {}, rng.randbytes(2), b"\x08"

    def permute(outer, inner):  # A random function: at these sizes its outputs do not repeat.
        return table.setdefault((outer, inner), (rng.getrandbits(64), rng.getrandbits(size)))

    def digest(message):
        data = bytearray(pk + message + domain + b"\x1f")
        data += bytes(-len(data) % 8)
        data[-1] |= 0x80
        outer = inner = 0
        for i in range(0, len(data), 8):
            outer, inner = permute(outer ^ to_int(bytes(data[i:i + 8])), inner)
        return outer % 2**size

    tail, by_digest, by_inner = domain + b"\x9f", {}, {}
    for _ in range(calls):
        message = rng.randbytes(4)
        outer, inner = permute(to_int(pk + message + tail), 0)
        other = by_digest.setdefault(outer % 2**size, message)
        if other != message:
            pair = message, other
        else:
            other, other_outer = by_inner.setdefault(inner, (message, outer))
            # The next block cancels the difference of the outer parts.
            pair = message + tail + to_bytes(outer ^ other_outer, 8), other + tail + bytes(8)
        if pair[0] != pair[1]:
            assert digest(pair[0]) == digest(pair[1])
            return True
    return False


def sponge_rate(calls=32, size=12, runs=4000):
    rng = random.Random("sponge")
    rate = mean(sponge_collision(rng, calls, size) for _ in range(runs))
    output_only, value = calls**2 / 2 ** (size + 1), float(sponge_collisions(calls, size, size))
    assert output_only < rate <= value
    return f"  {calls} calls, {size} bits: {rate:.3f} of {runs} searches succeed; the value is {value}, of which {output_only} for the output"


def run_fault(job):
    title, variant, name, attack, arguments = job
    rng = random.Random(f"{title} {variant} {name} {attack.__name__}")
    return f"  {variant:5} {name:7} stuck: {title}: {attack(variant, name, rng, *arguments)}"


if __name__ == "__main__":
    print("Hash calls for the birthday search to succeed with probability 1/2; order of the quantum search and its table;")
    print("hash calls in the searches for the counters of 2^32 signatures")
    for name in P_OPEN:
        p = p_admissible(name)
        calls = math.sqrt(2 * math.log(2) * 2**128 / p)
        quantum, table = (128 - math.log2(p)) / 3, (128 + 2 * math.log2(p)) / 3
        print(f"  {name:7} log2(1/p_adm) = {-math.log2(p):.2f}, 2^{math.log2(calls):.1f} calls; "
              f"2^{quantum:.1f} and 2^{table:.1f}; 2^{32 - math.log2(p):.1f}")
    print("Collisions in a sponge whose capacity is the length of its output")
    print(sponge_rate())
    with Pool(4) as pool:
        print("Dropped rules (EM-128f, 3-of-5); each attack fails on the full protocol")
        for line in pool.imap(run_rule, RULES):
            print(line, flush=True)
        print("Faults (v3 is FAEST, prime is FAEST')")
        for line in pool.imap(run_fault, FAULTS):
            print(line, flush=True)
