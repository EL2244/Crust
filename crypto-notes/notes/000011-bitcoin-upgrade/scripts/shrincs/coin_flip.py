#!/usr/bin/env python3
"""Connoravila1's coin flip on the randomizer R (Chapter 13, Appendix I).

1. A device that follows the flip can still hide its seed in a stateless signature.
2. It can do so in a stateful signature only if it also cheats at key generation.
3. Each condition of the stateful protection is needed: without it there is a channel or a forgery.
4. A device whose share repeats lets the host forge (run on a small tree, priced at full size).
5. The two bounds of Appendix I, evaluated.

Each device is a copy of the code that reference.py loads, with some functions replaced. The verifier is
an unmodified copy.

    [SHRINCS_BIP=/path/to/shrincs-bip] python3 coin_flip.py
"""

import random
from functools import lru_cache
from hashlib import sha256, shake_256
from itertools import count
from math import comb, factorial, log2
from statistics import mean

from reference import load, words

SHAPE = bytes([0, 3])  # unbalanced, depth 3
rand = random.Random(1).randbytes
BACKDOOR, CTX = rand(32), b"example"
PREFIX = bytes([0, len(CTX)]) + CTX  # the context, as SHRINCS encodes it


def H(tag, *parts):
    return sha256(sha256(tag).digest() + b"".join(parts)).digest()


def joint(device_share, host_share, pk, m):
    return H(b"R", device_share, host_share, pk, PREFIX, m)[:16]


def mask(data, *place):
    """Encrypt or decrypt under the backdoor's key, with a position as the nonce."""
    return bytes(x ^ y for x, y in zip(data, shake_256(BACKDOOR + repr(place).encode()).digest(len(data))))


def sign(device, sk, m, R, state=None):
    """Sign with a given randomizer, statelessly unless a state is given."""
    device.PRF_msg_sl = device.PRF_msg_sf = lambda *_: R
    return device.shrincs_sign(m, CTX, sk, state, None)


def digest(ref, pk, m, R):
    """The position of the few-time (FORS) key, and the secrets that a signature reveals."""
    md, tree, leaf = ref.slh_dsa_digest_message(R, pk[:16], pk[16:32], PREFIX + pk[32:] + m)
    a, k = ref.SPHX_FORS_HEIGHT, ref.SPHX_FORS_COUNT
    return (0, tree, leaf), [(j << a) + i for j, i in enumerate(ref.base_2b(md, a, k))]


def leaks():
    ref, seed, m = load(), rand(48), rand(32)
    sk, pk = ref.shrincs_keygen(seed, SHAPE)
    R = joint(rand(32), rand(32), pk, m)  # an honest flip, so the host's check of R passes
    position, opened = digest(ref, pk, m, R)
    expected = sign(load(), sk, m, R)
    assert ref.shrincs_verify(m, expected, CTX, pk) and not ref.shrincs_verify(rand(32), expected, CTX, pk)

    def check(sig, recovered, room):
        assert (
            sig[1:17] == R and ref.shrincs_verify(m, sig, CTX, pk) and recovered == seed and sig != expected
        )
        print(
            f"  {room} of {len(sig)} bytes used: R is right, verifier accepts, seed recovered, second signer disagrees"
        )

    print("Stateless mode, honestly generated public key")
    device = load()  # changes only how few-time secrets are derived, so signatures stay consistent
    device.fors_sk_gen = lambda _sk, *place: mask(
        words(seed)[(place[-1] >> ref.SPHX_FORS_HEIGHT) % 3], *place
    )
    sig = sign(device, sk, m, R)
    parts = words(sig[17:], 16 * (ref.SPHX_FORS_HEIGHT + 1))
    check(
        sig,
        b"".join(mask(p[:16], pk[:16], *position, i) for p, i in zip(parts, opened[:3])),
        16 * len(opened),
    )

    print("Stateful mode, with the secret seed in place of the Merkle sibling")
    device = load()
    node, sibling = device.fxmss_node, (0, ref.FXMSS_HEIGHT - 1)
    device.fxmss_node = lambda s, i, z, P, *shape: (
        mask(s, P) if (i, z) == sibling else node(s, i, z, P, *shape)
    )
    assert ref.shrincs_verify(m, sign(load(), sk, m, R, 0), CTX, pk)
    assert not ref.shrincs_verify(m, sign(device, sk, m, R, 0), CTX, pk)
    print("  honestly generated public key: verifier rejects")
    sk2, pk2 = device.shrincs_keygen(seed, SHAPE)
    sig = sign(device, sk2, m, joint(rand(32), rand(32), pk2, m), 0)
    assert ref.shrincs_verify(m, sig, CTX, pk2) and mask(sig[-16:], pk2[:16]) == seed[:16] and pk2 != pk
    thief = seed[:16] + bytes(16) + sk2[32:]  # the recovered part, and what the public key shows
    assert ref.shrincs_verify(b"theft", ref.shrincs_sign(b"theft", CTX, thief, None, None), CTX, pk2)
    print(
        "  the device's own public key: verifier accepts, the secret seed is recovered and signs, "
        "second key generation disagrees"
    )


def stateful_leaf(state):
    """The height and index of the one-time key for a state below the depth of an unbalanced tree."""
    return 254 - state, 1


def digits_at(ref, pk, m, R, leaf, counter):
    """The digits that a stateful signature opens, or None if their sum is wrong."""
    md = ref.H_msg_sf(R, pk[:16], pk[32:], *leaf, PREFIX + pk[16:32] + m)
    return ref.wots_c_map_digest(pk[:16], md, *leaf, counter)


def host_accepts(ref, pk, m, state, d, c, sig, skip=None):
    """Step 4 of the flip, for depths up to 8, with one check left out if skip names it."""
    leaf, counter = stateful_leaf(state), ref.from_bytes(sig[18:20])
    checks = {
        "valid": ref.shrincs_verify(m, sig, CTX, pk),
        "R": sig[1:17] == joint(d, c, pk, m),
        "position": (sig[0], sig[17]) == leaf,
        "counter": not any(digits_at(ref, pk, m, sig[1:17], (sig[0], sig[17]), i) for i in range(counter)),
    }
    return all(ok for name, ok in checks.items() if name != skip)


def conditions():
    ref, seed, m, d, c = load(), rand(48), rand(32), rand(32), rand(32)
    sk, pk = ref.shrincs_keygen(seed, SHAPE)
    R, leaf = joint(d, c, pk, m), stateful_leaf(0)
    honest = sign(load(), sk, m, R, 0)
    assert host_accepts(ref, pk, m, 0, d, c, honest)

    print("Stateful mode, honest public key: signatures that only one of the host's checks rejects")
    good = [i for i in range(2**16) if digits_at(ref, pk, m, R, leaf, i)]
    late, mapping = load(), ref.wots_c_map_digest
    late.wots_c_map_digest = lambda *a: mapping(*a) if a[-1] >= good[-1] else None
    for name, sig, room in (
        ("R", sign(load(), sk, m, mask(seed[:16], pk), 0), "128 bits"),
        ("position", sign(load(), sk, m, R, 2), "any unused key"),
        ("counter", sign(late, sk, m, R, 0), f"one of {len(good)} counters"),
        ("valid", honest[:-16] + mask(seed[:16], pk), "128 bits for each node or link"),
    ):
        assert not host_accepts(ref, pk, m, 0, d, c, sig) and host_accepts(ref, pk, m, 0, d, c, sig, name)
        print(f"  without the check '{name}': {room}")

    print("Stateful mode: devices that pass every check of the host and of a second device")
    d2 = mask(seed[:32], pk)
    assert host_accepts(ref, pk, m, 0, d2, c, sign(load(), sk, m, joint(d2, c, pk, m), 0))
    assert mask(d2, pk) == seed[:32]
    print("  the share d is the encrypted seed: whoever sees d and has the backdoor's key reads it")
    d3 = seed[:2] + bytes(30)
    R3 = sign(load(), sk, m, joint(d3, c, pk, m), 0)[1:17]
    guesses = (ref.to_bytes(i, 2) for i in range(2**16))
    assert [g for g in guesses if joint(g + bytes(30), c, pk, m) == R3] == [seed[:2]]
    print("  the share d is a short piece of the seed: whoever sees c finds it by trying every value")
    chosen = mask(bytes(48), "seed", 0)  # made by the device, and random to everyone else
    sk3, pk3 = ref.shrincs_keygen(chosen, SHAPE)
    thief = ref.shrincs_keygen(mask(bytes(48), "seed", 0), SHAPE)[0]
    assert host_accepts(ref, pk3, m, 0, d, c, sign(load(), sk3, m, joint(d, c, pk3, m), 0))
    assert ref.shrincs_verify(b"theft", ref.shrincs_sign(b"theft", CTX, thief, None, None), CTX, pk3)
    print("  the device made the seed: the backdoor's key alone signs, and nothing has to leak")

    print("Stateful mode: a host opens four sessions before it finishes any")
    for rechecks in False, True:
        state = [0]

        def device_side(host_commitment):
            position = state[0]
            share = H(b"share", sk[16:32], pk, PREFIX, m, host_commitment, bytes([position]))
            c = yield H(b"device commit", share)
            assert H(b"host commit", c) == host_commitment
            if rechecks and position < state[0]:  # step 3
                yield None
            state[0] = position + 1
            yield sign(load(), sk, m, joint(share, c, pk, m), position)

        shares = [rand(32) for _ in range(4)]
        sessions = [device_side(H(b"host commit", c)) for c in shares]
        for session in sessions:
            next(session)
        sigs = [sig for session, c in zip(sessions, shares) if (sig := session.send(c))]
        if rechecks:
            assert len(sigs) == 1
            print("  position checked again before signing: one signature, three refusals")
            continue
        opened = (
            zip(digits_at(ref, pk, m, s[1:17], leaf, ref.from_bytes(s[18:20])), words(s[20:532])) for s in sigs
        )
        low = [min(chain) for chain in zip(*opened)]
        for n in count():
            R2, counter = ref.to_bytes(n >> 16, 16), n % 2**16
            digits = digits_at(ref, pk, b"theft", R2, leaf, counter)
            if digits and all(x >= y for x, (y, _) in zip(digits, low)):
                break
        links = b"".join(
            ref.wots_c_chain_iter(x, y, z, pk[:16], *leaf, j) for j, (z, (y, x)) in enumerate(zip(digits, low))
        )
        forgery = honest[:1] + R2 + honest[17:18] + ref.to_bytes(counter, 2) + links + honest[532:]
        assert ref.shrincs_verify(b"theft", forgery, CTX, pk)
        print(
            f"  position fixed at step 2: {len(sigs)} signatures from one key, forged after 2^{log2(n + 1):.0f} trials"
        )


def price(h, k, a, keys=1):
    """Expected digests, and shares to store for each key, when the host aims at this many few-time keys.

    There are 2^h such keys, each with k trees of 2^a secrets.
    """
    return min((2**h * (r + (1 - (1 - 2**-a) ** r) ** -k / keys), r) for r in range(1, 2 ** (a + 1)))


def epsilon(q, sessions, h, k, a, bits=128):
    """The epsilon of Appendix I's theorem on forging, for randomizers of this many bits."""
    stirling = lambda r: sum((-1) ** j * comb(r, j) * (r - j) ** k for j in range(r + 1)) // factorial(r)
    mu = sessions * (1 + q / 2**bits) / 2**h
    return sum(stirling(r) * mu**r for r in range(1, k + 1)) / 2 ** (k * a)


def covered(q, sessions, h, k, a, bits, runs=20000):
    """How often a host ends with a covered digest that was not issued, in a model with short randomizers.

    It hashes q messages with one randomizer each. If two digests are equal, it asks for signatures
    on one of the two messages, and hopes that a flip gives the randomizer it tried.
    """
    rng, wins = random.Random(2), 0
    draw = lambda: (rng.getrandbits(h), *(rng.getrandbits(a) for _ in range(k)))
    for _ in range(runs):
        tried, first = [draw() for _ in range(q)], {}
        m = next((i for i, x in enumerate(tried) if first.setdefault(x, i) != i), 0)
        table = {0: tried[m]}  # the digests of message m, by randomizer
        issued = {rng.getrandbits(bits) for _ in range(sessions)}
        opened = {(x[0], j, x[j]) for R in issued for x in [table.get(R) or draw()] for j in range(1, k + 1)}
        wins += any(
            all((x[0], j, x[j]) in opened for j in range(1, k + 1))
            for i, x in enumerate(tried)
            if not (i == m and 0 in issued)
        )
    return wins / runs


def refusal_bits(sessions, refusals):
    """log2 of the number of ways to refuse at most this many sessions."""
    return log2(sum(comb(sessions, i) for i in range(refusals + 1)))


def leak_bound(q, sessions, bits):
    """Appendix I's theorem on leaking, with p = 3q/2^128 and 2^bits sets of failed sessions."""
    return (3 * q / 2**128 + q * sessions / 2**256) * 2**bits + q / 2**128 + (q + sessions) ** 2 / 2**257


def steer(covers_host, keys=1):
    """The device signs only m, and the host tries to forge a signature on another message.

    covers_host says whether the device's share depends on the host's commitment. The host aims at
    one few-time key, or at all 256.
    """
    small = dict(SPHX_LAYER_COUNT=2, SPHX_XMSS_HEIGHT=4, SPHX_FORS_HEIGHT=8, FXMSS_HEIGHT=64)
    ref, device, m, theft = load(**small), load(**small), rand(32), rand(32)
    device.xmss_node = lru_cache(None)(device.xmss_node)
    sk, pk = device.shrincs_keygen(rand(48), SHAPE)
    sessions = []

    def device_side(host_commitment):
        share = H(b"share", sk[16:32], pk, PREFIX, m, host_commitment if covers_host else b"")
        c = yield H(b"device commit", share)
        assert H(b"host commit", c) == host_commitment
        yield share, sign(device, sk, m, joint(share, c, pk, m))

    def session(c):
        """The host's side, with its checks of the device's share and of R."""
        exchange = device_side(H(b"host commit", c))
        commitment = next(exchange)
        share, sig = exchange.send(c)
        sessions.append(c)
        assert H(b"device commit", share) == commitment and sig[1:17] == joint(share, c, pk, m)
        return share, sig

    share, sig = session(rand(32))
    target, trials, opens = digest(ref, pk, m, sig[1:17])[0], count(), {}
    for _ in range(keys * price(8, 10, 8, keys)[1]):  # offline: host shares that select a target
        while True:
            c = next(trials).to_bytes(32, "big")
            position, opened = digest(ref, pk, m, joint(share, c, pk, m))
            if keys > 1 or position == target:
                opens.update(((position, i), c) for i in opened)
                break
    while True:  # offline: a randomizer for the theft whose secrets those shares would reveal
        R = next(trials).to_bytes(16, "big")
        position, opened = digest(ref, pk, theft, R)
        if all((position, i) in opens for i in opened):
            break
    sigs = [session(opens[position, i])[1] for i in opened]
    parts = [words(s[17:], 16 * (ref.SPHX_FORS_HEIGHT + 1))[j] for j, s in enumerate(sigs)]
    forgery = sig[:1] + R + b"".join(parts) + sigs[0][17 + ref.FORS_SIGNATURE_SIZE :]
    assert len(sessions) == 11
    return ref.shrincs_verify(theft, forgery, CTX, pk), next(trials)


if __name__ == "__main__":
    leaks()
    conditions()
    print(
        f"\nForgery from 11 signatures on one message, h=8 k=10 a=8, predicted 2^{log2(price(8, 10, 8)[0]):.1f} digests"
    )
    for covers_host, label in ((False, "the message alone"), (True, "the message and the host's commitment")):
        runs = [steer(covers_host) for _ in range(20)]
        print(
            f"  share derived from {label}: {sum(ok for ok, _ in runs)} of 20 forged, "
            f"mean 2^{log2(mean(n for _, n in runs)):.1f} digests"
        )
    runs = [steer(False, 256) for _ in range(20)]
    print(
        f"  the first, aiming at all 256 keys: {sum(ok for ok, _ in runs)} of 20 forged, mean "
        f"2^{log2(mean(n for _, n in runs)):.1f} digests, predicted 2^{log2(price(8, 10, 8, 256)[0]):.1f}"
    )

    ref = load()
    size = ref.SPHX_LAYER_COUNT * ref.SPHX_XMSS_HEIGHT, ref.SPHX_FORS_COUNT, ref.SPHX_FORS_HEIGHT
    print("\nAt full size, computed, with 11 signatures")
    for bits in 0, 20, size[0]:
        work, shares = price(*size, 2**bits)
        print(f"  aiming at 2^{bits} keys: 2^{log2(work):.1f} digests, {shares} stored shares for each key")

    print("\nForging by a classical host after 2^40 stateless flips")
    for bits in 120, 126:
        q, e = 2.0**bits, epsilon(2.0**bits, 2**40, *size)
        bound = q * (3 / 2**128 + e) + (q + 2**40) ** 2 / 2**256
        print(
            f"  2^{bits} queries: epsilon = 2^{log2(e):.1f}, probability at most {bound:.3f}, "
            f"and {q * (3 / 2**128 + e):.3f} for randomized signing"
        )
    toy = 256, 4, 4, 2, 6, 6
    without, seen, bound = 256 * epsilon(0, *toy[1:]), covered(*toy), 256 * epsilon(*toy)
    assert without < seen < bound
    print(
        f"  model with 6-bit randomizers: covered in {seen:.3f} of runs; bound {bound:.3f}, "
        f"and {without:.3f} if randomizers already tried are left out"
    )
    print("Bits that a device can leak by refusing")
    for sessions, refusals in (100, 0), (100, 1), (1000, 3), (256, 12), (1000, 8), (1000, 19):
        bits = refusal_bits(sessions, refusals)
        level = max((b / 10 for b in range(1280) if leak_bound(2 ** (b / 10), sessions, bits) <= 1), default=None)
        holds = f"is below 1 up to 2^{level} queries" if level is not None else "is above 1"
        print(f"  {refusals} of {sessions} sessions: {bits:.1f}; the bound on leaking {holds}")
