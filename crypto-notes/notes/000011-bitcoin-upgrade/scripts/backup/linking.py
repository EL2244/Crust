#!/usr/bin/env python3
"""What an observer can link, for several ways of building an address (Chapter 4, Appendix C).

    python3 linking.py    (under a minute)

Five wallets make 50 ECC spends each, from distinct addresses. The observer sees each spend's EC key and
the hash of its backup leaf. Then the first wallet spends one more address, through its backup leaf.
Last come two weaker tweaks, and the proposition's bounds beside a search for salts.
"""

from collections import Counter
from hashlib import sha256
from math import log2, pi

from wallet import CHECKSIG, ORDER, PQC_LEAF, SHRINCS_KEY, BackupLeaf, Descriptor, Device
from wallet import ec_tweak, leaf_hash, position, push, scalar, schnorr

HYBRID_KEY = b"\x03"
POSITIONS = [position(i, change) for i in range(25) for change in (False, True)]
DEVICES = [Device(bytes([i]) * 32) for i in range(1, 6)]
WALLETS = [Descriptor(1, [device.export]) for device in DEVICES]


def plain(key, _):
    return leaf_hash(PQC_LEAF, push(SHRINCS_KEY + key) + CHECKSIG)


def salted(key, salt):
    return BackupLeaf(salt, 1, [key]).hash()


def hybrid(key, ec_key):
    return leaf_hash(PQC_LEAF, push(HYBRID_KEY + key + ec_key) + CHECKSIG)


def short_hash(data):
    return sha256(data).digest()[:16]


def second_ec_key(wallet, at):
    return ec_tweak(wallet.exports[0].ec_key, scalar("second tweak", wallet.view_key + at))


# Each design is a form of leaf, what the wallet puts in it beside its SHRINCS key, and the expected counts.
DESIGNS = {
    "The static key alone": (plain, lambda wallet, at: b"", 50, 50),
    "Salt: the address's position": (salted, lambda wallet, at: at, 0, 50),
    "Salt: a hash of the ECC leaf's key": (salted, lambda wallet, at: short_hash(wallet.ec_keys(at)[0]), 0, 50),
    "Hybrid with the ECC leaf's key": (hybrid, lambda wallet, at: wallet.ec_keys(at)[0], 0, 50),
    "Hybrid with a second derived EC key": (hybrid, second_ec_key, 0, 0),
    "Salt: derived from the view key": (salted, lambda wallet, at: wallet.backup_leaf(at).salt, 0, 0),
}

print(f"{'ECC spends linked, out of 50':40}{'at first':>10}{'after one backup spend':>25}")
for name, (leaf, filling, *expected) in DESIGNS.items():
    spends = [
        (wallet, wallet.ec_keys(at)[0], leaf(wallet.exports[0].shrincs_key, filling(wallet, at)))
        for wallet in WALLETS
        for at in POSITIONS
    ]
    repeats = Counter(sibling for _, _, sibling in spends)
    before = sum(repeats[sibling] > 1 for wallet, _, sibling in spends if wallet is WALLETS[0])

    # The backup spend shows one whole leaf. The observer now tries to recompute every spend's backup leaf.
    key, shown = WALLETS[0].exports[0].shrincs_key, filling(WALLETS[0], position(25))
    linked = [
        wallet
        for wallet, ec_key, sibling in spends
        if any(leaf(key, guess) == sibling for guess in [shown, ec_key, short_hash(ec_key), *POSITIONS])
    ]
    assert all(wallet is WALLETS[0] for wallet in linked) and [before, len(linked)] == expected
    print(f"{name:40}{before:10}{len(linked):25}")


class ShortTweak(Descriptor):
    def tweak(self, at, ec_key):
        return super().tweak(at, ec_key) % 2**256


class SharedTweak(Descriptor):
    def tweak(self, at, ec_key):
        return super().tweak(at, b"")


def close_secrets(wallet):
    """An observer who has broken the curve counts the secret keys within 2^256 of another."""
    secrets = [DEVICES[0].ec_secret_at(wallet, at) for at in POSITIONS]
    close = lambda a, b: min((a - b) % ORDER, (b - a) % ORDER) < 2**256
    return sum(any(close(a, b) for j, b in enumerate(secrets) if i != j) for i, a in enumerate(secrets))


def repeated_differences(wallet):
    """Any observer counts the leaves whose first two keys differ by the same point as in another leaf."""
    differences = []
    for at in POSITIONS:
        first, (x, y) = map(schnorr.decode, wallet.ec_keys(at)[:2])
        differences.append(schnorr.P521.add(first, (x, schnorr.P521.p - y)))
    return sum(differences.count(d) > 1 for d in differences)


print(f"\n{'ECC spends linked through the tweak':52}{'as specified':>13}{'weakened':>10}")
for name, observer, weakened, k, n in (
    ("256 bits wide, once the curve is broken", close_secrets, ShortTweak, 1, 1),
    ("The same for all three keys of a 2-of-3 leaf", repeated_differences, SharedTweak, 2, 3),
):
    counts = [observer(kind(k, [device.export for device in DEVICES[:n]])) for kind in (Descriptor, weakened)]
    assert counts == [0, 50]
    print(f"{name:52}{counts[0]:13}{counts[1]:10}")

N = 2**20
rest = 1 - N**2 / 2**129
bounds = log2(rest / (2.0**-256 + N / 2**128)), log2(rest / (2 * N**0.5 / 2**64))
# Guessing finds a salt in 2^128 / N queries on average. Each of Grover's iterations takes two queries.
searches = log2(2**128 / N), log2(2 * pi / 4 * (2**128 / N) ** 0.5)
assert all(0 <= search - bound < 2 for bound, search in zip(bounds, searches))
print(f"\n{'Queries, for 2^20 addresses':30}{'bound reaches 1':>16}{'search':>10}")
for name, bound, search in zip(("classical", "quantum"), bounds, searches):
    print(f"{name:30}{f'2^{bound:.1f}':>16}{f'2^{search:.1f}':>10}")
