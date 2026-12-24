#!/usr/bin/env python3
"""A wallet with a static SHRINCS backup key (Chapter 4, Appendix C). Running it prints test vectors.

    python3 wallet.py    (under a minute)

It uses ../shrincs/shrincs.py, or the reference code if SHRINCS_BIP names a checkout.
The proposal leaves its encodings open, so the leaf versions and key-type bytes are placeholders.
Trees are hashed as in Taproot.
"""

import sys
from hashlib import sha256
from typing import NamedTuple

from cryptography.hazmat.primitives.asymmetric import ec

sys.path[:0] = ["..", "../shrincs", "../schnorr"]
import schnorr
import weights
from reference import DISABLED, load

SHRINCS = load()
ECC_LEAF, PQC_LEAF = 0xC4, 0xC6
P521_KEY, SHRINCS_KEY = b"\x01", b"\x02"
DROP, CHECKSIG, CHECKSIGADD, NUMEQUAL = b"\x75", b"\xac", b"\xba", b"\x9c"
TEST_CONTEXT = b"backup/self-test"  # so that a test signature is never valid in a transaction

CURVE = ec.SECP521R1()
ORDER = schnorr.N


def tagged(tag, data):
    return sha256(2 * sha256(tag.encode()).digest() + data).digest()


def expand(label, data, size):
    """Up to 96 bytes, from three differently tagged hashes."""
    return b"".join(tagged(f"backup/{label}/{i}", data) for i in range(3))[:size]


def scalar(label, data):
    return schnorr.hash_to_scalar(f"backup/{label}", data)


def point(secret):
    numbers = ec.derive_private_key(secret, CURVE).public_key().public_numbers()
    return numbers.x, numbers.y


def ec_public(secret):
    """The public key, in the 66 bytes of ../schnorr/schnorr.py."""
    return schnorr.encode(point(secret))


def ec_tweak(public, tweak):
    """public + tweak * G"""
    return schnorr.encode(schnorr.P521.add(schnorr.decode(public), point(tweak)))


def push(data):
    return (b"" if len(data) < 76 else b"\x4c") + bytes([len(data)]) + data


def threshold_script(k, keys):
    script = push(keys[0]) + CHECKSIG + b"".join(push(key) + CHECKSIGADD for key in keys[1:])
    return script if len(keys) == 1 else script + bytes([0x50 + k]) + NUMEQUAL


def leaf_hash(version, script):
    size = bytes([len(script)]) if len(script) < 253 else b"\xfd" + len(script).to_bytes(2, "little")
    return tagged("TapLeaf", bytes([version]) + size + script)


def merkle_root(node, *path):
    for sibling in path:
        node = tagged("TapBranch", min(node, sibling) + max(node, sibling))
    return node


class Export(NamedTuple):
    """What a device gives to its watch-only wallet and its cosigners."""

    ec_key: bytes
    shrincs_key: bytes
    chain_code: bytes


class BackupLeaf(NamedTuple):
    salt: bytes
    k: int
    keys: list

    def script(self):
        return push(self.salt) + DROP + threshold_script(self.k, [SHRINCS_KEY + key for key in self.keys])

    def hash(self):
        return leaf_hash(PQC_LEAF, self.script())


def position(index, change=False):
    return bytes([change]) + index.to_bytes(4)


class Descriptor:
    """A k-of-n watch-only wallet. Its methods take an address's position."""

    def __init__(self, k, exports):
        assert 1 <= k <= len(exports) <= 16
        assert all(tuple(map(len, export)) == (66, 48, 32) for export in exports)
        assert all(len(set(field)) == len(exports) for field in zip(*exports))
        self.k, self.exports = k, sorted(exports)
        self.view_key = expand("view", bytes([k]) + b"".join(map(b"".join, self.exports)), 32)

    def tweak(self, at, ec_key):
        return scalar("tweak", self.view_key + at + ec_key)

    def ec_keys(self, at):
        return [ec_tweak(e.ec_key, self.tweak(at, e.ec_key)) for e in self.exports]

    def ecc_script(self, at):
        return threshold_script(self.k, [P521_KEY + key for key in self.ec_keys(at)])

    def ecc_hash(self, at):
        return leaf_hash(ECC_LEAF, self.ecc_script(at))

    def backup_leaf(self, at):
        return BackupLeaf(
            expand("salt", self.view_key + at, 16), self.k, [e.shrincs_key for e in self.exports]
        )

    def output(self, at):
        return merkle_root(self.ecc_hash(at), self.backup_leaf(at).hash())


class Device:
    """A signer. It needs only the seed and the account number."""

    def __init__(self, seed, account=0, shrincs=SHRINCS):
        data = account.to_bytes(4) + seed
        self.shrincs = shrincs
        self.ec_secret = scalar("p521", data)
        # Key generation insists on a stateful tree. We ask for the smallest, and discard its root.
        secret, public = shrincs.shrincs_keygen(expand("shrincs-0.2.0-unpruned", data, 48), bytes([0, 1]))
        self.shrincs_secret = secret[:66] + DISABLED
        self.export = Export(
            ec_public(self.ec_secret), public[:32] + DISABLED, expand("chain-code", data, 32)
        )

    def accepts(self, descriptor):
        """The check made at setup. The device then stores the descriptor, and shows the first address."""
        return self.export in descriptor.exports and all(
            e.shrincs_key[32:] == DISABLED for e in descriptor.exports
        )

    def rebuilds(self, descriptor, at, output):
        """The check made on every address shown, every change output and every input."""
        return self.accepts(descriptor) and descriptor.output(at) == output

    def ec_secret_at(self, descriptor, at):
        return (self.ec_secret + descriptor.tweak(at, self.export.ec_key)) % ORDER

    def sign(self, message, context=b""):
        """A deterministic stateless signature."""
        return self.shrincs.shrincs_sign(message, context, self.shrincs_secret, None, None)


if __name__ == "__main__":
    devices = [Device(bytes([i]) * 32) for i in (1, 2, 3)]
    for i, device in enumerate(devices, 1):
        print(f"Device {i}: the seed is the byte {i:02x} repeated 32 times, and the account is 0")
        print(f"  {'shrincs_seed':16}{device.shrincs_secret[:48].hex()}")
        for name, value in device.export._asdict().items():
            print(f"  {name:16}{value.hex()}")

    signature = devices[0].sign(b"", TEST_CONTEXT)
    assert SHRINCS.shrincs_verify(b"", signature, TEST_CONTEXT, devices[0].export.shrincs_key)
    assert not SHRINCS.shrincs_verify(b"", signature, b"", devices[0].export.shrincs_key)
    print(f"\nDevice 1 signs the empty message, with context '{TEST_CONTEXT.decode()}'")
    print(f"  {'sha256':16}{sha256(signature).hexdigest()}")

    # To keep the vectors short, both wallets use device 1's account 0. A real device would use two accounts.
    for name, k, n in (("Device 1 alone", 1, 1), ("Two of the three devices", 2, 3)):
        wallet = Descriptor(k, [device.export for device in devices[:n]])
        print(f"\n{name}\n  {'view_key':16}{wallet.view_key.hex()}")
        for at in (position(0), position(1), position(0, change=True)):
            for device in devices[:n]:
                assert device.rebuilds(wallet, at, wallet.output(at))
                signed = schnorr.sign(device.ec_secret_at(wallet, at), b"")
                assert any(schnorr.verify(key, b"", signed) for key in wallet.ec_keys(at))
            print(f"  {'position':16}{at.hex()}")
            print(f"    {'salt':14}{wallet.backup_leaf(at).salt.hex()}")
            print(f"    {'output':14}{wallet.output(at).hex()}")

        for route, script, sizes, extra in (
            ("ECC", wallet.ecc_script(at), weights.P521, 0),
            ("backup", wallet.backup_leaf(at).script(), weights.STATELESS, weights.SALT),
        ):
            size = weights.witness(*[sizes[1]] * k, *[0] * (n - k), len(script), 33)
            assert size == weights.leaf(*sizes, k=k, n=n, extra=extra)
            print(
                f"  An input through the {route} leaf weighs {weights.input_weight(size)} WU, {extra} of them for the salt."
            )

    # 21Fruits generate a key with 32 stateful one-time keys in 0.77 s on a microcontroller:
    # delvingbitcoin.org/t/3338/180
    print(
        f"\nA pool of 1,000 SHRINCS keys would take {1000 * 0.77 / 60:.0f} minutes and {weights.STATELESS[0]} kB."
    )
