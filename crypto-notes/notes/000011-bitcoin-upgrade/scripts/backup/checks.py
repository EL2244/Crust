#!/usr/bin/env python3
"""Faults in a backup leaf, and which checks find them (Chapter 4, Appendix C).

    python3 checks.py    (about a minute)

SHRINCS signatures are checked by the unmodified verifier, on a stand-in for the sighash.
An ECC spend counts as working if the Merkle path is right and the signers hold the leaf's secret keys.
"""

from functools import cache

from wallet import SHRINCS, TEST_CONTEXT, BackupLeaf, Descriptor, Device
from wallet import ec_public, load, merkle_root, position, tagged

AT, SEED, TEST_SEED = position(0), b"the owner's seed", bytes([1]) * 32
make_device, sign = cache(Device), cache(Device.sign)
host = make_device(b"the host's seed")


def ecc_spend(output, wallet, path, devices):
    held = {ec_public(device.ec_secret_at(wallet, AT)) for device in devices}
    return (
        merkle_root(wallet.ecc_hash(AT), *path) == output and len(held & set(wallet.ec_keys(AT))) == wallet.k
    )


def backup_spend(output, leaf, path, devices):
    sighash = tagged("stand-in sighash", output + leaf.hash())
    signatures = [sign(device, sighash) for device in devices]
    valid = sum(any(SHRINCS.shrincs_verify(sighash, s, b"", key) for s in signatures) for key in leaf.keys)
    return merkle_root(leaf.hash(), *path) == output and valid == leaf.k


def test_vector(code):
    device = make_device(TEST_SEED, 0, code)
    return device.export, sign(device, b"", TEST_CONTEXT)


def reversing(name, when=lambda *args: True):
    """A copy of the SHRINCS code, but with the bytes of one function's result in reverse order."""
    code = load()
    right = getattr(code, name)
    setattr(code, name, lambda *args: right(*args)[:: -1 if when(*args) else 1])
    return code


def signs_twice(device, other):
    """Whether two valid signatures on one message differ in what the bottom one-time key signs."""
    a, b = sign(device, b"one message"), sign(other, b"one message")
    assert all(SHRINCS.shrincs_verify(b"one message", s, b"", other.export.shrincs_key) for s in (a, b))
    start = 17 + SHRINCS.FORS_SIGNATURE_SIZE
    end = start + SHRINCS.SPHX_XMSS_SIGNATURE_SIZE - 16 * SHRINCS.SPHX_XMSS_HEIGHT
    assert a[:17] == b[:17] and a[end:] == b[end:]  # the same randomizer, so the same one-time key
    return a[start:end] != b[start:end]


def trial(fault, expected, code=SHRINCS, first_run=None, tamper=None):
    """The device runs code, except that its key may come from first_run. The host builds the output."""
    device = make_device(SEED, 0, first_run or code)
    wallet = Descriptor(1, [device.export])
    ecc, own = wallet.ecc_hash(AT), wallet.backup_leaf(AT)
    hosts = own._replace(keys=[host.export.shrincs_key])

    # The leaves beside the ECC leaf, each with its Merkle path and its signer.
    routes = {
        None: [(own, [ecc], device)],
        "swap": [(hosts, [ecc], host)],
        "add": [(own, [hosts.hash(), ecc], device), (hosts, [own.hash(), ecc], host)],
    }[tamper]
    sibling = merkle_root(*(leaf.hash() for leaf, _, _ in routes))
    output = merkle_root(ecc, sibling)

    leaf, path, signer = routes[0]  # after a swap, the host signs the owner's test spend itself
    passed = (
        ecc_spend(output, wallet, [sibling], [device]),
        backup_spend(output, leaf, path, [signer]),
        make_device(SEED, 0, code).rebuilds(wallet, AT, output),
        test_vector(code) == test_vector(SHRINCS),
    )

    restored = make_device(SEED, 0, SHRINCS)  # from the seed alone, on correct software
    again = Descriptor(1, [restored.export])
    if any(backup_spend(output, leaf, path, [host]) for leaf, path, signer in routes if signer is host):
        harm = "the host can spend alone"
    elif again.output(AT) != output:
        harm = "the seed does not restore the output"
    elif signs_twice(device, restored):
        harm = "a one-time key signs two values"
    else:
        assert backup_spend(output, again.backup_leaf(AT), [again.ecc_hash(AT)], [restored])
        harm = "none"
    assert "".join("." if ok else "F" for ok in passed) == expected and (harm == "none") == all(passed)
    print(f"{fault:40}" + "".join(f"{'passes' if ok else 'FINDS IT':14}" for ok in passed) + harm)


print(f"{'Fault':40}{'ECC spend':14}{'Backup spend':14}{'Rebuild':14}{'Test vector':14}Harm")
trial("None", "....")
trial("The host swaps the backup key", "..F.", tamper="swap")
trial("The host adds a leaf of its own", "..F.", tamper="add")
trial("The device hashes wrongly", ".F.F", code=reversing("F"))
trial("The device derives secrets its own way", "...F", code=reversing("PRF"))
few_time = reversing("fors_sk_gen")
trial("The same, for few-time secrets only", "...F", code=few_time)
assert test_vector(few_time)[0] == test_vector(SHRINCS)[0]  # only the vector's signature shows this one
# One of the top layer's 512 one-time keys is miscomputed once. The device keeps that tree to sign faster.
glitched = reversing("wots_tw_pubkey_gen", lambda *a: a[2:] == (4, 0, 7))
glitched.xmss_node = cache(glitched.xmss_node)
trial("A glitch in key generation is cached", "..F.", first_run=glitched)

key = make_device(SEED, 0, glitched).shrincs_secret
sk_seed, pk_seed, root, below = key[:16], key[32:48], key[48:64], bytes(16)
signed = [glitched.xmss_sign(below, sk_seed, i, pk_seed, 4, 0) for i in range(512)]
valid = sum(SHRINCS.xmss_pubkey_from_sig(i, s, below, pk_seed, 4, 0) == root for i, s in enumerate(signed))
assert valid == 511
print(f"\nAfter the glitch, {valid} of the top layer's 512 one-time keys sign validly.")

print("\n2-of-3, restored from two seeds and the descriptor")
devices = [make_device(b"cosigner %d" % i) for i in range(3)]
wallet = Descriptor(2, [device.export for device in devices])
output, leaf, ecc = wallet.output(AT), wallet.backup_leaf(AT), wallet.ecc_hash(AT)
restored = [Device(b"cosigner %d" % i) for i in (0, 2)]
assert all(device.rebuilds(wallet, AT, output) for device in restored)
assert ecc_spend(output, wallet, [leaf.hash()], restored) and backup_spend(output, leaf, [ecc], restored)
print("  The two devices spend through either leaf.")
for signers in (restored[:1], [restored[0], host]):
    assert not ecc_spend(output, wallet, [leaf.hash()], signers) and not backup_spend(output, leaf, [ecc], signers)
assert not ecc_spend(output, wallet, [ecc], restored) and not backup_spend(output, leaf, [output], restored)
print("  One device cannot, alone or with the host, and a wrong Merkle path fails.")


def refused(*exports):
    try:
        return not devices[0].accepts(Descriptor(2, list(exports)))
    except AssertionError:
        return True


mine, second, third = (device.export for device in devices)
assert not refused(mine, second, third) and refused(host.export, second, third)
assert refused(mine, second, third._replace(shrincs_key=third.shrincs_key[:32] + bytes(range(16))))
assert all(refused(mine, second, third._replace(**{name: getattr(second, name)})) for name in second._fields)
print("  A device refuses a descriptor without its export, with another stateful root or with a repeat.")

print("\n2-of-3: the host shows each device a descriptor with the other two SHRINCS keys replaced")
thieves = [host, make_device(b"the host's second seed")]


def shown_to(device):
    others = [d.export for d in devices if d is not device]
    return Descriptor(
        2, [device.export] + [e._replace(shrincs_key=t.export.shrincs_key) for e, t in zip(others, thieves)]
    )


assert all(device.accepts(shown_to(device)) for device in devices)
print("  Each device finds its own keys, and all three EC keys are right.")
wallet = shown_to(devices[0])
output, leaf = wallet.output(AT), wallet.backup_leaf(AT)
assert all(ecc_spend(output, wallet, [leaf.hash()], [devices[i - 1], devices[i]]) for i in range(3))
assert backup_spend(output, leaf, [wallet.ecc_hash(AT)], thieves)
print(
    "  Any two devices hold the ECC leaf's keys at the first one's address, but the host can spend it alone."
)
assert not any(device.accepts(wallet) for device in devices[1:])
assert len({shown_to(device).output(AT) for device in devices}) == 3
print("  The three devices show three different first addresses.")

print("\nA key with a real stateful root, restored with the wrong tree shape")
seed = bytes(range(48))
_, original = SHRINCS.shrincs_keygen(seed, bytes([0, 31]))
secret, regenerated = SHRINCS.shrincs_keygen(seed, bytes([0, 255]))
assert BackupLeaf(bytes(16), 1, [original]).hash() != BackupLeaf(bytes(16), 1, [regenerated]).hash()
assert not SHRINCS.shrincs_verify(
    b"test", SHRINCS.shrincs_sign(b"test", b"", secret, None, None), b"", original
)
print("  The leaf's hash differs, and even stateless signatures are invalid under the original key.")
signature = SHRINCS.shrincs_sign(b"test", b"", secret[:66] + original[32:], None, None)
assert SHRINCS.shrincs_verify(b"test", signature, b"", original)
print("  With the stateful root copied from the descriptor, stateless signatures are valid again.")
