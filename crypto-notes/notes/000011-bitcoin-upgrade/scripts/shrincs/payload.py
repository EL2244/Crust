#!/usr/bin/env python3
"""A valid stateless signature can consist mostly of data that the signer chose (Chapter 8).

The public key fixes only the top layer. So the signer writes the data where the rest of the signature
belongs, computes the root that a verifier will get from it, and signs that root with the top layer.
The key should not sign again, since a one-time key in its top layer has now signed a made-up root.

    python3 payload.py
"""

from hashlib import sha384

from reference import load, words

s = load()
sk, pk = s.shrincs_keygen(sha384(b"test seed").digest(), bytes([0, 1]))
public_seed, stateless_root, stateful_root = words(pk)
message = bytes(32)

room = s.SPHX_SIGNATURE_SIZE - s.SPHX_XMSS_SIGNATURE_SIZE
data = (b"Any bytes at all. " * room)[:room]
end = 16 + s.FORS_SIGNATURE_SIZE
randomizer, few_time, layers = data[:16], data[16:end], words(data[end:], s.SPHX_XMSS_SIGNATURE_SIZE)

bound = b"\0\0" + stateful_root + message
digest, tree, index = s.slh_dsa_digest_message(randomizer, public_seed, stateless_root, bound)
root = s.fors_pubkey_from_sig(few_time, digest, public_seed, 0, tree, index)
for number, layer in enumerate(layers):
    root = s.xmss_pubkey_from_sig(index, layer, root, public_seed, number, tree)
    tree, index = divmod(tree, 2**s.SPHX_XMSS_HEIGHT)
signature = b"\xff" + data + s.xmss_sign(root, sk[:16], index, public_seed, len(layers), tree)

assert s.shrincs_verify(message, signature, b"", pk) and signature[1 : 1 + room] == data
# Controls: once signed, the data and the message are fixed.
for place in range(1, 1 + room, 16):  # one bit in each 16-byte value
    changed = signature[:place] + bytes([signature[place] ^ 1]) + signature[place + 1 :]
    assert not s.shrincs_verify(message, changed, b"", pk)
assert not s.shrincs_verify(b"\1" + message[1:], signature, b"", pk)
print(f"The verifier accepts a {len(signature)}-byte signature")
print(f"of which {room} consecutive bytes ({room / len(signature):.0%}) are chosen data.")
print("It rejects the signature if any 16-byte value of the data, or the message, is changed afterward.")
