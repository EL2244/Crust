"""SHRINCS 0.2.0: key generation, the stateful and stateless signers and the verifier.

This is our own implementation. The functions that the scripts call have the names and argument
orders of the specification's reference code, so that the scripts run on either. It is written to
be read and experimented on, and is neither fast nor constant-time.

    public key    pk_seed | sl_root | sf_root                                   48 bytes
    secret key    sk_seed | sk_prf | pk_seed | sl_root | structure | sf_root    82 bytes
    structure     the stateful tree's shape and depth, one byte each
    stateless     255 | R | FORS signature | hypertree signature
    stateful      leaf height | R | leaf index | counter | chains | Merkle path

The stateless mode is SLH-DSA (FIPS 205) with SHA-256, n = 16 and the parameters below.
"""

import hashlib
import struct

# Stateless parameters: d, h', a and k of FIPS 205.
SPHX_LAYER_COUNT = 5
SPHX_XMSS_HEIGHT = 9
SPHX_FORS_HEIGHT = 13
SPHX_FORS_COUNT = 10

# One-time keys have chains of 16 links. A stateless one signs 32 digits and a 3-digit checksum,
# and a stateful one signs 32 digits of a fixed sum.
WOTS_CHAIN_BITS = 4
WOTS_CHAIN_END = 15
WOTS_TW_CHAIN_COUNT1 = 32
WOTS_TW_CHAIN_COUNT2 = 3
WOTS_TW_CHAIN_COUNT = WOTS_TW_CHAIN_COUNT1 + WOTS_TW_CHAIN_COUNT2
WOTS_C_CHAIN_COUNT = 32
WOTS_C_CONSTANT_SUM = 240

# The stateful root has the greatest height. As a signature's first byte, that height means "stateless".
FXMSS_HEIGHT = 255
FXMSS_INDEX_BITS = 64
FXMSS_SHAPE_UNBALANCED = 0
FXMSS_SHAPE_BALANCED = 1

# Address types.
SL_WOTS_TW_HASH, SL_WOTS_TW_PK, SL_XMSS_TREE, SL_FORS_TREE, SL_FORS_ROOTS = 0, 1, 2, 3, 4
SL_WOTS_TW_PRF, SL_FORS_PRF = 5, 6
SF_WOTS_C_HASH, SF_WOTS_C_PK, SF_FXMSS_TREE, SF_WOTS_C_PRF, SF_WOTS_C_GRIND = 16, 17, 18, 21, 22


def ceildiv(a, b):
    return -(-a // b)


# Sizes in bytes.
WOTS_TW_CHAINS_SIZE = 16 * WOTS_TW_CHAIN_COUNT
WOTS_C_CHAINS_SIZE = 16 * WOTS_C_CHAIN_COUNT
FORS_SIGNATURE_SIZE = 16 * SPHX_FORS_COUNT * (1 + SPHX_FORS_HEIGHT)
SPHX_XMSS_SIGNATURE_SIZE = WOTS_TW_CHAINS_SIZE + 16 * SPHX_XMSS_HEIGHT
SPHX_SIGNATURE_SIZE = 16 + FORS_SIGNATURE_SIZE + SPHX_LAYER_COUNT * SPHX_XMSS_SIGNATURE_SIZE
SPHX_TREE_INDEX_BITS = SPHX_XMSS_HEIGHT * (SPHX_LAYER_COUNT - 1)
FORS_DIGEST_SIZE = ceildiv(SPHX_FORS_COUNT * SPHX_FORS_HEIGHT, 8)
SPHX_DIGEST_TREE_INDEX_SIZE = ceildiv(SPHX_TREE_INDEX_BITS, 8)
SPHX_DIGEST_LEAF_INDEX_SIZE = ceildiv(SPHX_XMSS_HEIGHT, 8)


# Encodings


def to_bytes(x, size):
    return x.to_bytes(size, "big")


def from_bytes(data):
    return int.from_bytes(data, "big")


def base_2b(data, b, count):
    """The first count digits of b bits each."""
    x, bits = from_bytes(data), 8 * len(data)
    return [(x >> bits - b * (i + 1)) % 2**b for i in range(count)]


def word(data, i):
    """The hash value at position i."""
    return data[16 * i : 16 * (i + 1)]


def encode_message(ctx, message):
    """FIPS 205's encoding of a context and a message that is not prehashed."""
    return to_bytes(len(ctx), 2) + ctx + message


# Addresses: a layer or height, a tree or node index, a type and three words, in 22 bytes.


class Address(bytes):
    def serialize(self):
        return bytes(self)


def address(level, index, kind, a, b, c):
    return Address(struct.pack(">BQBIII", level, index, kind, a, b, c))


def WotsTwPrf(layer, tree, keypair, chain):
    return address(layer, tree, SL_WOTS_TW_PRF, keypair, chain, 0)


def WotsTwHash(layer, tree, keypair, chain, link):
    return address(layer, tree, SL_WOTS_TW_HASH, keypair, chain, link)


def WotsTwPk(layer, tree, keypair):
    return address(layer, tree, SL_WOTS_TW_PK, keypair, 0, 0)


def XmssTree(layer, tree, height, index):
    return address(layer, tree, SL_XMSS_TREE, 0, height, index)


def ForsPrf(layer, tree, keypair, index):
    return address(layer, tree, SL_FORS_PRF, keypair, 0, index)


def ForsTree(layer, tree, keypair, height, index):
    return address(layer, tree, SL_FORS_TREE, keypair, height, index)


def ForsRoots(layer, tree, keypair):
    return address(layer, tree, SL_FORS_ROOTS, keypair, 0, 0)


def WotsCPrf(height, index, shape, depth, chain):
    """Each tree structure derives its own secrets."""
    return address(height, index, SF_WOTS_C_PRF, shape << 24 | depth << 16, chain, 0)


def WotsCHash(height, index, chain, link):
    return address(height, index, SF_WOTS_C_HASH, 0, chain, link)


def WotsCPk(height, index):
    return address(height, index, SF_WOTS_C_PK, 0, 0, 0)


def WotsCGrind(height, index):
    return address(height, index, SF_WOTS_C_GRIND, 0, 0, 0)


def FxmssTree(height, index):
    return address(height, index, SF_FXMSS_TREE, 0, 0, 0)


def position(height, index):
    """A stateful leaf's place in its tree, as the first nine bytes of an address."""
    return to_bytes(height, 1) + to_bytes(index, 8)


# Hash functions. The six tweaked hashes are one function under six names, which say what is hashed.


def sha256(data):
    return hashlib.sha256(data).digest()


def tweaked_hash(pk_seed, adrs, data):
    return sha256(pk_seed + bytes(48) + adrs + data)[:16]


def F(pk_seed, adrs, link):
    return tweaked_hash(pk_seed, adrs, link)


def H(pk_seed, adrs, children):
    return tweaked_hash(pk_seed, adrs, children)


def T_sl(pk_seed, adrs, chain_ends):
    return tweaked_hash(pk_seed, adrs, chain_ends)


def T_sf(pk_seed, adrs, chain_ends):
    return tweaked_hash(pk_seed, adrs, chain_ends)


def T_k(pk_seed, adrs, roots):
    return tweaked_hash(pk_seed, adrs, roots)


def PRF(pk_seed, sk_seed, adrs):
    return tweaked_hash(pk_seed, adrs, sk_seed)


def H_grind(pk_seed, adrs, digest, counter):
    return tweaked_hash(pk_seed, adrs[:10], digest + bytes(8) + to_bytes(counter, 2))


def H_msg_sl(R, pk_seed, sl_root, message):
    """The first block of FIPS 205's MGF1 output, which is all that the parameters use."""
    return sha256(R + pk_seed + sha256(R + pk_seed + sl_root + message) + bytes(4))


def H_msg_sf(R, pk_seed, sf_root, height, index, message):
    at = position(height, index)
    return sha256(R + pk_seed + sha256(R + pk_seed + sf_root + at + message) + at)


def PRF_msg_sl(sk_prf, opt_rand, message):
    return hmac_sha256(sk_prf, opt_rand + message)[:16]


def PRF_msg_sf(sk_prf, pk_seed, height, index, message):
    return hmac_sha256(sk_prf + b"\xff" * 48, pk_seed + position(height, index) + message)[:16]


def hmac_sha256(key, data):
    """For keys of at most 64 bytes. Every hash goes through sha256, so that scripts can count them."""
    key = key.ljust(64, b"\0")
    return sha256(bytes(b ^ 0x5C for b in key) + sha256(bytes(b ^ 0x36 for b in key) + data))


def merkle_root(pk_seed, node, index, path, node_address):
    """Climb from a node at this index. node_address(levels climbed, index) addresses each parent."""
    for level in range(len(path) // 16):
        sibling = word(path, level)
        children = sibling + node if index >> level & 1 else node + sibling
        node = H(pk_seed, node_address(level + 1, index >> level + 1), children)
    return node


# The stateless mode: one-time keys with a checksum


def wots_tw_message_to_indexes(message):
    digits = base_2b(message, WOTS_CHAIN_BITS, WOTS_TW_CHAIN_COUNT1)
    checksum = WOTS_CHAIN_END * WOTS_TW_CHAIN_COUNT1 - sum(digits)
    return digits + base_2b(to_bytes(checksum << 4, 2), WOTS_CHAIN_BITS, WOTS_TW_CHAIN_COUNT2)


def wots_tw_chain_iter(x, start, stop, pk_seed, layer, tree, keypair, chain):
    """Hash link number start of a chain forward to link number stop."""
    for link in range(start, stop):
        x = F(pk_seed, WotsTwHash(layer, tree, keypair, chain, link), x)
    return x


def wots_tw_links(stops, sk_seed, pk_seed, *key):
    """The link at stops[i] of each chain i. The key is at (layer, tree, keypair)."""
    return b"".join(
        wots_tw_chain_iter(PRF(pk_seed, sk_seed, WotsTwPrf(*key, i)), 0, stop, pk_seed, *key, i)
        for i, stop in enumerate(stops)
    )


def wots_tw_pubkey_gen(sk_seed, pk_seed, layer, tree, keypair):
    ends = wots_tw_links([WOTS_CHAIN_END] * WOTS_TW_CHAIN_COUNT, sk_seed, pk_seed, layer, tree, keypair)
    return T_sl(pk_seed, WotsTwPk(layer, tree, keypair), ends)


def wots_tw_sign(message, sk_seed, pk_seed, layer, tree, keypair):
    return wots_tw_links(wots_tw_message_to_indexes(message), sk_seed, pk_seed, layer, tree, keypair)


def wots_tw_pubkey_from_sig(signature, message, pk_seed, layer, tree, keypair):
    ends = b"".join(
        wots_tw_chain_iter(word(signature, i), start, WOTS_CHAIN_END, pk_seed, layer, tree, keypair, i)
        for i, start in enumerate(wots_tw_message_to_indexes(message))
    )
    return T_sl(pk_seed, WotsTwPk(layer, tree, keypair), ends)


# The stateless mode: the hypertree


def xmss_node(sk_seed, index, height, pk_seed, layer, tree):
    if height == 0:
        return wots_tw_pubkey_gen(sk_seed, pk_seed, layer, tree, index)
    left = xmss_node(sk_seed, 2 * index, height - 1, pk_seed, layer, tree)
    right = xmss_node(sk_seed, 2 * index + 1, height - 1, pk_seed, layer, tree)
    return H(pk_seed, XmssTree(layer, tree, height, index), left + right)


def xmss_sign(message, sk_seed, keypair, pk_seed, layer, tree):
    path = (xmss_node(sk_seed, keypair >> z ^ 1, z, pk_seed, layer, tree) for z in range(SPHX_XMSS_HEIGHT))
    return wots_tw_sign(message, sk_seed, pk_seed, layer, tree, keypair) + b"".join(path)


def xmss_pubkey_from_sig(keypair, signature, message, pk_seed, layer, tree):
    leaf = wots_tw_pubkey_from_sig(signature, message, pk_seed, layer, tree, keypair)
    path = signature[WOTS_TW_CHAINS_SIZE:]
    return merkle_root(pk_seed, leaf, keypair, path, lambda z, i: XmssTree(layer, tree, z, i))


def hypertree_sign(message, sk_seed, pk_seed, tree, keypair):
    signature = b""
    for layer in range(SPHX_LAYER_COUNT):
        part = xmss_sign(message, sk_seed, keypair, pk_seed, layer, tree)
        signature += part
        if layer < SPHX_LAYER_COUNT - 1:
            message = xmss_pubkey_from_sig(keypair, part, message, pk_seed, layer, tree)
            tree, keypair = divmod(tree, 2**SPHX_XMSS_HEIGHT)
    return signature


def hypertree_root_from_sig(signature, message, pk_seed, tree, keypair):
    for layer in range(SPHX_LAYER_COUNT):
        part = signature[layer * SPHX_XMSS_SIGNATURE_SIZE :][:SPHX_XMSS_SIGNATURE_SIZE]
        message = xmss_pubkey_from_sig(keypair, part, message, pk_seed, layer, tree)
        tree, keypair = divmod(tree, 2**SPHX_XMSS_HEIGHT)
    return message


# The stateless mode: few-time keys. A key's trees are numbered side by side, so that leaf i of
# tree j has index j * 2^a + i.


def fors_indexes(digest):
    digits = base_2b(digest, SPHX_FORS_HEIGHT, SPHX_FORS_COUNT)
    return [j * 2**SPHX_FORS_HEIGHT + i for j, i in enumerate(digits)]


def fors_sk_gen(sk_seed, pk_seed, layer, tree, keypair, index):
    return PRF(pk_seed, sk_seed, ForsPrf(layer, tree, keypair, index))


def fors_node(sk_seed, index, height, pk_seed, *key):
    if height == 0:
        return F(pk_seed, ForsTree(*key, 0, index), fors_sk_gen(sk_seed, pk_seed, *key, index))
    left = fors_node(sk_seed, 2 * index, height - 1, pk_seed, *key)
    right = fors_node(sk_seed, 2 * index + 1, height - 1, pk_seed, *key)
    return H(pk_seed, ForsTree(*key, height, index), left + right)


def fors_sign(digest, sk_seed, pk_seed, layer, tree, keypair):
    signature, key = b"", (layer, tree, keypair)
    for index in fors_indexes(digest):
        signature += fors_sk_gen(sk_seed, pk_seed, *key, index)
        for z in range(SPHX_FORS_HEIGHT):
            signature += fors_node(sk_seed, index >> z ^ 1, z, pk_seed, *key)
    return signature


def fors_pubkey_from_sig(signature, digest, pk_seed, layer, tree, keypair):
    roots, size = b"", 16 * (1 + SPHX_FORS_HEIGHT)
    node_address = lambda z, i: ForsTree(layer, tree, keypair, z, i)
    for j, index in enumerate(fors_indexes(digest)):
        part = signature[j * size :][:size]
        leaf = F(pk_seed, node_address(0, index), part[:16])
        roots += merkle_root(pk_seed, leaf, index, part[16:], node_address)
    return T_k(pk_seed, ForsRoots(layer, tree, keypair), roots)


# The stateless mode: SLH-DSA


def slh_dsa_digest_message(R, pk_seed, sl_root, message):
    """What the few-time key signs, and that key's tree and keypair in the bottom layer."""
    digest = H_msg_sl(R, pk_seed, sl_root, message)
    rest = digest[FORS_DIGEST_SIZE:]
    tree = from_bytes(rest[:SPHX_DIGEST_TREE_INDEX_SIZE])
    keypair = from_bytes(rest[SPHX_DIGEST_TREE_INDEX_SIZE:][:SPHX_DIGEST_LEAF_INDEX_SIZE])
    return digest[:FORS_DIGEST_SIZE], tree % 2**SPHX_TREE_INDEX_BITS, keypair % 2**SPHX_XMSS_HEIGHT


def slh_dsa_sign(message, ctx, sk_seed, sk_prf, pk_seed, sl_root, opt_rand):
    """Deterministic if opt_rand is None."""
    encoded = encode_message(ctx, message)
    R = PRF_msg_sl(sk_prf, pk_seed if opt_rand is None else opt_rand, encoded)
    digest, tree, keypair = slh_dsa_digest_message(R, pk_seed, sl_root, encoded)
    fors = fors_sign(digest, sk_seed, pk_seed, 0, tree, keypair)
    fors_pk = fors_pubkey_from_sig(fors, digest, pk_seed, 0, tree, keypair)
    return R + fors + hypertree_sign(fors_pk, sk_seed, pk_seed, tree, keypair)


def slh_dsa_verify(message, signature, ctx, pk_seed, sl_root):
    if len(signature) != SPHX_SIGNATURE_SIZE:
        return False
    R, fors, hypertree = signature[:16], signature[16:], signature[16 + FORS_SIGNATURE_SIZE :]
    digest, tree, keypair = slh_dsa_digest_message(R, pk_seed, sl_root, encode_message(ctx, message))
    fors_pk = fors_pubkey_from_sig(fors, digest, pk_seed, 0, tree, keypair)
    return hypertree_root_from_sig(hypertree, fors_pk, pk_seed, tree, keypair) == sl_root


# The stateful mode: one-time keys with a fixed digit sum


def wots_c_map_digest(pk_seed, digest, height, index, counter):
    """The digits that this counter gives, or None if their sum is wrong."""
    hashed = H_grind(pk_seed, WotsCGrind(height, index), digest, counter)
    digits = base_2b(hashed, WOTS_CHAIN_BITS, WOTS_C_CHAIN_COUNT)
    if sum(digits) != WOTS_C_CONSTANT_SUM:
        return None
    return digits


def wots_c_chain_iter(x, start, stop, pk_seed, height, index, chain):
    """Hash link number start of a chain forward to link number stop."""
    for link in range(start, stop):
        x = F(pk_seed, WotsCHash(height, index, chain, link), x)
    return x


def wots_c_links(stops, sk_seed, pk_seed, height, index, shape, depth):
    """The link at stops[i] of each chain i."""
    return b"".join(
        wots_c_chain_iter(
            PRF(pk_seed, sk_seed, WotsCPrf(height, index, shape, depth, i)), 0, stop, pk_seed, height, index, i
        )
        for i, stop in enumerate(stops)
    )


def wots_c_pubkey_gen(sk_seed, pk_seed, height, index, shape, depth):
    ends = wots_c_links([WOTS_CHAIN_END] * WOTS_C_CHAIN_COUNT, sk_seed, pk_seed, height, index, shape, depth)
    return T_sf(pk_seed, WotsCPk(height, index), ends)


def wots_c_sign(digest, sk_seed, pk_seed, height, index, shape, depth):
    """The least counter that gives the right digit sum, and the links that its digits open."""
    for counter in range(2**16):
        if digits := wots_c_map_digest(pk_seed, digest, height, index, counter):
            return to_bytes(counter, 2) + wots_c_links(digits, sk_seed, pk_seed, height, index, shape, depth)
    raise ValueError("no counter gives the right digit sum")


def wots_c_pubkey_from_sig(signature, digest, pk_seed, height, index):
    """None if the counter gives the wrong digit sum."""
    digits = wots_c_map_digest(pk_seed, digest, height, index, from_bytes(signature[:2]))
    if digits is None:
        return None
    ends = b"".join(
        wots_c_chain_iter(word(signature[2:], i), start, WOTS_CHAIN_END, pk_seed, height, index, i)
        for i, start in enumerate(digits)
    )
    return T_sf(pk_seed, WotsCPk(height, index), ends)


# The stateful mode: the tree. A balanced tree has all its leaves at the given depth. An unbalanced
# one has a leaf at index 1 of every level below the root, and a last one at index 0 of the deepest.


def fxmss_node(sk_seed, index, height, pk_seed, shape, depth):
    if FXMSS_HEIGHT - height == depth or (shape == FXMSS_SHAPE_UNBALANCED and index == 1):
        return wots_c_pubkey_gen(sk_seed, pk_seed, height, index, shape, depth)
    left = fxmss_node(sk_seed, 2 * index, height - 1, pk_seed, shape, depth)
    right = fxmss_node(sk_seed, 2 * index + 1, height - 1, pk_seed, shape, depth)
    return H(pk_seed, FxmssTree(height, index), left + right)


def fxmss_sign(digest, sk_seed, index, height, pk_seed, shape, depth):
    path = (
        fxmss_node(sk_seed, index >> z ^ 1, height + z, pk_seed, shape, depth)
        for z in range(FXMSS_HEIGHT - height)
    )
    return wots_c_sign(digest, sk_seed, pk_seed, height, index, shape, depth) + b"".join(path)


def fxmss_pubkey_from_sig(signature, digest, index, height, pk_seed):
    """None if the counter gives the wrong digit sum."""
    leaf = wots_c_pubkey_from_sig(signature, digest, pk_seed, height, index)
    if leaf is None:
        return None
    path = signature[2 + WOTS_C_CHAINS_SIZE :]
    return merkle_root(pk_seed, leaf, index, path, lambda z, i: FxmssTree(height + z, i))


def leaf_index_size(leaf_depth):
    return ceildiv(min(leaf_depth, FXMSS_INDEX_BITS), 8)


# SHRINCS


def shrincs_keygen(seed, structure):
    """The secret and public keys, from 48 bytes of seed and the stateful tree's shape and depth."""
    shape, depth = structure
    greatest = {FXMSS_SHAPE_UNBALANCED: FXMSS_HEIGHT, FXMSS_SHAPE_BALANCED: FXMSS_INDEX_BITS}
    if len(seed) != 48 or not 1 <= depth <= min(greatest.get(shape, 0), FXMSS_HEIGHT):
        raise ValueError("bad seed or tree structure")
    sk_seed, pk_seed = seed[:16], seed[32:]
    sl_root = xmss_node(sk_seed, 0, SPHX_XMSS_HEIGHT, pk_seed, SPHX_LAYER_COUNT - 1, 0)
    sf_root = fxmss_node(sk_seed, 0, FXMSS_HEIGHT, pk_seed, shape, depth)
    seckey = seed + sl_root + structure + sf_root
    return seckey, shrincs_pubkey_from_seckey(seckey)


def shrincs_pubkey_from_seckey(seckey):
    return seckey[32:64] + seckey[66:]


def shrincs_sf_leaf_select(structure, state):
    """The height and index of the leaf for signature number state, or None if the tree is used up."""
    shape, depth = structure
    if shape == FXMSS_SHAPE_BALANCED:
        return (FXMSS_HEIGHT - depth, state) if state < 2**depth else None
    if state < depth:
        return FXMSS_HEIGHT - state - 1, 1
    return (FXMSS_HEIGHT - depth, 0) if state == depth else None


def shrincs_sign(message, ctx, seckey, state, opt_rand):
    """A stateful signature from the given state, which the caller must never use again, or a
    stateless one if the state is None. Only the stateless mode uses opt_rand."""
    if len(ctx) > 255:
        raise ValueError("the context is longer than 255 bytes")
    sk_seed, sk_prf, pk_seed, sl_root = (word(seckey, i) for i in range(4))
    structure, sf_root = seckey[64:66], seckey[66:]
    if state is None:
        signature = slh_dsa_sign(sf_root + message, ctx, sk_seed, sk_prf, pk_seed, sl_root, opt_rand)
        return to_bytes(FXMSS_HEIGHT, 1) + signature
    if state < 0 or (leaf := shrincs_sf_leaf_select(structure, state)) is None:
        raise ValueError("the stateful tree has no leaf for this state")
    height, index = leaf
    encoded = encode_message(ctx, sl_root + message)
    R = PRF_msg_sf(sk_prf, pk_seed, height, index, encoded)
    digest = H_msg_sf(R, pk_seed, sf_root, height, index, encoded)
    return (
        to_bytes(height, 1)
        + R
        + to_bytes(index, leaf_index_size(FXMSS_HEIGHT - height))
        + fxmss_sign(digest, sk_seed, index, height, pk_seed, *structure)
    )


def shrincs_verify(message, signature, ctx, pubkey):
    if len(ctx) > 255:
        return False
    if len(pubkey) != 48:
        return False
    if len(signature) == 0:
        return False
    pk_seed, sl_root, sf_root = pubkey[:16], pubkey[16:32], pubkey[32:]
    height = signature[0]
    if height == FXMSS_HEIGHT:
        return slh_dsa_verify(sf_root + message, signature[1:], ctx, pk_seed, sl_root)
    depth = FXMSS_HEIGHT - height
    start = 17 + leaf_index_size(depth)
    if len(signature) != start + 2 + WOTS_C_CHAINS_SIZE + 16 * depth:
        return False
    R, index = signature[1:17], from_bytes(signature[17:start])
    if index >= 2**depth:
        return False
    digest = H_msg_sf(R, pk_seed, sf_root, height, index, encode_message(ctx, sl_root + message))
    return fxmss_pubkey_from_sig(signature[start:], digest, index, height, pk_seed) == sf_root
