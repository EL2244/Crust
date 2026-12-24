#!/usr/bin/env python3
"""Compare the scheme in Kudinov's analysis with SHRINCS as specified (Appendix H).

Key generation and signing below follow Sections 2 and 3 of the analysis (version of
18 November 2026). The reference code is that of specification 0.2.0. Without SHRINCS_BIP the
comparison is with ../shrincs/shrincs.py, which gives the same keys and signatures. The last part
shows what keeps H_grind's inputs apart from the other inputs of SHA-256.

    [SHRINCS_BIP=/path/to/shrincs-bip] python3 kudinov_scheme.py    (about a minute)
"""

import hashlib
import hmac
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, "../shrincs")
from reference import load

reference = load()


def sha(x):
    return hashlib.sha256(x).digest()


def byte(x, n):
    return x.to_bytes(n, "big")


def number(x):
    return int.from_bytes(x, "big")


def nibbles(x):
    return [int(c, 16) for c in x.hex()]


def prefix(height, index):
    return byte(height, 1) + byte(index, 8)


def merkle(nodes, leaf, parent):
    """Return the root and one leaf's path. parent(height, index, children) hashes a node."""
    path, z = b"", 0
    while len(nodes) > 1:
        path, z = path + nodes[(leaf >> z) ^ 1], z + 1
        nodes = [parent(z, j, nodes[2 * j] + nodes[2 * j + 1]) for j in range(len(nodes) // 2)]
    return nodes[0], path


class Key:
    def __init__(self, seed, balanced, depth):
        self.secret, self.prf, self.seed = seed[:16], seed[16:32], seed[32:]
        self.balanced, self.depth = balanced, depth
        self.sl, self.sf = self.xmss(prefix(4, 0), 0)[0], self.node(255, 0)

    def th(self, at, kind, a, b, c, m):
        """The tweaked hash. The analysis lists each tweak's type and fields in Tables 2 and 3."""
        return sha(self.seed + bytes(48) + at + byte(kind, 1) + byte(a << 64 | b << 32 | c, 12) + m)[:16]

    def chains(self, at, digits, pair=0, stateful=False):
        """The links of a one-time key that these digits open."""
        out, structure = b"", self.balanced << 24 | self.depth << 16
        for i, digit in enumerate(digits):
            x = self.th(at, 5 + 16 * stateful, structure if stateful else pair, i, 0, self.secret)
            for j in range(digit):
                x = self.th(at, 16 * stateful, pair, i, j, x)
            out += x
        return out

    def xmss(self, at, leaf):
        """The root of one stateless tree, and the path of one of its one-time keys."""
        leaves = [self.th(at, 1, j, 0, 0, self.chains(at, [15] * 35, j)) for j in range(512)]
        return merkle(leaves, leaf, lambda z, j, m: self.th(at, 2, 0, z, j, m))

    def node(self, z, i):
        """Node i at height z of the stateful tree, whose root has height 255."""
        at = prefix(z, i)
        if 255 - z == self.depth or (not self.balanced and i == 1):
            return self.th(at, 17, 0, 0, 0, self.chains(at, [15] * 32, stateful=True))
        return self.th(at, 18, 0, 0, 0, self.node(z - 1, 2 * i) + self.node(z - 1, 2 * i + 1))

    def stateful(self, message, context, q, padding):
        """The signature from state q, with this many zero bytes in H_grind."""
        depth, i = (self.depth, q) if self.balanced else (q + 1, 1) if q < self.depth else (q, 0)
        at, m = prefix(255 - depth, i), byte(len(context), 2) + context + self.sl + message
        r = hmac.digest(self.prf + b"\xff" * 48, self.seed + at + m, "sha256")[:16]
        md = sha(r + self.seed + sha(r + self.seed + self.sf + at + m) + at)
        for counter in range(2**16):
            digits = nibbles(
                sha(self.seed + bytes(48) + at + byte(22, 1) + md + bytes(padding) + byte(counter, 2))[:16]
            )
            if sum(digits) == 240:
                break
        else:
            raise ValueError("no counter gives the right digit sum")
        return (
            at[:1]
            + r
            + byte(i, (min(depth, 64) + 7) // 8)
            + byte(counter, 2)
            + self.chains(at, digits, stateful=True)
            + b"".join(self.node(255 - depth + k, (i >> k) ^ 1) for k in range(depth))
        )

    def stateless(self, message, context, extra):
        m = byte(len(context), 2) + context + self.sf + message
        r = hmac.digest(self.prf, (extra or self.seed) + m, "sha256")[:16]
        md = sha(r + self.seed + sha(r + self.seed + self.sl + m) + bytes(4))
        tree, leaf = number(md[17:22]) % 2**36, number(md[22:24]) % 512
        at, out, roots = prefix(0, tree), b"\xff" + r, b""
        for i in range(10):
            index = (number(md[:17]) >> 123 - 13 * i) % 8192
            secrets = [self.th(at, 6, leaf, 0, 8192 * i + j, self.secret) for j in range(8192)]
            root, path = merkle(
                [self.th(at, 3, leaf, 0, 8192 * i + j, x) for j, x in enumerate(secrets)],
                index,
                lambda z, j, m: self.th(at, 3, leaf, z, (i << 13 - z) + j, m),
            )
            out, roots = out + secrets[index] + path, roots + root
        root = self.th(at, 4, leaf, 0, 0, roots)
        for layer in range(5):
            at, digits = prefix(layer, tree), nibbles(root)
            root, path = self.xmss(at, leaf)
            out += self.chains(at, digits + nibbles(byte(480 - sum(digits), 2))[1:], leaf) + path
            tree, leaf = divmod(tree, 512)
        return out


rand = random.Random(1).randbytes
for balanced, depth, counters in (0, 255, (0, 7, 8, 63, 64, 254, 255)), (1, 9, (0, 1, 256, 511)):
    seed, message, context, extra = rand(48), rand(32), rand(5 * balanced), rand(16) if balanced else None
    key, (sk, pk) = Key(seed, balanced, depth), reference.shrincs_keygen(seed, bytes([balanced, depth]))
    print(f"{'Balanced' if balanced else 'Unbalanced'} tree of depth {depth}, {len(context)}-byte context")
    print("  same public key:", key.seed + key.sl + key.sf == pk)
    stateless = key.stateless(message, context, extra)
    print(
        f"  same {'randomized' if extra else 'deterministic'} stateless signature:",
        stateless == reference.shrincs_sign(message, context, sk, None, extra),
    )
    expected = [reference.shrincs_sign(message, context, sk, q, None) for q in counters]
    for padding, source in (4, "analysis"), (8, "specification"):
        made = [key.stateful(message, context, q, padding) for q in counters]
        print(
            f"  {len(made)} stateful signatures, {padding} zero bytes in H_grind as in the {source}: "
            f"{sum(a == b for a, b in zip(made, expected))} identical, "
            f"{sum(reference.shrincs_verify(message, s, context, pk) for s in made)} accepted"
        )
    # Known answers, for comparison with any other signer.
    print("  public key:", (key.seed + key.sl + key.sf).hex())
    print("  SHA-256 of the stateless signature:", sha(stateless).hex())
    print("  SHA-256 of the stateful signatures, joined:", sha(b"".join(made)).hex())

# The lengths of SHA-256's inputs in our signer, and the inputs that have the length of H_grind's.
own, lengths, alike = load(open("../shrincs/shrincs.py").read()), set(), []


def recorded(x):
    lengths.add(len(x))
    alike.extend([x] * (len(x) == 116))
    return sha(x)


sk, pk = own.shrincs_keygen(rand(48), bytes([0, 8]))
own.sha256, grind = recorded, pk[:16] + bytes(48)
for state in 0, None:
    own.shrincs_sign(bytes(1000), b"", sk, state, None)
assert alike and all(x[:64] == grind and x[73] == 22 for x in alike)
print("Fixed lengths of SHA-256's inputs, 116 for H_grind alone:", *sorted(n for n in lengths if n < 1000))
for size, state in (9, 1), (41, 2), (18, None), (50, None):
    alike.clear()
    own.shrincs_sign(bytes(size), b"", sk, state, None)
    others = [x for x in alike if x[:64] != grind]
    assert len(others) == 1 and others[0][16:32] in (pk[:16], b"\x36" * 16, b"\xc9" * 16)
    print(f"  a message of {size} bytes gives another of 116 bytes, with the seed or a constant in bytes 16 to 31")
