#!/usr/bin/env python3
"""Forgery when two signers share a seed but prune differently (Chapter 13, Appendix I).

Our pruned signer keeps the first few one-time keys of each tree, fills the rest with pseudorandom
nodes, and tries randomizers until a signature uses only kept keys. Each try is a PRF of the public
seed, a counter and the message.

This changes the trees' roots, but not their one-time keys. A top-layer key that both signers use
therefore signs two roots, and a forger can make it sign a third. That is the grafting attack of
Castelnovi, Martinelli and Prest (ePrint 2018/102). An unmodified verifier checks each
forgery.

    [SHRINCS_BIP=/path/to/shrincs-bip] python3 pruning.py    (a few minutes on four cores)
"""

import hmac
from functools import cache
from hashlib import sha256, sha384
from itertools import count
from math import log2
from multiprocessing import Pool

import numpy as np

from reference import load, words

s = load()
TARGET = b"a message that the owner never signed"

# A signature is a mode byte, a 16-byte randomizer, a few-time (FORS) signature and five layers.
FORS_END = 17 + s.FORS_SIGNATURE_SIZE
LAYER = s.SPHX_XMSS_SIGNATURE_SIZE
CHAINS = s.WOTS_TW_CHAINS_SIZE  # a layer's revealed links, which come before its Merkle path

# One-time keys kept per tree, from the bottom layer up.
FULL, PRUNED, LOWER = (512,) * 5, (128,) * 5, (128,) * 4 + (512,)
EASY = 22  # the demonstration waits for a shared key that takes at most 2^22 hashes
rng = np.random.default_rng(1)


def above(digits, lowest):
    return all(d >= m for d, m in zip(digits, lowest))


def bound(pk, msg):
    """What the stateless mode signs: an empty context, the stateful root and the message."""
    return b"\0\0" + pk[32:] + msg


def work(lowest):
    """log2 of the expected trials to find a root whose digits are all at least 'lowest'."""
    poly = np.ones(1)
    for m in lowest[:32]:
        poly = np.convolve(poly, np.arange(16) >= m)
    # Reversed, poly counts those roots by checksum, whose three digits must also be high enough.
    return 128 - log2(
        sum(n for c, n in enumerate(poly[::-1]) if above((c >> 8, c >> 4 & 15, c & 15), lowest[32:]))
    )


def locate(pk, msg, R):
    """What the few-time key signs, and the (tree, leaf) used in each layer from the bottom up."""
    fors, tree, leaf = s.slh_dsa_digest_message(R, pk[:16], pk[16:32], bound(pk, msg))
    return fors, [divmod(tree * 512 + leaf >> 9 * j, 512) for j in range(5)]


class Signer:
    """The signer, with kept[j] one-time keys in each tree of layer j."""

    def __init__(self, seed, kept):
        self.kept, self.code = kept, load()
        self.code.zeros, full = bytes, self.code.xmss_node  # bytes() is only faster

        def node(sk, index, height, *where):  # where = (public seed, layer, tree)
            if index << height >= kept[where[1]]:
                return s.sha256(repr((sk, index, height, where)).encode())[:16]
            return full(sk, index, height, *where)

        self.code.xmss_node = cache(node)
        self.sk, self.pk = self.code.shrincs_keygen(seed, bytes([0, 1]))

    def choose(self, msg):
        """The randomizer for msg, and the top-layer key that it selects."""
        for c in count():
            R = s.PRF_msg_sl(self.sk[16:32], self.pk[:16], s.to_bytes(c, 8) + bound(self.pk, msg))
            path = locate(self.pk, msg, R)[1]
            if all(leaf < kept for (_, leaf), kept in zip(path, self.kept)):
                return R, path[4][1]

    def sign(self, msg):
        self.code.PRF_msg_sl = lambda *_: self.choose(msg)[0]
        sig = self.code.shrincs_sign(msg, b"", self.sk, None, None)
        assert s.shrincs_verify(msg, sig, b"", self.pk)
        return self.pk, msg, sig


# The forger sees only (public key, message, signature).
def signed_root(pk, msg, sig, code=s):
    """The root that the top layer signs."""
    fors, path = locate(pk, msg, sig[1:17])
    x = code.fors_pubkey_from_sig(sig[17:FORS_END], fors, pk[:16], 0, *path[0])
    for j, (tree, leaf) in enumerate(path[:4]):
        x = code.xmss_pubkey_from_sig(leaf, sig[FORS_END + j * LAYER :][:LAYER], x, pk[:16], j, tree)
    return x


def lowest_links(pair):
    """For each chain of the shared key, the lower (digit, link) of the two signatures."""
    return list(
        map(min, *(zip(s.wots_tw_message_to_indexes(signed_root(*x)), words(x[2][-LAYER:])) for x in pair))
    )


def forge(pair, top):
    """Sign TARGET under the first public key, through top-layer key number 'top'.

    Everything below the top layer is zero, but for one Merkle sibling, which is varied until the
    known links can sign the resulting root.
    """
    (pk, _, honest), low = pair[0], lowest_links(pair)
    lowest, P = [m for m, _ in low], pk[:16]
    R = next(R for c in count() if locate(pk, TARGET, R := s.to_bytes(c, 16))[1][4][1] == top)
    sig, spy, calls = (b"\xff" + R).ljust(FORS_END + 4 * LAYER, b"\0"), load(), []
    spy.sha256 = lambda data: calls.append(data) or s.sha256(data)
    signed_root(pk, TARGET, sig, spy)
    last = calls[-1]  # the hash input for that root, which contains the sibling
    before, after = (last[:-16], b"") if last[-16:] == bytes(16) else (last[:-32], last[-16:])
    for start in count(0, 2**16):
        roots = b"".join(
            sha256(before + c.to_bytes(16, "big") + after).digest()[:16] for c in range(start, start + 2**16)
        )
        x = np.frombuffer(roots, np.uint8).reshape(-1, 16)
        for i in np.flatnonzero(((x >> 4 >= lowest[0:32:2]) & (x & 15 >= lowest[1:32:2])).all(1)).tolist():
            if above(digits := s.wots_tw_message_to_indexes(x[i].tobytes()), lowest):
                chains = b"".join(
                    s.wots_tw_chain_iter(y, m, d, P, 4, 0, top, j)
                    for j, (d, (m, y)) in enumerate(zip(digits, low))
                )
                sig = sig[:-16] + s.to_bytes(start + i, 16) + chains + honest[CHAINS - LAYER :]
                verdict = "accepted" if s.shrincs_verify(TARGET, sig, b"", pk) else "rejected"
                return f"{verdict} after 2^{log2(start + i + 1):.0f} hashes"


def own_seed(seed, kept):
    """The repair: derive the whole 48-byte seed from a full description of the pruning."""
    return hmac.digest(
        seed, f"first {kept} leaves by layer, other nodes as in Signer, version 1".encode(), "sha384"
    )


def experiment(key, pruning, fixed=False):
    """Sign with and without pruning until a shared key is easy, then forge under both keys."""
    seed = sha384(b"test seed %d" % key).digest()
    signers = [Signer(own_seed(seed, kept) if fixed else seed, kept) for kept in (FULL, pruning)]
    assert (signers[0].pk == signers[1].pk) == (pruning == LOWER and not fixed)
    seen, tried = [{}, {}], set()
    for n in count(1):  # to save time, only signatures that share a top-layer key are completed
        for signer, used in zip(signers, seen):
            msg = b"payment %d by signer %d" % (n, signer.kept[0])
            used[signer.choose(msg)[1]] = msg
        for top in sorted((seen[0].keys() & seen[1].keys()) - tried):
            tried.add(top)
            pair = [signer.sign(used[top]) for signer, used in zip(signers, seen)]
            if work([m for m, _ in lowest_links(pair)]) <= EASY:
                return n, forge(pair, top), forge(pair[::-1], top)


def until_shared(a, b):
    """Signatures by each of two signers, with a and b keys in one layer, until they share one."""
    one, two = set(), set()
    for n in count(1):
        x, y = rng.integers(a), rng.integers(b)
        one.add(x)
        two.add(y)
        if x in two or y in one:
            return n


if __name__ == "__main__":

    def digits():
        return s.wots_tw_message_to_indexes(rng.bytes(16))

    assert work(digits()) == 128  # one use allows no other root
    print("Signatures by each signer until they share a top-layer key, by top-layer keys kept")
    for a, b in ((512, 512), (512, 128), (512, 32), (128, 64)):
        n = np.array([until_shared(a, b) for _ in range(20000)])
        print(
            f"  {a} and {b}: median {np.median(n):.0f}; chance {np.mean(n <= 5):.0%} after 5 and {np.mean(n <= 20):.0%} after 20"
        )
    costs = [work(list(map(min, digits(), digits()))) for _ in range(10000)]
    print(
        "log2 hashes to forge from one shared key: median {1:.1f}, 1st to 99th percentile {0:.1f} to {2:.1f}".format(
            *np.percentile(costs, [1, 50, 99])
        )
    )
    print(f"  {np.mean(np.array(costs) <= EASY):.0%} of shared keys take at most 2^{EASY} hashes on average")
    print(
        f"Forgeries against signers that keep 512 and 128 keys, from the first shared key that takes at most 2^{EASY}",
        flush=True,
    )
    with Pool(4) as pool:
        runs = pool.starmap(experiment, [(key, PRUNED) for key in range(20)], 1)
        *lower, control = pool.starmap(experiment, [(0, LOWER), (1, LOWER), (2, LOWER), (0, PRUNED, True)])
    line = "  {:3} signatures each; unpruned key: {}; pruned key: {}".format
    print(*(line(*run) for run in runs), sep="\n")
    print(f"  Median over these 20 seeds: {np.median([run[0] for run in runs]):g} signatures each")
    print(
        "With pruning only below the top layer, so that the public keys are equal",
        *(line(*run) for run in lower),
        sep="\n",
    )
    print("Control, with the pruning hashed into each seed", line(*control), sep="\n")

    print("What an unpruned signer on the plain seed shares with a pruned one, by what the pruning is hashed into")
    seed = sha384(b"test seed 0").digest()
    whole, new = Signer(seed, FULL), own_seed(seed, PRUNED)
    keys = lambda x: {s.wots_tw_pubkey_gen(x.sk[:16], x.pk[:16], 4, 0, i) for i in range(128)}
    for name, parts in ("nothing", ()), ("sk_prf", (1,)), ("sk_seed", (0,)), ("all three seeds", (0, 1, 2)):
        part = Signer(b"".join(words(new if i in parts else seed)[i] for i in range(3)), PRUNED)
        same = [a == b for a, b in zip(words(whole.pk), words(part.pk))]
        print(
            f"  {name}: {len(keys(whole) & keys(part))} of 128 top-layer keys; public seed {same[0]}, "
            f"stateless root {same[1]}, stateful root {same[2]}"
        )
    pair = [x.code.shrincs_sign(b"payment", b"", x.sk, 0, None) for x in (whole, Signer(seed, PRUNED))]
    assert pair[0][20:532] != pair[1][20:532] and pair[0][532:] == pair[1][532:]
    print("With nothing hashed in, the first stateful signatures open one one-time key at different digits.")
    n = np.median([until_shared(2**18, 2**18) for _ in range(4000)])
    print(f"With the top two layers whole, a shared second-layer key after a median of {n:.0f} signatures each")
