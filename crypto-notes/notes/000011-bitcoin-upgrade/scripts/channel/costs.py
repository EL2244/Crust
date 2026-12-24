#!/usr/bin/env python3
"""Sizes and signing work for the channel in leaves.py (Chapter 9, Appendix A).

Run: python3 costs.py

Assumes Tapscript encodings, a control block of 1 + 32*depth bytes, and one type
byte before each key in a script. A stateful signature has 16 bytes per tree level
and one index byte per eight levels. A derived key's tree has depth one.
Commitments have two balances and a keyless anchor. Lightning today is BOLT 3's
zero-fee commitment, whose peer balance is a 31-byte output. Its witnesses take 222
bytes for a commitment and 324 for an HTLC claim (BOLT 3, Appendix A), and 160 for a
penalty or a delayed sweep (BOLT 5). A hash is one SHA-256 block; one_time_key.py
checks the first two counts below, and ../frontier/reconcile.py the third.
"""

from math import log2

from leaves import LEAVES

TYPE, KEY, STATELESS = 1, 48, 5777
# Hashes to generate a one-time key, to sign with it, and to sign statelessly.
LEAF_HASHES, SIGN_HASHES, STATELESS_HASHES = 522, 344, 1_707_229
SIGS = ("holder", "peer", "update", "derived")
SCRIPT = {
    **dict.fromkeys(SIGS, TYPE + KEY + 2),  # <key> CHECKSIG[VERIFY]
    "preimage": 4 + 35,  # SIZE 32 EQUALVERIFY SHA256 <hash> EQUALVERIFY
    "revocation": 4 + 35,
    "delay": 4,
    "expiry": 5,
    "locktime": 0,
}  # <n> CSV, <n> CLTV
SIZE_CHECK = 5  # SIZE <n> EQUALVERIFY
HEADER, MESSAGE = 36, 65535  # commitment_signed: type, channel, count


def stateful(depth):
    """Bytes in a stateful signature whose one-time key is at this depth."""
    return 531 + 16 * depth + (min(depth, 64) + 7) // 8


assert (stateful(1), stateful(10), stateful(20), stateful(255)) == (548, 693, 854, 4619)


def witness(*items):
    return 1 + sum(n + (1 if n < 253 else 3) for n in items)


def vb(witnesses, outputs):
    """A transaction's virtual bytes, from the sizes of its witnesses and outputs."""
    return -(-(4 * (10 + 41 * len(witnesses) + sum(outputs)) + 2 + sum(witnesses)) // 4)


def spend(kind, leaf, depth, u, k):
    """Witness bytes for one leaf, when signatures under U and K take u and k bytes."""
    size = {"holder": k, "peer": k, "update": u, "derived": stateful(1) + 1, "preimage": 32, "revocation": 32}
    conds = LEAVES[kind][leaf]
    extra = SIZE_CHECK * (("update" in conds) + ("derived" in conds) + (kind == "funding"))
    return witness(
        *[size[c] for c in conds if c in size], extra + sum(SCRIPT[c] for c in conds), 1 + 32 * depth
    )


def column(first, per_htlc, commit, success, penalty, sweep, peer=43):
    """One column of the table, from two sizes in the signature message and four witness sizes."""
    close = lambda h: vb([commit], [43, peer, 13] + [43] * h)
    return {
        "message bytes, no HTLCs": HEADER + first,
        "message bytes, 10 HTLCs": HEADER + first + 10 * per_htlc,
        "HTLCs that fit one message": (MESSAGE - HEADER - first) // per_htlc,
        "HTLCs that fit 10,000 vB": max(h for h in range(249) if close(h) <= 10000),
        "unilateral close, vB": close(0),
        "pre-signed HTLC claim, vB": vb([success], [43]),
        "penalty on one balance, vB": vb([penalty], [43]),
        "sweep after the delay, vB": vb([sweep], [43]),
        "all of it, 10 HTLCs, vB": close(10) + 10 * vb([success], [43]) + vb([sweep] * 11, [43]),
        "HTLC claims in a full block": 10**6 // vb([success], [43]),
    }


def ours(u, k):
    c = column(
        u,
        KEY + stateful(1),
        spend("funding", "commit", 2, u, k),
        spend("received", "success", 1, u, k),
        spend("balance", "penalty", 1, u, k),
        spend("balance", "delayed", 1, u, k),
    )
    hashes = (STATELESS_HASHES if u == STATELESS else SIGN_HASHES) + 10 * (2 * LEAF_HASHES + SIGN_HASHES)
    return {**c, "signing hashes, 10 HTLCs": hashes}


COLUMNS = {
    "today": column(64, 64, 222, 324, 160, 160, peer=31),
    "stateful U, K": ours(stateful(20), stateful(8)),
    "stateless U, K": ours(STATELESS, STATELESS),
}


def main():
    print(f"{'':30}" + "".join(f"{c:>16}" for c in COLUMNS))
    for row in COLUMNS["stateful U, K"]:
        print(f"{row:30}" + "".join(f"{c.get(row, '-'):>16}" for c in COLUMNS.values()))

    for name in list(COLUMNS)[1:]:
        ratios = [COLUMNS[name][r] / v for r, v in COLUMNS["today"].items() if r.endswith(", vB")]
        print(f"{name}: {min(ratios):.1f} to {max(ratios):.1f} times today's weight")

    print("\nHTLCs per message if every signature is stateless:", (MESSAGE - HEADER) // STATELESS - 1)
    print(f"Generating U: {2**20 * LEAF_HASHES:.1e} hashes; storing its tree: {2**21 * 16 // 2**20} MiB")
    print("Signatures under K to close with 100 HTLCs and no fee bumps:", 1 + 100 + 101, "of", 2**8)
    print("A tree for K as large as that of U adds", stateful(20) - stateful(8), "bytes to each signature")
    print(f"Two of 10^8 derived keys share a public seed with probability 2^{log2(1e16 / 2**129):.1f}")

    print("\nWithout the size checks, re-signing can add at most")
    for who, honest, most in [
        ("the holder, to a commitment", stateful(8), STATELESS),
        ("the peer, to a commitment", stateful(20), STATELESS),
        ("the peer, to an HTLC transaction", stateful(1), STATELESS),
        ("  if its stateless root is a constant", stateful(1), stateful(255)),
    ]:
        print(f"  {who:40}{(most - honest) / 4:6.0f} vB")

    child = lambda key, sig: vb([1, witness(sig, TYPE + key + 2, 33)], [43])
    # BIP 431 fits 15 Taproot inputs in 1,000 vB. In roasbeef's tables, a stateless hybrid spend
    # by one key has a 6,067-byte witness, and a child with such an input has 1,653 vB.
    assert vb([witness(64)] * 15, [43, 43]) <= 1000 < vb([witness(64)] * 16, [43, 43])
    assert witness(132, STATELESS, 118, 33) == 6067 and vb([1, 6067], [43]) == 1653
    assert child(KEY, 548) <= 1000 < child(KEY, STATELESS)
    print("\nFee-paying child: keyless anchor, one wallet input, change (BIP 431 limit: 1,000 vB)")
    for name, key, sig in [("SHRINCS, smallest stateful", KEY, 548), ("SHRINCS, stateless", KEY, STATELESS)]:
        print(f"  {name:28}{child(key, sig):6} vB")
    print("  largest signature that fits:", max(s for s in range(6000) if child(KEY, s) <= 1000), "bytes")


if __name__ == "__main__":
    main()
