#!/usr/bin/env python3
"""Sizes of block proofs and wallet proofs for the parameter sets of Section I.

Every count comes from proof_model.py. The inputs are the rows below and these limits on the prover.
"""
from functools import lru_cache
from math import log2
from proof_model import (BLAKE2B, BLAKE3, Count, Hash, Shape, algebraic, claim_length, code, front, level,
                         merge, positions, round_error, up, verify)

TREE, WALLET_TREE = 2**30, 2**28          # bytes in the first tree; each later tree may hold half as many
GRIND_WRAP, GRIND_BLOCK, GRIND_WALLET = 30, 32, 22
WALLET_CALLS = 2048                        # blocks of a wallet circuit, the zone included
INDEX_BITS, CUBE = 3, 16                   # the accumulator ranges over eight circuits of up to 2^16 blocks
BLOCKS_PER_CENTURY = 100 * 365.25 * 86400 / 75
MAX_M = 2**12                              # larger multiplicities save no query


def hash_for(sigma, e, raw):
    if sigma == 32:
        return Hash("BLAKE3", BLAKE3, 12, 0 if raw else 8, sigma, e, 0 if raw else 128)
    return Hash("BLAKE2b", BLAKE2B, 24, 0 if raw else 16, sigma, e)


@lru_cache(None)
def multiplicity(h, lam, n, degree, nb, lanes, first, m_before):
    """The largest M at which the algebraic rounds of a level meet the target, or 0."""
    fits = lambda M: log2(algebraic(h, nb, lanes, first, m_before, *code(n, degree, M)[1:])) <= 64 * h.e - lam
    if not fits(3):
        return 0
    lo, hi = 3, MAX_M
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lo, hi = (mid, hi) if fits(mid) else (lo, mid - 1)
    return lo


@lru_cache(None)
def trees(h, lam, g, length, leaf, room, nb, lanes, first, m_before, most):
    """For each height d, the fewest strata t that meet the target: a list of (d, t, M)."""
    out = []
    for d in range(3, 31):
        def bits(t):
            n = t << d
            M = multiplicity(h, lam, n, length - 1, nb, lanes, first, m_before) if n > 2 * length else 0
            return (t * log2(n / (code(n, length - 1, M)[0] - 1)) if M else 0), M
        lo, hi = 2, min(most, room // (8 * leaf << d))
        if hi < lo or bits(hi)[0] < lam - g + 0.001:
            continue
        while lo < hi:
            mid = (lo + hi) // 2
            lo, hi = (lo, mid) if bits(mid)[0] >= lam - g + 0.001 else (mid + 1, hi)
        out.append((d, lo, bits(lo)[1]))
    return out


def best(h, lam, need, metric, g, room, salt=0, most_levels=4):
    """The best shape for a circuit that needs (blocks, spare words, glue rows). Returns (shape, multiplicities)."""
    binary, found = metric == "bytes", None
    price = (lambda c: c.bytes) if binary else (lambda c: c.weight())

    @lru_cache(None)
    def rest(l, length, leaf, k, m, m_before, nb, lanes):
        """The cheapest way to run level l and those after it."""
        choice = None
        for d, t, M in trees(h, lam, g, length, leaf, room >> l, nb, lanes, l == 0, m_before,
                             1 << h.zp - 2 if salt and l == 0 else 600):
            for nk in [0] + [x for x in range(2, 7) if l + 1 < most_levels and length % (1 << x) == 0 and length >> x >= 16
                             and not (h.chunk and h.e << x > h.chunk)]:
                if nk == 0 and length > 2048:
                    continue
                tail = rest(l + 1, length >> nk, h.e << nk, nk, m - nk, m, nb, lanes) if nk else (0, ())
                if tail is None:
                    continue
                c = Count(h)
                level(c, leaf, k, d, t, g, m, l == 0, bool(salt), binary, nk, length)
                if choice is None or price(c) + tail[0] < choice[0]:
                    choice = (price(c) + tail[0], ((k, d, t, g, M, length),) + tail[1])
        return choice

    calls, spare, glue = need
    for k0 in range(4, h.lw):
        lo = h.lw - k0
        least = up(h.used, 1 << lo)
        for rows in range(least, min(1 << k0, least + max(2, least // 3)) + 1):
            if salt and rows < 1 << h.zp - 4:
                continue
            blocks = max(calls, up(spare, (rows << lo) - h.used + 3))
            nb = (blocks - 1).bit_length()
            lanes = up(glue, 1 << nb + h.lw - 6)
            s = Shape(nb, rows, lanes, salt, binary, ((k0, 0, 0, 0),))
            if lanes > 4 or h.chunk and s.leaf(h, 0) > h.chunk:
                continue
            c = Count(h)
            front(c, s)
            for grain in {up(blocks << lo, 1 << j) << j for j in range(2, 13)}:  # round up, to allow more folding
                r = rest(0, grain, s.leaf(h, 0), k0, nb + lo, 0, nb, lanes) if grain <= 1 << nb + lo else None
                if r and (found is None or price(c) + r[0] < found[0]):
                    found = (price(c) + r[0], s, r[1])
    _, s, lv = found
    s = Shape(s.nb, s.rows, s.lanes, salt, binary, tuple(v[:4] for v in lv), lv[-1][5])
    Ms = [v[4] for v in lv]
    assert round_error(h, s, Ms) <= -lam
    return s, Ms


def needs(c):
    """Blocks (one holds the public words), spare words and glue rows of a circuit with these counts."""
    return c.calls + 1, c.aux - c.free + 3 * c.alu, max(c.mul, c.lin())


def last_circuit(h, lam):
    """Wrap a large merge proof again and again, until the circuit stops shrinking."""
    need, weight = (2**14, 0, 2**16), None
    while True:
        s, _ = best(h, lam, need, "words", GRIND_WRAP, TREE)
        c = merge(h, s, 1, CUBE, INDEX_BITS, CUBE, INDEX_BITS)
        if weight is not None and c.weight() >= weight:
            return need, inner
        need, weight, inner = needs(c), c.weight(), s


def block_proof(h, lam, need):
    """The shortest proof of the last circuit, with its accumulator."""
    s, _ = best(h, lam, need, "bytes", GRIND_BLOCK, TREE)
    return s, verify(h, s).bytes + 8 * h.e * claim_length(h, CUBE, INDEX_BITS)


def show(h, s):
    return f"nb {s.nb}, R {s.rows}, lanes {s.lanes}, levels {list(s.levels)}, final {s.fin(h)}"


if __name__ == "__main__":
    print(f"words of additions: BLAKE3 {BLAKE3}, BLAKE2b {BLAKE2B}, ratio {BLAKE2B / BLAKE3:.2f}")
    last = {}
    for name, lam, sigma, e in (("any depth", 259, 49, 5), ("depth 2^62", 193, 44, 4), ("P1", 128, 32, 3)):
        for raw in (False, True):
            h = hash_for(sigma, e, raw)
            need, inner = last_circuit(h, lam)
            last[name, raw] = h, need
            s, size = block_proof(h, lam, need)
            n, classes = positions(h, s)
            honest = n + len(s.levels) * 2**GRIND_BLOCK
            wallet, _ = best(h, lam, (WALLET_CALLS, 0, 4 * WALLET_CALLS), "words", GRIND_WALLET,
                             WALLET_TREE * (1 if sigma == 32 else 2), 2 * h.dw)
            w = verify(h, wallet)
            print(f"{name}, {'raw' if raw else 'whole hash'}, arity {h.arity}, {h.used} words a call")
            print(f"  last circuit {need[0]} calls, {need[2]} glue rows; it verifies {show(h, inner)}")
            print(f"  block proof {size / 1e3:.1f} kB; {show(h, s)}")
            print(f"  log2 of positions {log2(n):.1f}, classes {classes},"
                  f" log2 of a century's honest queries {log2(honest * BLOCKS_PER_CENTURY):.1f}")
            print(f"  wallet proof {w.bytes / 1e3:.1f} kB, verifier {w.calls} calls, {w.mul} multiplications;"
                  f" {show(h, wallet)}", flush=True)
    for window, lam, sigma in ((50, 184, 43), (43, 177, 42)):
        for raw in (False, True):
            h, need = last["depth 2^62", raw]
            outer = Hash(h.name, h.core, h.inputs, h.block, sigma, h.e)
            print(f"salted outer layer, window 2^{window}, {'raw' if raw else 'whole hash'}:"
                  f" {block_proof(outer, lam, need)[1] / 1e3:.1f} kB")
