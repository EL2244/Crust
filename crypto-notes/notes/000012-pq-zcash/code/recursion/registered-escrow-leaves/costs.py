"""Sizes and estimated times for the parameter sets of bounds.py (Section I). Sizes are counted from Sections B to D."""

from functools import lru_cache
from math import ceil, comb, log, log2

from bounds import CLASSICAL, K0, M, P, QUANTUM, R, V_ROWS, code, message

# Unit times on one core, in ns. The first five are from timings.out; the last two are assumed.
ENCODED_BYTE = 1.8  # encoding and hashing one byte of a codeword
NATIVE = 14e6  # admitting an upload, and checks (C1) to (C4) with their sumchecks
TRY = 50  # one query to G in a grind, or one call of H
WALLET, GRIND = 0.41e9, 0.33e9  # a wallet proof, and its grind of 22 bits
PLAIN = 119.4 + 3.4 + 3.6  # ms for plain recursion: merging, checking an upload, and the wraps
GATE = 3.0  # one of the 19,200 gates of a permutation call, over steps S5 to S8
PRODUCT = 1.0  # one product in GF(2^128)
TRACE, N_G, SUBTREE = 13 * 200, 2**15, 256
MAP = 3  # bytes for a label and the place of an active slot


def calls(length):
    """TurboSHAKE256 calls to hash this many bytes."""
    return length // 136 + 1


def forest(leaves, node, binary):
    """Calls and bytes for one path: a forest of the widest arity that fits one call, with at most 8 top nodes."""
    arity = 2 if binary else 135 // node
    options = []
    for height in range(20):
        tops = ceil(leaves / arity**height)
        if tops <= 8:
            options.append((height + tops * node / 136, height, tops, (height * (arity - 1) + tops - 1) * node))
    return min(options)[1:] + (arity,)


def wallet(s):
    """Bytes of msg, of the upload and of the encodings, and the calls proved in a slot."""
    t, node = s["t"], s["sigma"] // 8
    msg = message(t, 1 if s["mode"] == "N" else 3)
    column, salt = 2 * (R + 16 + V_ROWS), node + 32
    height, tops, path, arity = forest(s["n"] // t, node, False)
    out = dict(
        msg=msg,
        upload=msg + node + 4 + t * (column + salt + path),
        encoded=s["n"] * column,
        second=0,
        height=height,
        arity=arity,
        calls=t * (calls(column) + calls(node + salt) + height) + calls(t * tops * node),
    )
    record = s["sigma1"] // 8 + 80 + 32
    if s["mode"] != "1":
        record += t * (2 + height)  # positions and directions
    if s["mode"] == "N":
        t2 = s["t2"]
        height2, tops2, _, _ = forest(s["n2"] // t2, node, False)
        out["calls"] += t2 * (1 + height2) + calls(t2 * tops2 * node) + 1
        out["upload"] += s["n2"] // SUBTREE * node
        out["second"] = s["n2"] * 128
        record += s["sigma2"] // 8
    out["calls"] += 1 + calls(record) + 1  # the digest, the record and a node of the record tree
    out["segment"] = msg + record + 2 * node + 16 * (M + 15)
    assert out["calls"] <= 2**12
    return out


def front(s, w, slots):
    """Bytes of steps S2 to S9, with one sumcheck for each term of the table in Section D.

    A term is (bytes per value, factors that are not public, {variables: degree})."""
    lg = lambda x: ceil(log2(x))
    j, p, lane, row, glued = lg(s["t"]), lg(K0 + 3 * s["t"]), lg(M), lg(R), lg(P)
    ones = lambda x: bin(x).count("1")
    terms = [(16, 1, []), (16, 2, []), (16, 2, [(lg(w["calls"]) + 15, 3)])]  # (W), (T), (K)
    if s["mode"] == "1":  # sums over public indices are folded into the factors
        terms += [
            (16, 2, [(p, 3), (4, 2)]),
            (16, 3, [(lane, 2)]),
            (16, 3, [(lg(M + 15), 2)]),
            (32, 1, []),
            (16, 2, []),
            (16, 2, [(row, 2)]),
            (32, row + 1, [(row, 2)]),
            (32, ones(R + 1) + 1, []),
            (32, lg(N_G) + 1, [(lg(N_G), 2)]),
        ]
    else:
        terms += [
            (16, 4 * w["arity"], [(j + lg(w["height"]), 5)]),  # (Sel)
            (16, p + 2, [(j, p + 1), (p, 3), (4, 2)]),
            (16, p + 3, [(j, p + 1), (p, 2), (lane, 2)]),
            (16, 3, [(j, 2), (lg(M + 15), 2)]),
            (32, p + 1, [(j, p + 1), (p, 2)]),
            (16, p + 2, [(j, p + 1), (p, 2)]),
            (16, 2, [(j, 2), (row, 2)]),
            (32, row + ones(P) + 1, [(j, ones(P) + 2), (row, 2)]),
            (32, ones(R + 1) + 1, [(j, 2)]),
            (16, 1, []),
            (32, lg(N_G) + glued + 1, [(j, glued + 2), (glued, 2), (lane, 2), (lg(N_G), 2)]),
        ]
    assert max(f for _, f, _ in terms) <= 31
    rounds = sum(v for _, _, cube in terms for v, _ in cube)
    s5 = sum(size * (1 + sum(v * d for v, d in cube)) for size, f, cube in terms)
    s6 = 32 * lg(slots) * (1 + max(f for _, f, _ in terms))
    s7 = sum(size * f for size, f, _ in terms) + 2 * 16
    symbols = lg(w["segment"] / 16) + lg(w["calls"] * TRACE / 16)
    s8 = 16 * 2 * symbols + 2 * 128 * 16
    return 2 * 32 + 32 + s5 + s6 + s7 + s8 + 2 * (rounds + lg(slots) + symbols + 4)  # pins, root, nonces


def block_proof(s, slots, unique, grind=20):
    """Mean bytes of the shortest block proof, its encoded bytes, and its number of levels.

    Level 1 has rate 1/4. A later level is at the Johnson radius with mu = 16, and encodes at most a quarter
    as many bytes as the level before it."""
    w, digest = wallet(s), s["sigmaG"] / 8

    def level(words, row_bytes, rounds, dim, length, miss):
        """This level's opening and all later levels. The next matrix is sent in the clear, or committed."""

        def opening(lists):
            q = ceil(log2(s["eS"] * 2**grind / lists) / log2(miss))
            siblings = sum(
                2**i * ((1 - 2.0**-i) ** q - (1 - 2.0 ** (1 - i)) ** q) for i in range(1, length.bit_length())
            )
            return q * row_bytes + words * (siblings + 1) * digest + 64 * rounds + 4

        left = words * dim
        options = [(opening(1) + 32 * left + 64 * log2(left), 0, 1)]
        for blowup in (2**i for i in range(1, 11)):
            if 32 * left * blowup <= row_bytes * length / 4:
                for h in range(1, min(left.bit_length() - 1, 9)):
                    lists, (size, encoded, levels) = later(h, left >> h, blowup)
                    if lists <= 2**11:
                        options.append((opening(lists) + size, encoded + 32 * left * blowup, levels + 1))
        return min(options)

    @lru_cache(None)
    def later(h, dim, blowup):
        length, _, lists, miss = code(blowup * dim, 1, dim, 16)
        return lists, level(1, 32 * 2**h, h, dim, length, miss)

    options = []
    for width in (2**i for i in range(27) if slots * 2**i <= 2**26):
        rows = [ceil(table / 16 / width) for table in (w["segment"], w["calls"] * TRACE)]
        if sum(rows) <= 2**7:
            dim = slots * width
            miss = 5 / 8 if unique else code(4 * dim, 1, dim, 16)[3]
            size, encoded, levels = level(2, 16 * sum(rows), ceil(log2(max(rows))), dim, 4 * dim, miss)
            options.append((size, encoded + 16 * sum(rows) * 4 * dim, levels))
    size, encoded, levels = min(options)
    return size + front(s, w, slots), encoded, levels


def aggregator_ms(s, slots=1024, unique=False):
    """Estimated time for each wallet proof."""
    w, (_, encoded, levels) = wallet(s), block_proof(s, slots, unique)
    ns = GATE * 19200 * w["calls"] + ENCODED_BYTE * encoded / slots + NATIVE
    ns += TRY * (2 ** s["b0"] + levels * 2**20 / slots)
    if s["mode"] != "1":  # each wallet has its own positions: the glue, and four sums over j and p
        ns += PRODUCT * s["t"] * (M * P + 4 * (K0 + 3 * s["t"]))
    if s["mode"] == "N":  # rebuilding a subtree of tree 2 at each link position
        ns += s["t2"] * (PRODUCT * w["msg"] / 16 + TRY * 2 * SUBTREE)
    return ns / 1e6


def stub(s):
    return ceil(s["sigma1"] / 8) + {"1": 0, "N": s.get("sigma2", 0) // 8, "Q": 4}[s["mode"]]


def registration(unopened):
    """Mean bytes of the evidence: salt, digest, nonce, the seeds beside the unopened paths, and their pairs."""

    def empty(level):  # a given node at this level has no unopened index below it
        return comb(2**12 - 2 ** (12 - level), unopened) / comb(2**12, unopened)

    seeds = sum(2**i * (empty(i) - empty(i - 1)) for i in range(1, 13))
    return 32 + 32 + 8 + 32 * seeds + 96 * unopened


def break_even(s, extra, target=608):
    """The least batch, in steps of 10, at which stub, share and extra bytes come below Tachyon's curve data."""
    unique = s["mode"] == "Q"
    sizes = {lg: block_proof(s, 2**lg, unique)[0] for lg in range(8, 12)}
    for batch in range(260, 2049, 10):  # sizes between powers of two are interpolated
        lo = min(int(log2(batch)), 10)
        size = sizes[lo] + (sizes[lo + 1] - sizes[lo]) * (log2(batch) - lo)
        if stub(s) + extra + size / batch < target:
            return batch


if __name__ == "__main__":
    print(
        f"a proved call: {(GATE * 19200 + ENCODED_BYTE * 4 * TRACE) / 1000:.0f} us, "
        f"of which {ENCODED_BYTE * 4 * TRACE / 1000:.0f} to commit its trace"
    )
    for u in 9, 11:
        print(f"registration with {u} unopened secrets: {registration(u):.0f} bytes")
    for s in CLASSICAL + QUANTUM:
        unique, w = s["mode"] == "Q", wallet(s)
        size, encoded, levels = block_proof(s, 1024, unique)
        name = s["c"].__name__ if unique else f"{s['target']} bits, K={s['K']}, sigma={s['sigma']}"
        reg = registration(s["reg"][0]) + 64 + stub(s) + size / 1024
        print(f"\nmode {s['mode']}, {name}, t={s['t']}")
        print(
            f"  wallet: upload {w['upload'] / 1e6:.2f} MB, of which wire values {256 * (s['t'] * (1 if s['mode'] == 'N' else 3) + K0) / 1e6:.2f}; "
            f"encodes {w['encoded'] / 1e6:.0f} MB" + (f" and {w['second'] / 1e6:.0f} MB" if w["second"] else "")
        )
        print(
            f"  aggregator: {w['calls']} proved calls at arity {w['arity']}, {aggregator_ms(s, 1024, unique):.0f} ms "
            f"({aggregator_ms(s, 1024, unique) / PLAIN:.1f} times plain recursion), "
            f"{encoded / 1024 / 1e6:.0f} MB of codewords per slot"
        )
        print(
            f"  block proof for 1,024: {size / 1000:.0f} kB in {levels} levels, of which steps S2 to S9 "
            f"{front(s, w, 1024) / 1000:.0f} kB"
        )
        print(
            f"  stub {stub(s)}, stub plus share {stub(s) + size / 1024:.0f} bytes; batch for 608 bytes "
            f"{break_even(s, 0)}, with map, label and a registration per 100 {break_even(s, MAP + reg / 100)}"
        )
    first = CLASSICAL[0]
    print("\nThe first set, by the number of slots")
    for slots in 1, 128, 1024, 8192:
        size = block_proof(first, slots, False)[0]
        print(
            f"  {slots}: {size / 1000:.0f} kB, stub plus share {stub(first) + size / slots:.0f} bytes, "
            f"{aggregator_ms(first, slots):.0f} ms"
        )
    print(
        f"  1,024 with level 1 at the unique radius: {block_proof(first, 1024, True)[0] / 1000:.0f} kB, "
        f"{aggregator_ms(first, 1024, True):.0f} ms"
    )
    for s in CLASSICAL[0], QUANTUM[1]:
        print(
            f"admission and first commitment, t={s['t']}: {2 + ENCODED_BYTE * 4 * wallet(s)['segment'] / 1e6:.0f} ms per upload"
        )
    print()
    era = 127 * 4096
    print(
        f"an era: {era * 75 / 86400 / 30.44:.1f} months, {era * 7500 / 1e9:.2f} billion transactions at 100 per second; "
        f"2^27 renewals are {100 * 2**27 / (era * 7500):.1f}% of them"
    )
    years = 2**27 * (WALLET + GRIND + 1e6 * aggregator_ms(first)) / 1e9 / 86400 / 365.25
    print(f"proving and aggregating 2^27 renewals: {years:.1f} core-years")
    print(f"2^35 parts at 100 per second: {2**35 / 100 / 86400 / 365.25:.1f} years")
    print(
        f"a renewal on chain: {64 + stub(first)} bytes; frontier and path {33 * 64} bytes; "
        f"new entries per block {2**8 * 64} bytes; an entry takes {32 + 128 + 127} hash calls"
    )
    print(
        f"slowest of 1,024 grinds over the mean: {sum(1 / i for i in range(1, 1025)):.1f}; "
        f"99th percentile of one: {log(100):.1f}"
    )
