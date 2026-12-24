"""Robust packed signing: bytes and rounds, from the message formats of its specification and the sizes of its layout.

Run: python3 robust_packed_costs.py

Part 1 counts the rounds. Part 2 gives a later signature: 1/(32 p) of a batch of 32, 1/p attempts, and one response, at the busiest
member. Part 3 estimates a form that the specification does not write: with one value on each polynomial, the unpacked
circuit of majority Moulin, which opens fewer values and needs no mixing masks and no targets.
The chance p counts a void attempt (0.4% of all) as a loss, although it meets no message. So the 1/p attempts after the
message are 0.4% high, in bytes and in rounds. A later signature finds the next batch ready.
"""
P_SIGN = 0.58  # chance that an attempt signs, with FIPS 204's key
TAG, SIG, PARCEL, COORDINATES, SENT, FOLDS = 32, 3309, 1600, 2816, 126, 4
RUNS, COIN_BITS, STEPS, TIED = 22, 764, (320, 352, 373, 75, 30, 15), 121


def per(n, w):
    return -(-n // w)


def vp(n):
    """A vector of n values modulo P: a count of four bytes and 44 bits a value."""
    return 4 + per(44 * n, 8)


def vq(n):
    return 4 + per(23 * n, 8)


def packing(m, f):
    """The least packing factor that needs as few polynomials for 256 values as the largest that m members allow."""
    return per(256, per(256, (m + 1 - 2 * f) // 2))


def answered(values, place, m, f, k):
    """The values that the member at this place sends for a round: blocks of g - f go to windows of g members."""
    g = 2 * (f + k) - 1
    block = g - f
    last = per(values, block) - 1
    inside = lambda b: (place - b) % m < g
    # Each run of m blocks before the last one holds the member g times.
    whole = last // m * g + sum(inside(b) for b in range(last - last % m, last))
    return whole * (block + k - 1) + (values - last * block + k - 1 if inside(last) else 0)


def batch(m, f, k, attempts, place, extra=0):
    """The messages of the member at this place in a batch, by round, as (kind, bytes)."""
    d, g, width = f + k - 1, 2 * (f + k) - 1, m - f
    c, groups, audits = per(256, k), per(attempts, k), max(4, attempts // 4)
    candidates, b = attempts + audits, 11 * c * attempts
    roots = RUNS * b + COIN_BITS * groups + extra
    mixing, tied = c * per(11 * attempts, width), per(11 * c * candidates + 2 * TIED * groups, width)
    zeroed = {3: roots, 4: 3 * b + COIN_BITS * groups, 11: 2 * groups, **{5 + i: STEPS[i] * groups for i in range(6)}}
    shown = {n: zeroed[n] + (b if n in (5, 6) else 0) + (2 * TIED * groups if n == 11 else 0) for n in zeroed}
    working = width * mixing + sum(zeroed[n] for n in range(3, 11)) + 8 * 4 + 8
    outputs = width * k * tied + COORDINATES + 256 * attempts + 8 * (2 * SENT * FOLDS + 6) + 8
    corrections = (vp(per(working, width) * (m - d - 2)) + vp(per(outputs, width) * (m - f - 2))
                   + vq(per(COORDINATES * candidates + 16, width) * (m - f - 2)) + vp((mixing + tied) * (m - f - 1)))
    tags, in_set, in_group = TAG * (m - 1), place < 2 * f + 1, place < g
    out = [("hello", 1 + 64 + 4 + 32 * candidates + SIG),
           ("deal", 1 + 64 * (m + 1) + SIG + PARCEL * (m - 1) + corrections),
           ("tags", 1 + tags), ("fit", 1 + vp(16) + vq(16))]
    more = {3: vq(COORDINATES * candidates if in_set else 0), 4: tags,
            5: 4 + (32 * audits if in_set else 0) + vp(40) + vq(40), 7: vp(256 * attempts if in_set else 0)}
    out += [("products", 1 + vp(answered(shown[n], place, m, f, k)) + more.get(n, 0)) for n in range(3, 12)]
    out += [("fold", 1 + vp(8 * count if in_group else 0) + vp(8 * count if in_set else 0)) for count in [SENT] * FOLDS + [2]]
    out += [("tags", 1 + tags), ("ends", 1 + vp(56) + SIG), ("tags", 1 + tags), ("key", 1 + vp(COORDINATES) + tags)]
    return out


def busiest(m, f, k, attempts, extra=0):
    return max(sum(size for _, size in batch(m, f, k, attempts, place, extra)) for place in range(m))


def online(m):
    """One attempt up to its accept bit (echo, w, statistic, bit), and the response."""
    tags = TAG * (m - 1)
    return (1 + tags) + (1 + vq(1536) + tags) + 2 * (1 + vp(1) + tags), 1 + vq(1280) + tags


def later(m, f, k, size=None):
    attempt, response = online(m)
    return (size or busiest(m, f, k, 32)) / (32 * P_SIGN) + attempt / P_SIGN + response


def plain(m, f, attempts):
    """An estimate: a batch of majority Moulin's unpacked circuit on this engine, with this engine's check and fixed parts."""
    width, g, candidates, check = m - f, 2 * f + 1, attempts + max(4, attempts // 4), 8 * SENT * FOLDS
    rows = lambda n: per(n, width) * (m - f - 2)
    up = 5.5 * (per(69771 * attempts * g, m) + check + rows(66697 * attempts))
    up += 5.5 * rows(COORDINATES * candidates + 256 * attempts + COORDINATES + check)
    up += 23 / 8 * (rows(COORDINATES * candidates) + COORDINATES * candidates)
    return up + 5.5 * COORDINATES + (PARCEL + 64) * m + 3 * SIG + 40 * candidates + 335 + 5 * TAG * (m - 1)


print("1. The count of rounds")
kinds = [kind for kind, _ in batch(4, 1, 1, 4, 0)]
print(f"rounds before the message: {len(kinds)} (" + ", ".join(f"{kind} {kinds.count(kind)}" for kind in dict.fromkeys(kinds)) + ")")
print(f"rounds after the message, one attempt at a time: {4 / P_SIGN + 1:.1f}")

print("\n2. A later signature, kB sent by the busiest member, N = 3f + 1, batches of 32")
for n in (4, 7, 10, 13, 25, 37, 100):
    f = (n - 1) // 3
    k = packing(n, f)
    print(f"N = {n}: all answer {later(n, f, k) / 1e3:,.0f} (kappa {k}, a batch {busiest(n, f, k, 32) / 1e6:.2f} MB);"
          f" f left out {later(n - f, f, 1) / 1e3:,.0f} (a batch {busiest(n - f, f, 1, 32) / 1e6:.2f} MB)")
print("N = 25, parties left out, kappa, kB: " + "; ".join(
    f"{x}, {packing(25 - x, 8)}, {later(25 - x, 8, packing(25 - x, 8)) / 1e3:,.0f}" for x in range(9)))
print(f"over packed Moulin's 363 kB at 17 of 25: {100 * (later(25, 8, 5) / 363e3 - 1):.0f}% more")

print("\n3. An estimate for the unpacked circuit with f left out, kB")
for n in (25, 100):
    f = (n - 1) // 3
    lean, written = later(n - f, f, 1, plain(n - f, f, 32)), later(n - f, f, 1)
    print(f"N = {n}: {lean / 1e3:,.0f} against {written / 1e3:,.0f}, {100 * (1 - lean / written):.0f}% less")
