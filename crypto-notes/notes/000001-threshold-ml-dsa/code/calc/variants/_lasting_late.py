"""Counts for Glaze on the lasting engine (proofs/glaze-lasting-pool.md): slots, openings, rounds, and the rule for the weights of the late check."""
import functools
import hashlib

from _small_pool import counts, rounds, up

P = 240 * 8380417 * 8192 + 1
NU, LANES, LINK = 7, 5, 4
residue = lambda x: x % P == 0 or pow(x, (P - 1) // 2, P) == 1


@functools.lru_cache(4096)
def root(x):
    """The square root below P/2 of a residue (Tonelli and Shanks, on the generator 7)."""
    x %= P
    if x == 0:
        return 0
    e, odd = 17, (P - 1) >> 17
    c, t, r = pow(NU, odd, P), pow(x, odd, P), pow(x, (odd + 1) // 2, P)
    while t != 1:
        i = next(i for i in range(1, e) if pow(t, 1 << i, P) == 1)
        b = pow(c, 1 << e - i - 1, P)
        e, c, t, r = i, b * b % P, t * b * b % P, r * b % P
    return min(r, P - r)


def words(seed, label, count, nonzero=False):
    """Uniform residues from a stream: words of 48 bits, of which the low 44 count."""
    out, size = [], 6 * (2 * count + 16)
    while len(out) < count:
        raw = hashlib.shake_256(seed + label.encode()).digest(size)
        out = [w for w in (int.from_bytes(raw[i:i + 6], "little") & (1 << 44) - 1 for i in range(0, size, 6)) if w < P and (w or not nonzero)]
        size *= 2
    return out[:count]


def squares(n, points, tree=False):
    """Sources and square masks of a coin."""
    return counts(n, points, (0, 0, 0), tree)[:2]


served = lambda n, points, tree=False: (lambda s, q: q // 2 <= s)(*squares(n, points, tree))
spare_weights = lambda s, q: [NU] * (q // 2) + [1] * (s + q - q // 2)


def lane(psi, omega, gamma, s, q, scaled=True):
    """The weights of one lane. psi: one word for each masked opening; omega: one nonzero word for each source; gamma(psi): the factors of the q squares of masks.
    It gives the weights on openings and on opened squares, and for each of the s + q squares (sources first) its factor h and its spare slot."""
    g = gamma(psi)
    if scaled and sum(not residue(x) for x in g) > q // 2:
        psi, g = [NU * x % P for x in psi], [NU * x % P for x in g]
    odd = [j for j, x in enumerate(g) if not residue(x)]
    fill = q // 2 - len(odd)
    first, rest = iter(range(q // 2)), iter(range(q // 2, s + q))
    place = {s + j: next(first) for j in odd}
    place.update({i: next(first) for i in range(fill)})
    place.update({i: next(rest) for i in range(s + q) if i not in place})
    inverse = pow(NU, P - 2, P)
    h = list(omega) + [root(x if residue(x) else x * inverse) for x in g]
    return psi, [w * w * (NU if i < fill else 1) % P for i, w in enumerate(omega)], h, [place[i] for i in range(s + q)]


def shape(form, n, points, k, blocks, groups=0, tree=True, lanes=LANES):
    """Slots, opened squares and openings of a pool. form: "main" (the pool on squares as it stands), "early" (scores beside the engine), "late"."""
    s, q = squares(n, points, tree)
    if form in ("main", "early"):
        coins = 4 * up(blocks * k, 4)
        more = form == "early"
        return coins * (s + q + 1 + more), coins * s, coins * (q + 1 + more)
    coins = blocks * k
    return coins * (s + q + 1) + LINK * blocks + groups * lanes * (s + q + 1), coins * s, coins * (q + 1) + groups * lanes


call_openings = lambda n, points, tree=True, lanes=LANES: lanes * sum(squares(n, points, tree))
claims = lambda n, points, tree=True, lanes=LANES: call_openings(n, points, tree, lanes) + LINK + lanes


def first_rounds(form, n, multiply, final, tree=True, tossed=False, check=1):
    """Rounds from the nonces to the answer if the first block signs, and the rounds that a further block and a further call add.
    multiply is the number of the round Multiply (nonces are round 0), final the rounds of the final check, check those of a Check."""
    r, call = rounds(n, (0, 0, 0), tree), 4 if tossed else 2
    if form == "main":
        return 1 + multiply + r + 2 * tossed + 3 + final + 3 + call, 3, call
    if form == "early":
        return 1 + multiply + r + 1 + final + call, 3, call
    call += check - tossed
    return 1 + multiply + r + 1 + call, 3, call
