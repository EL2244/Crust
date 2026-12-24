"""Prices of the engine for large groups (proofs/seed-engine-large.md), as formulas in M, f, g, the slots k, the width w of a point and the lanes.

Each price is a pair (up, down): bits that one preparer sends and receives, in the mean over the M preparers, for one value.
A value is a bit, an element of Z_(2^n) (n bits wide) or a residue (width 23, one lane). batch() gives bytes.
"""
from math import ceil, comb, log2, prod


def blocks(n, most=8):
    """Block counts of least total 2b - 2 whose product reaches n, on the fewest levels (two at least)."""
    levels = max(2, next(l for l in range(1, 99) if most ** l >= n))
    b = [next(x for x in range(2, most + 1) if x ** levels >= n)] * levels
    for i in range(levels):
        if b[i] > 2 and prod(b) // b[i] * (b[i] - 1) >= n:
            b[i] -= 1
    return b


class Large:
    """columns: on keys of three the wedge runs on the columns of the whole code. Else it deals points, and the rest is listed whole."""

    def __init__(s, M, f, g=2, k=None, w=8, lanes=4, columns=True):
        s.M, s.f, s.g, s.k, s.w, s.l, s.out = M, f, g, k or (M - 2 * f + 1) // 2, w, lanes, M - f
        s.d, s.columns, s.ell = f + s.k - 1, columns and g <= 3, -(-256 // w) * w
        assert M >= 2 * s.d + 1 and M + s.k <= 2 ** w and 2 <= g <= M - s.d
        s.keys = comb(M - 1, g - 1) + (M - 1) * (g > 2)

    def listed(s, points, rest, deg=None, wires=1):
        """Elements that a dealer lists: 'points' rows of the code tie points to a degree, and 'rest' rows tie slots."""
        if s.columns:
            return (points + rest) / (s.g - 1)
        return wires * (s.M - (s.d if deg is None else deg) - s.g) / (s.g - 1) + rest

    def _shape(s, kind):      # bits of a point for a value one bit wide, lanes, and the share of a slot that the domain fills
        return {"wire": (s.w, s.l, s.l / s.w), "witness": (s.w, s.w, 1), "residue": (1, 1, 1)}[kind]

    def _per(s, up, down, kind, n, k=None):
        w, l, _ = s._shape(kind)
        return n * up * w / (l * (k or s.k)), n * down * w / (l * (k or s.k))

    def gate(s, n=1, kind="wire"):
        """A kept place by elements, with its mask, its cover and its reply in points. Residues: n = 23, kind 'residue'."""
        return s._per(1 + s.listed(s.M - s.d - 2, s.k - 1) / s.out, s.out / s.M, kind, n)

    def drawn(s, n=1, kind="wire", single=False):
        k, deg, fill = (1, s.f, s._shape(kind)[2]) if single else (s.k, s.d, s._shape(kind)[2])
        return s._per(s.listed(s.M - deg - 2, k * (1 - fill), deg) / s.out, (s.out - k * fill) / s.M, kind, n, k)

    def owned(s, n=1, kind="wire", chosen=False, single=False):
        """For one value of one dealer: up is the dealer's list over M. Chosen slots are listed whole on any keys."""
        k, deg = (1, s.f) if single else (s.k, s.d)
        rest = k * (1 if chosen else 1 - s._shape(kind)[2])
        up = s.listed(s.M - deg - 2, 0, deg) + rest if chosen else s.listed(s.M - deg - 2, rest, deg)
        return s._per(up / s.M, (s.M - deg - 2 + rest) / s.M, kind, n, k)

    def mixed(s, columns, n=23, kind="residue", chosen=False):
        """One row of a mixed source with 'columns' dealt values for each row. The slices of a row are merged."""
        return columns * s.owned(n, kind, chosen)[0], s._per(0, s.out / s.M, kind, n)[1]

    def opened(s, n=1, kind="wire", public=True):
        """An open place by elements: the term and a cover that is aimed at zero. public False: the reply goes to nobody."""
        fill = s._shape(kind)[2]
        up = s._per(1 + (s.k * fill - 1) / (s.g - 1 if s.columns else 1) / s.out, 0, kind, n)[0]
        return up, n * public

    def lift(s, n, m=None, points=True, masks=True):
        """A lifted bit: a drawn value modulo 2^n, its square modulo 2^m, and (masks) the place on bits that its parity masks."""
        m, (u, d) = m or n, s.drawn(n)
        u += s.opened(m)[0] + masks * s._per(1 + (s.k * s.l / s.w - 1) / s.out, 0, "wire", 1)[0]      # this cover is listed whole on any keys
        return u, d + (2 * s._per(0, s.out / s.M, "wire", n)[1] if points else m + masks)

    def by_values(s, n=1, products=True, kind="wire", public=False, single=False):
        """A kept place by values, under a draft mask, from a panel of 2f' + 1 or f' + 1."""
        k = 1 if single else s.k
        down = s._per(0, s.out / s.M, kind, n, k)[1] if not public else n + s.drawn(n, kind, single)[1]
        return n * ((1 + products) * s.d + 1) / s.M + s.drawn(n, kind, single)[0], down

    def unpack(s, n=1, kind="wire"):
        """A place by elements whose values go to single wires of degree f."""
        up = 1 + s.listed(s.k * (s.M - s.f - 2), s.k - 1, s.f, s.k) / s.out
        return s._per(up, s.k * s.out / s.M, kind, n)

    def batch(s, entries, rings=(), leaves=0, dealers=None, primes=(), end="blind", n_rho=9, n_p=0, forms=()):
        """Bytes sent and received beside the places, their parts, and the rounds after the program.
        entries: products of wires over bits. rings: pairs (n, entries) for Z_(2^n).
        leaves: bits that ties read, over all dealers. primes: pairs (bytes of an element of the check field, entries), beside F_(q^11) for ties.
        n_rho, n_p: sums of a link modulo q, each with 66 leaves and a note of 23 bits, and modulo 1021, each with 41 leaves and a note of 10 bits.
        forms: bytes of an element of each further ring that has wires and no row, and so only the test of form.
        end: 'blind' (section 3), 'lists' (the end on packed wires, each list as its defining points) or 'checkers' (these lists go to f + 1 parties)."""
        M, f, k, w, d, out, K = s.M, s.f, s.k, s.w, s.d, s.out, s.ell / 8
        whole = lambda deg, rest, free: (s.listed(M - deg - 2, rest, deg) / out, (M - free) / M)      # one drawn element of the points' ring: up, down
        single, packed, low, equal = whole(f, 0, f + 1), whole(d, 0, d + 1), whole(d - 1, 0, d), whole(d, k, f)
        dealers = dealers or M
        own, notes, size = 66 * n_rho + 41 * n_p, 23 * n_rho + 10 * n_p, 0
        depth = ceil(log2(leaves / dealers + own)) if leaves else 0
        main = blocks(entries + dealers * depth / k + 3)
        checks = [(K, w, main, 1)] + [(K * n, w, blocks(e + 3), 1) for n, e in rings] + [(e, 1, blocks(x + 3), 1) for e, x in primes]
        checks += [(32, 1, [2], 1)] * bool(leaves and not any(e == 32 for e, _ in primes))
        macs, far = 5, end == "checkers"      # Join, two echoes and two lists
        up = dict(echoes=96 + 32 * (M - 1) * (macs - far) + 32 * far * (f + 1) * (2 - 1 / M))
        down = dict(echoes=96 * (M - 1) + 32 * (macs + far))
        up["form"], down["form"] = ((sum(n * e for e, _, _, n in checks) + sum(forms)) * (a + packed[i]) for i, a in ((0, 1), (1, d + 1)))
        mask = lambda n, i: ceil(n / k) * packed[i] if end == "blind" else n * single[i]      # the masks of a level lie in slots, unless Z is listed
        up["levels"], down["levels"] = (sum(e * (2 * x - 2 + mask(2 * x - 2, i)) for e, _, b, _ in checks for x in b) for i in (0, 1))
        if end == "blind":
            cover = (k - 1) / (s.g - 1 if s.columns else 1) / out
            up["end"] = sum(e * (t * (1 + cover + 2 * packed[0] + equal[0]) + 2 + single[0]) for e, t, _, _ in checks)
            down["end"] = sum(e * (t * (k + 2 * packed[1] + equal[1]) + f + 2 + single[1]) for e, t, _, _ in checks)
        else:
            up["end"] = sum(e * (2 * t + 1 + t * (2 * packed[0] + low[0])) for e, t, _, _ in checks)
            down["end"] = sum(e * (((f + 1) / M if far else 1) * (t * (2 * d + k + 1) + f + 1) + t * (2 * packed[1] + low[1])) for e, t, _, _ in checks)
        if leaves:
            size, mask = depth * (depth + 1) * K + own / 8, (s.listed(M - d - 2, 0) / k, (M - d - 2) / M / k)
            up["link"] = dealers / M * (size * (1 + mask[0]) + notes / 8 * (1 + s.listed(M - f - 2, 0, f))) + 2 * K * (1 + single[0])
            down["link"] = dealers * (size * ((M - 1) / M + mask[1]) + notes / 8 * (1 + single[1])) + 2 * K * (1 + single[1])
        levels = max(len(b) for _, _, b, _ in checks)
        return dict(sent=sum(up.values()), down=sum(down.values()), up=up, parts=down, rounds=1 + levels + dict(blind=4, lists=3, checkers=4)[end], depth=depth, listed=size)

    def work(s):
        """Products in the field of the points and stream elements for one kept wire at one party: streams and mixing, the dealer's list, the coordinator."""
        M, d, k, out = s.M, s.d, s.k, s.out
        deal = ((M - d - 1) * (d + 1) + k * (M + d + 1)) / out
        if s.g == 2:
            return dict(stream=4 * (M - 1) / out, products=2 * (s.f + 1) + deal + 1, coordinator=k * M + 2 * (M - s.f) * (s.f + 1))
        if s.columns:      # words of 64 bits, counted as products
            rows, cols = (M - s.f - 2) * s.w, 2 * (M - 1) * s.w
            words = (cols - rows) * rows / 64 * (2 * s.w * (M - 1) + cols + rows) / rows / out
            return dict(stream=(2 * (M - 1) * cols + cols * cols / 2 / s.w) / rows / out, products=2 * (s.f + 1) + words + deal, coordinator=k * M + 2 * (M - s.f) * (s.f + 1))
        per = comb(M - d - 2, s.g - 2)
        st = (comb(M - 2, s.g - 2) * (M - 1) + comb(M - 1, s.g - 1)) / per / out
        return dict(stream=st + 2 * (M - 1) / out, products=2 * (s.f + 1) + (M - d) * st + deal, coordinator=k * M + 2 * (M - s.f) * (s.f + 1))
