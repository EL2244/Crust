"""Classes of scalars for the routines of ../../code/small (c/routines.h), each in the layout that its file in gen/ states.

A routine writes the scalar as a sum of +-2^i and looks up entries by groups of these signs.  A layout has the recoding, the number
of signs, and the look-ups in their order, each a table and the places of its signs, the top one last.
"""
import solved


def comb(sets):
    """sets: (lowest place, teeth, columns) for each table; the columns from the highest down."""
    return [(t, [low + columns * u + j for u in range(teeth)])
            for j in reversed(range(max(s[2] for s in sets))) for t, (low, teeth, columns) in enumerate(sets) if j < columns]


def windows(step, signs, part, first=0):
    """Windows of step signs in parts with a table each; ten signs are two digits from two tables."""
    w = 5 if step == 10 else step
    return [((i // part, step == 10 and i // w % 2), list(range(first + i, first + min(i + w, signs)))) for i in range(0, signs, w)]


LAYOUTS = {
    "384_comb": ("half", 384, comb([(48 * t, 6, 8) for t in range(8)])),
    "521_comb": ("half", 523, [(7, [513, 516, 519, 522])] + [(7, [p + 3 * l for p in (504, 505, 506, 514, 515)]) for l in range(3)]
                 + comb([(72 * t, 6, 12) for t in range(7)])),
    "521_comb_zen5": ("half", 528, comb([(48 * t, 6, 8) for t in range(11)])),
    "384_base_adx": ("odd", 384, comb([(202, 7, 13), (293, 7, 13), (98, 8, 13), (0, 7, 14)])),
    "384_core_base_a64h_v2_large": ("odd", 384, comb([(96 * t, 8, 12) for t in range(4)])),
    "521_core_base_a64_v2_large": ("odd", 528, comb([(384, 9, 16), (264, 8, 15), (144, 8, 15), (0, 9, 16)])),
    "521_windows": ("signed", 521, windows(10, 520, 520, 1)),
}
LAYOUTS |= {name: ("odd", f[4], windows(f[0], f[4], f[3])) for name, f in solved.CHAINS.items() if name not in LAYOUTS}


def back(n, recoding, signs, s):
    """The scalar whose signs are the bits of s, or 0.  half: the signs add up to 2k - n; odd: to k; signed: to k or k - n."""
    m = 2 * s - (1 << signs) + 1
    k = (m + n) // 2 if recoding == "half" else m + n * (recoding == "signed" and m < 0)
    return k if 0 < k < n else 0


def scalar(n, layout, digit, r):
    """digit(number of the look-up, table) -> (sign, index); the top places give way where the scalar would leave its range."""
    recoding, signs, looks = layout
    s = r.getrandbits(signs)
    for i, (table, places) in enumerate(looks):
        sign, index = digit(i, table)
        for j, p in enumerate(places):
            s = s & ~(1 << p) | (sign if index >> j & 1 or p == places[-1] else 1 - sign) << p
    low = n.bit_length() - 3
    tops = sorted(range(1 << signs - low), key=lambda h: bin(h ^ s >> low).count("1"))
    return next(k for h in tops if (k := back(n, recoding, signs, h << low | s & (1 << low) - 1)))


def scalars(name, n, r):
    """name of the class -> function that draws a scalar"""
    layout, bit, index = LAYOUTS[name], lambda: r.getrandbits(1), lambda: r.getrandbits(16)
    def per(key, alternate=False):  # one random digit for each value of key
        seen, count = {}, {}
        def digit(i, table):
            s, e = seen.setdefault(key(i, table), (bit(), index()))
            count[table] = count.get(table, 0) + 1
            return s ^ (alternate and count[table] & 1), e
        return scalar(n, layout, digit, r)
    plain = lambda f: lambda: scalar(n, layout, lambda i, table: f(), r)
    c = {"all-equal": lambda: per(lambda i, t: 0), "table-equal": lambda: per(lambda i, t: t), "opposite": lambda: per(lambda i, t: t, True),
         "pairs-equal": lambda: per(lambda i, t: i // 2), "entry-first": plain(lambda: (bit(), 0)), "entry-last": plain(lambda: (bit(), -1)),
         "entry-low": plain(lambda: (bit(), r.getrandbits(2))), "plus": plain(lambda: (1, index())), "minus": plain(lambda: (0, index())),
         "index-equal": lambda: (lambda e: plain(lambda: (bit(), e))())(index()),
         "102": lambda: 102, "-102": lambda: n - 102}  # windows of six bits on P-384 take -(n + 102) for n - 102
    if name == "384_times":  # the last addition meets equal points
        c["doubled"] = lambda: n - 6 - (6 << 96) - (30 << 192) - (30 << 288)
        c["-doubled"] = lambda: n - c["doubled"]()
    return c


if __name__ == "__main__":  # each place has one look-up, the recodings invert, and the classes have their digits
    import random
    from kinds import CURVES
    r = random.Random(1)
    for name, (recoding, signs, looks) in LAYOUTS.items():
        n = CURVES["P-" + name[:3]].n
        assert sorted(p for _, places in looks for p in places) == list(range(recoding == "signed", signs)), name
        for c, f in scalars(name, n, r).items():
            k = f()
            m = 2 * k - n if recoding == "half" else k if k & 1 else (n - k if recoding == "odd" else k - n)
            s = (m + (1 << signs) - 1) // 2
            low = [[s >> p & 1 for p in places] for _, places in looks if places[-1] < n.bit_length() - 3]
            assert c != "entry-last" or all(len(set(d)) == 1 for d in low), name
            assert c != "plus" or all(d[-1] for d in low), name
    print("routines.py agrees with the recodings")
