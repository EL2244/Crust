"""The rows of helped_keys_inputs.py: (N, T, f, T', kind, form), teams and numbers. Nine are rows of _helped_rows.py, one stands for a row of the base, and seven small ones serve plays only."""
from _helped_rows import RAMP, ROWS


def x(v, dev, B, level, chain, sizes={}, w0=None, forms="o", bits=10): return dict(forms=forms, bits=bits, gauss=v is not None, v=v, sizes=sizes, w0=w0, dev=dev, B=B, level=level, chain=chain)


def printed(kind, N, active):
    _, T, _, f, _, *dev, B, level, chain, forms = next(r for r in ROWS if (r[0], r[2], r[4]) == (kind, N, active))[:11]
    v, sizes, w0 = RAMP[N, active] if kind == "ramp" else ("1" if kind == "triangle" else None, {}, None)
    teams = None if kind == "ramp" else tuple((i, i + 1) for i in range(1, N - 3, 2)) + ((N - 2, N - 1, N),)
    return (N, T, f, active, "ramp" if kind == "ramp" else "triangle", "seeds"), teams, x(v, tuple(dev), B, level / 100, chain, sizes, w0, forms)


KEYS = {"ramp": printed("ramp", 5, 3), "triangle": printed("triangle", 5, 3), "stock triangle": printed("stock", 5, 3), "four of seven": printed("ramp", 7, 4), "five of nine": printed("ramp", 9, 5),
        "seven of nine": printed("ramp", 9, 7), "all nine": printed("ramp", 9, 9), "triangle of nine": printed("triangle", 9, 5), "stock triangle of nine": printed("stock", 9, 5),
        "base": ((5, 5, 2, 3, "ramp", "seeds"), None, x("3.648", (115000, 20250), 658, 1.07, 12, RAMP[5, 3][1], forms="base")),
        "centre": ((5, 5, 2, 3, "ramp", "seeds"), None, x("3.9", (115000, 20250), 700, 1.14, 12, {1: ("60", (8000,)), 2: ("4.4", (356553, 133444))}, "33.4")),
        "four": ((5, 5, 2, 4, "ramp", "seeds"), None, x("0.3337", (115000, 20250), 477, 0.90, 12)),
        "ones": ((5, 5, 2, 5, "ramp", "seeds"), None, x("1/3", (115000, 20250), 403, 0.85, 12)),
        "dealt": ((5, 5, 2, 5, "ramp", "dealt"), None, x("1/3", (115000, 20250), 403, 0.85, 12, forms="d")),
        "dealt seven": ((7, 7, 3, 7, "ramp", "dealt"), None, x("1/4", (115000, 20250), 430, 1.07, 12, forms="d")),
        "teams": ((7, 5, 2, 4, "teams", "seeds"), ((1, 2), (3, 4), (5, 6), (7,)), x("1/2", (115000, 20250), 445, 0.84, 12)),
        "stock teams": ((6, 5, 2, 3, "teams", "seeds"), ((1, 2), (3, 4), (5, 6)), x(None, (105000, 21000), 764, 1.25, 13))}
