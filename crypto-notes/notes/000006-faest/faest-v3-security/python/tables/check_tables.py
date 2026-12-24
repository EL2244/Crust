"""Checks the paper's properties (P0), (P2), (P3), (T1) and (T2) of CRT tables.

It also checks what holds by the construction in Appendix B of the specification: the columns of
W_crt have degree below n_Delta, no row of G is zero, and all d_i >= 2.

It does not use the generator. With no arguments it checks the tables in lean/tables.
To check other tables, pass files named t_LAMBDA_TAU_GRIND.json.
Each holds hexadecimal integers, with bit i for coefficient or entry i, under these keys:

    M       the tree moduli                 Mt      their product
    Wc      the columns of W_crt            Wt, Wg  the rows of W_tree and W_gate
    F, G    the rows of F and G
"""

import json
import sys
from pathlib import Path

TABLES = Path(__file__).resolve().parents[3] / "lean" / "tables"
PL = {128: (1 << 128) | 0x87, 192: (1 << 192) | 0x87, 256: (1 << 256) | 0x425}


def mod(a, m):
    d = m.bit_length()
    while a.bit_length() >= d:
        a ^= m << (a.bit_length() - d)
    return a


def mul(a, b):
    r = 0
    while b:
        l = b & -b
        r ^= a * l
        b ^= l
    return r


def par(x):
    return x.bit_count() & 1


def app_rows(rows, z):
    """A matrix, given by its rows, times the vector z."""
    return sum(par(r & z) << i for i, r in enumerate(rows))


def app_cols(cols, z):
    """A matrix, given by its columns, times the vector z."""
    r = 0
    while z:
        l = z & -z
        r ^= cols[l.bit_length() - 1]
        z ^= l
    return r


def basis(vs):
    b = {}
    for c in vs:
        while c:
            h = c.bit_length()
            if h in b:
                c ^= b[h]
            else:
                b[h] = c
                break
    return b


def rank(v):
    return len(basis(v))


def check(T):
    lam, w, M, ds = T["lam"], T["w"], T["M"], T["ds"]
    nD = lam - w
    P = PL[lam]
    nm = len(T["F"])
    tau = len(M)
    k = nD // tau + 1
    assert (
        ds == [k if i < nD % tau else k - 1 for i in range(tau)]
        and len(T["Wt"]) == len(T["Wg"]) == lam
        and len(T["G"]) == nm
        and len(T["Wc"]) == nD
    )
    off = [sum(ds[:i]) for i in range(tau)]
    res = lambda f: sum(mod(f, m) << o for m, o in zip(M, off))
    Mt = 1
    for m in M:
        Mt = mul(Mt, m)
    # (P0)
    assert [m.bit_length() - 1 for m in M] == ds and sum(ds) == nD and Mt == T["Mt"]
    # The degrees of the columns of W_crt
    assert all(c.bit_length() <= nD for c in T["Wc"])
    # (P2)
    assert all(res(c) == 1 << j for j, c in enumerate(T["Wc"]))
    # (T1) and (T2)
    assert rank(T["Wc"]) == nD and rank(T["Wc"] + [Mt << t for t in range(w)]) == lam
    # The rows of G and the degrees d_i
    assert all(g != 0 for g in T["G"]) and min(ds) >= 2
    Wt = [app_rows([r >> j & 1 for r in T["Wt"]], 1) for j in range(nD)]
    Wg = [sum((r >> e & 1) << i for i, r in enumerate(T["Wg"])) for e in range(nm)]
    Fc = [sum((f >> i & 1) << e for e, f in enumerate(T["F"])) for i in range(lam)]
    Gc = [sum((g >> j & 1) << e for e, g in enumerate(T["G"])) for j in range(nD)]
    # (P3) on all basis pairs, multiplying first and then reducing
    for j, D in enumerate(T["Wc"]):
        for i in range(lam):
            f = D << i
            assert mod(f, P) == app_cols(Wt, res(f)) ^ app_cols(Wg, Fc[i] & Gc[j])


def load(path):
    lam, tau, w = map(int, path.stem.split("_")[1:])
    raw = json.loads(path.read_text())
    T = {name: [int(x, 16) for x in raw[name]] for name in ("M", "Wc", "Wt", "Wg", "F", "G")}
    assert len(T["M"]) == tau
    return dict(T, lam=lam, w=w, Mt=int(raw["Mt"], 16), ds=[m.bit_length() - 1 for m in T["M"]])


if __name__ == "__main__":
    paths = [Path(name) for name in sys.argv[1:]] or sorted(TABLES.glob("t_*.json"))
    assert paths, f"no tables in {TABLES}"
    for path in paths:
        check(load(path))
        print("PASS", path.name, flush=True)
