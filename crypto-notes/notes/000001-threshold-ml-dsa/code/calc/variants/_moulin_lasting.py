"""Layouts, counts and constants of Moulin on a lasting engine key. A slot is numbered 256 * sample + place."""
import sys
from functools import lru_cache
from importlib import import_module
from math import ceil
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "moulin"))
P, VOID = import_module("_moulin").P, import_module("_moulin").VOID

Q, D, RANK, ROWS, LANES, DIGITS = 2**132 - 10239, 256, 32, 256, 3, 45
CLAIMS, LISTED, HANDED = LANES * DIGITS, 2 * ROWS + LANES * DIGITS, 4
NV = D * (RANK + RANK * (RANK + 1) // 2)
KINDS = ("key", "lopsided key", "reshare", 4, 8)
up = lambda a, b: -(-a // b)


def program(kind):
    """Rows by width (name, masks), twins by kind, runs of free slots, plain values and copies."""
    long = lambda *names: [x for name, count, masks in names for x in [((name, i), masks) for i in range(count)]]
    if kind in ("key", "lopsided key"):
        wide = kind != "key"
        return dict(rows={9: long(("product", 1, 2946), ("convert", 7, 1283), ("seed", 4, 3), ("bits", 1, 2), ("public", 512, 8))},
                    twins=[("gamma", 1408)] + ([] if wide else [("trit", 5632)]), runs=[("source", 30984 + 12544 * wide), ("square", 649)], plain=[("R", 5895), ("bl", 6)], copies=0)
    if kind == "reshare":
        return dict(rows={9: long(("product", 1, 2946), ("convert", 7, 1283), ("seed", 4, 3), ("key", 982, 9))}, twins=[], runs=[], plain=[("bl", 6), ("m2", 2946)], copies=0)
    runs = [("source", 21 * 11264)] * (kind // 4) + [("source", 764), ("square", 1165)] * kind
    return dict(rows={13: long(("test", kind, 3201)), 9: long(("product", 1, 2946), ("key", 982, 9), ("cell", kind, 120)), 3: long(("digit", 256 * kind, 3)), 1: long(("cover", 429 * kind, 1))},
                twins=[("plain", 2816 * kind), ("sign", 2816 * kind)], runs=runs, plain=[("m2", 2946)], copies=11)


@lru_cache(None)
def layout(kind, plant=None):
    """The rule of the layout. It gives the slots of keys and masks of each row, of copies, twins, runs and plain values, and the list of pairs."""
    g, rows, pairs, at, stacks = program(kind), {}, [], 0, []
    for wd, listed in g["rows"].items():
        place = 0
        for name, k in listed:
            i = np.arange(k)
            count = D if wd == 13 else up(k, wd)
            pl, sample = (i % D, i // D) if wd == 13 else (i // wd, i % wd)
            cell = lambda p, s: D * (at + (3 + wd) * (p // D) + s) + p % D
            rows[name] = (np.stack([cell(place + np.arange(count), l) for l in range(3)], 1), cell(place + pl, 3 + sample), pl)
            place += count
        for s in range(up(place, D)):
            stacks.append((at, wd))
            pairs += [(at + l, at + 3 + m) for m in range(wd) for l in range(3)]
            at += 3 + wd
    copies = D * at + np.arange(D * g["copies"])
    pairs += [(base + 3 + b, at + b) for base, wd in stacks if wd == 13 for b in range(g["copies"])]
    at += g["copies"]
    twins, squared = {}, []
    for name, count in g["twins"]:
        v = np.arange(count)
        twins[name] = (D * (at + 2 * (v // D)) + v % D, D * (at + 2 * (v // D) + 1) + v % D)
        pairs += [(at + 2 * s, at + 2 * s + 1) for s in range(up(count, D))]
        side = {"sign": 0, "trit": 0 if plant == "trit on the left" else 1}.get(name)
        squared += [] if side is None else [at + 2 * s + side for s in range(up(count, D))]
        at += 2 * up(count, D)
    runs, v = [], D * at
    for name, count in g["runs"]:
        runs.append((name, np.arange(v, v + count)))
        v += count - (plant == "runs overlap" and name == "source")
    squared += list(range(at, up(v, D)))
    at = up(v, D)
    used = np.zeros(D * (at + 32), int)
    for x in [r[0].ravel() for r in rows.values()] + [r[1] for r in rows.values()] + [copies] + [s for t in twins.values() for s in t] + [r[1] for r in runs]:
        np.add.at(used, x, 1)
    empty, plain = np.flatnonzero(used == 0), {}
    for name, count in g["plain"]:
        plain[name], empty = empty[:count], empty[count - (plant == "a plain value twice"):]
        np.add.at(used, plain[name], 1)
    at = max(at, int(max(x.max() for x in plain.values())) // D + 1)
    pairs += [(s, s) for s in squared] + ([pairs[0][::-1]] if plant == "a pair twice" else [])
    return dict(samples=at, pairs=pairs, rows=rows, copies=copies, twins=twins, runs=runs, plain=plain, used=used[:D * at], squared=squared)


@lru_cache(None)
def counts(kind):
    """Samples, pairs, pairs with a hidden slot, read pairs, opened squares, openings from the first round of the program on (all attempts kept), and the row sums of B on read pairs."""
    x = layout(kind)
    keys, masks, pl = x["rows"]["product", 0]
    read = {(int(keys[p, l]) // D, int(m) // D) for m, p in zip(masks, pl) for l in range(3)}
    read |= {(int(a) // D, int(b) // D) for t in x["twins"].values() for a, b in zip(t[0][::D], t[1][::D])} | {(s, s) for s in x["squared"]}
    if len(x["copies"]):
        read |= {(int(x["rows"]["test", a][1][D * b]) // D, int(x["copies"][D * b]) // D) for a in range(kind) for b in range(11)}
    assert read <= set(x["pairs"])
    degree = np.zeros(x["samples"], int)
    for a, b in read:
        degree[a] += 1
        degree[b] += 1
    later = sum(3 * (len(r[0]) - 1) for r in x["rows"].values())
    opened = sum(len(r) for name, r in x["runs"] if name == "source") + (2816 * kind if isinstance(kind, int) else 0)
    if kind == "reshare":
        rest = 6 + 8960 + 3 * 2946
    elif isinstance(kind, str):
        rest = 6 + 2 * 5632 * (kind == "key") + 8960 + 4096 + 2816 + 132 + 2946 + 127 + 234 + 6 + 2 + 156 + 5895 + 2
    else:
        rest = 3 * 2946 + 2816 + kind * (5632 + 128 + 426 + 320 + 2 * 2816 + 256 + 611 + 234 + 2 + 121)
    signs = np.bincount(np.concatenate([r // D for name, r in x["runs"] if name == "source"] + [t[0] // D for name, t in x["twins"].items() if name == "sign"] + [np.zeros(0, int)]))
    return dict(samples=x["samples"], pairs=len(x["pairs"]), hidden=len(x["pairs"]) - int((signs == D).sum()), read=sorted(read), opened=opened, later=later, openings=later + rest, degree=degree)


def norm(kind):
    """An upper bound on the norm of B on read pairs, from a positive vector on each component (Collatz and Wielandt), in exact arithmetic."""
    from fractions import Fraction
    c, near = counts(kind), {}
    for a, b in c["read"]:
        near.setdefault(a, []).append(b)
        near.setdefault(b, []).append(a)
    v = {a: 1.0 for a in near}
    for _ in range(200):
        w = {a: v[a] + sum(v[b] for b in near[a]) for a in near}
        top = {}
        for a in near:
            top[a] = max([w[a]] + [w[b] for b in near[a]] + [w[e] for b in near[a] for e in near[b]])
        v = {a: w[a] / top[a] for a in near}
    v = {a: int(x * 10**6) + 1 for a, x in v.items()}
    return max(Fraction(sum(v[b] for b in near[a]), v[a]) for a in near)


# Classes of sessions. A chain (m, a) is Chain(m; a). A class is named by the attempts (0 for key sessions) and the most signers. g, bn, B and t serve the proof only.
SHARED = dict(Q=Q, w=132, pm=(41, 5 * 2**110), lg=(44, 9 * 2**117), lg2=(44, 21 * 2**116), mu2=27 * 2**101, zbits=62, B=5.2, t=14.24)
PROBE = {10: 9 * 2**124, 17: 27 * 2**122, 32: 19 * 2**122}
FIELDS = ("samples", "pairs", "g", "cut", "nz", "y", "br", "bz", "bn", "bL", "h", "mu")
LINES = {
    (0, 32): (291, 395, 0.7, 50, (16, 121 * 2**35), (19, 101 * 2**45), 791 * 2**103, 109 * 2**114, 137 * 2**47, 103 * 2**124, 27 * 2**122, 37 * 2**103),
    (4, 10): (1330, 1506, 0.62, 50, (16, 61 * 2**36), (20, 65 * 2**45), 895 * 2**105, 29 * 2**118, 289 * 2**47, 47 * 2**125, 23 * 2**123, 21 * 2**105),
    (4, 17): (1330, 1506, 0.62, 50, (16, 2**42), (19, 81 * 2**46), 895 * 2**105, 13 * 2**119, 149 * 2**48, 77 * 2**124, 29 * 2**122, 89 * 2**103),
    (4, 32): (1330, 1506, 0.62, 49, (16, 65 * 2**36), (19, 19 * 2**48), 895 * 2**103, 89 * 2**115, 151 * 2**48, 11 * 2**127, 3 * 2**125, 91 * 2**103),
    (8, 10): (2576, 2849, 0.605, 50, (16, 2**42), (20, 61 * 2**46), 27 * 2**111, 25 * 2**119, 413 * 2**47, 69 * 2**124, 17 * 2**123, 31 * 2**105),
    (8, 17): (2576, 2849, 0.605, 49, (16, 65 * 2**36), (20, 93 * 2**45), 27 * 2**109, 85 * 2**116, 209 * 2**48, 87 * 2**124, 2**127, 127 * 2**103),
    (8, 32): (2576, 2849, 0.605, 48, (16, 69 * 2**36), (19, 45 * 2**47), 27 * 2**107, 47 * 2**116, 435 * 2**47, 43 * 2**125, 3 * 2**125, 69 * 2**104),
}
CLASSES = {k: dict(SHARED, **dict(zip(FIELDS, v)), top=k[1], h2=PROBE[k[1]]) for k, v in LINES.items()}


def klass(kind, signers):
    """The class of a session, or None if C1 refuses it."""
    fits = [k for k in CLASSES if k[0] == (kind if isinstance(kind, int) else 0) and signers <= k[1]]
    return CLASSES[min(fits)] if fits else None
