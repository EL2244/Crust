"""The rows, read from the tables of section 3 of the specification, and the rows for tests that it names."""
import re
from functools import cache
from math import isqrt, lcm
from pathlib import Path

from fips import MLDSA

SPEC = (Path(__file__).resolve().parents[3] / "specs" / "rime-earned.md").read_text()
ORDER = ("kind format T N h b1 bW bA bB L0 L L1 L2 m hW hA hB cW cA cB d0 cap S0 ng nk nl pk sq K D C lm R1 R2 X1 X2 gam nb1 nb2 "
         "chi a1 a2 nr fm fe nc lv dl").split()
FIXED, PIECES, GROUPS = 1, 2, 3
TABLES = [x.splitlines() for x in re.findall(r"^(row .*?)\n~~~".replace("~", chr(96)), SPEC, re.S | re.M)]
NUMBERS = sorted({int(line.split()[0]) for _, *lines in TABLES for line in lines})


def columns(head): return head.replace("''", "2").replace("'", "1").split()[1:]


class Row:
    """L1 and L2 stand for L' and L''. sizes[k] lists vk, w(k, 1), w(k, 2), ... stored says that rho is fixed."""

    def __init__(self, number):
        self.__dict__.update({name: 0 for name in ORDER}, counts=[0], sizes={}, number=number, stored=False)
        for head, *lines in TABLES:
            for line in (x for x in lines if int(x.split()[0]) == number):
                for name, x in zip(columns(head), line.split(None, len(columns(head)))[1:]):
                    numbers = [[int(y) for y in re.findall(r"\d+", part)] for part in x.split(";")]
                    setattr(self, name, {k: v for k, *v in numbers} if name == "sizes" else numbers[0] if name == "counts" else int(x))

    def set(self, **values):
        self.__dict__.update(values)
        return self

    dsa = property(lambda P: MLDSA[P.format])
    N1 = property(lambda P: 256 * P.dsa.l)
    N2 = property(lambda P: 256 * P.dsa.k)
    scored = property(lambda P: range(1, P.dsa.k))
    terms = property(lambda P: P.dsa.tau - 1)
    dW = property(lambda P: 523776 // P.L0)
    dA = property(lambda P: 523776 // P.L)
    dB = property(lambda P: P.dA // P.L1)
    g = property(lambda P: P.N - P.T + 1)
    first = property(lambda P: int(P.kind != GROUPS))  # the number of the first party
    parties = property(lambda P: range(P.first, P.first + P.N))

    @property
    def odd(P):
        whole = lcm(*range(1, min(P.T, P.g) + 1))
        return whole // (whole & -whole)

    @property
    def den(P): return {FIXED: 1, PIECES: 2**12 * P.odd, GROUPS: lcm(*range(1, P.g + 1))}[P.kind]

    def record(P):
        v = [P.number, *(getattr(P, name) for name in ORDER), len(P.counts), *P.counts, *(y for k, x in P.sizes.items() for y in [k, *x])]
        return b"".join((x % 2**64).to_bytes(8, "little") for x in v)


def short(number, r, samples):
    """Row r under another number, with a short key check if it has one."""
    P = Row(r).set(number=number, stored=number >= 96 and number not in range(211, 217))
    if P.nc:
        shares = [x * samples // P.nc for x in P.counts[:-1]]
        P.set(nc=samples, counts=[x + 3 * isqrt(x) + 2 for x in shares] + P.counts[-1:])
    return P


@cache
def row(number):
    if number in NUMBERS:
        return Row(number)
    for shift in 64, 96:
        if number - shift in NUMBERS:
            return short(number, number - shift, 1024)
    small = {201: (1, 3, 3), 202: (10, 3, 3), 203: (5, 3, 5), 204: (12, 3, 5), 205: (14, 7, 10), 206: (14, 7, 10)}
    base = number - 10 * (number > 210)
    if base not in small:
        return None
    r, T, N = small[base]
    P = short(number, r, 256).set(T=T, N=N, K=3, D=4, C=16)
    if N == 5:
        P.set(gam=932, sizes={2: [1059, 1392, 521]}, R1=P.X1 * 150143 // 100000 + 1, R2=P.X2 * 150143 // 100000 + 1)
    if N == 10:
        h, m0 = {205: (2, 2378), 206: (3, 1972)}[base]
        P.set(h=h, R1=-(-m0 * P.X1**2 * 2**20 // 10**9), R2=-(-m0 * P.X2**2 * 2**20 // 10**9))
    return P
