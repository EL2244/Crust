"""Test helpers: small parameters, expected rejections, disabling one check."""

import random, copy, prim, ledger, wallet
from wallet import *


def setup(HJ, G, DL, EP):
    P.HJ, P.G, P.DELTA, P.EPOCH, P.LB, P.DMAX, P.PHI, P.DJ = HJ, G, DL, EP, 1, 8, None, None
    P.MK, P.MA, P.MH, P.SUR, P.FAST = 12, 2, 1, None, False


rnd = random.Random(1)
rb = lambda: rnd.randbytes(32)


def W(L, **k):
    return Wallet(L, rb(), Key(rb()), max(L.e() - 1, 0), **k)


NEG = Counter()


def rejects(name, f):
    try:
        f()
    except Bad as e:
        NEG[name, str(e)] += 1
        return
    raise AssertionError('ACCEPTED: ' + name)


def fund(L, w, v=1000):
    L.block([w.pay(w, 0, rb(), vbal=-v)])
    w.sync()  # a negative vbal is issuance


@contextmanager
def without(check):
    "run with one check disabled"
    keep = prim.need

    def need(c, w):
        if w != check:
            keep(c, w)

    for m in (prim, ledger, wallet):
        m.need = need
    try:
        yield
    finally:
        for m in (prim, ledger, wallet):
            m.need = keep


def mutants(names, suite):
    "disable one check at a time; a mutant is killed if the suite then accepts a negative case"
    for s in names:
        with without(s):
            try:
                suite()
                print('mutant survived', s)
            except AssertionError as e:
                print('mutant killed', s, e)
