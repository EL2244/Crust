"""Hostile files under a centred row: a file that is named after Open, and a row 0 that is refined or scored.

Run: python3 rime_levers_centred_files.py   (about a minute)

It plays the first two moves of section 5 of proofs/rime-capped-levers.md on the nine parties of rime_levers_centred_toy.py, at 4,096 indices. Party 0 is honest, and the coordinator lies.
A file is the stored basis and one vector of entries under q / 2. The coordinator finds the vector by a linear system modulo q, from the public matrix and from indices that Open has shown.
Such a vector is long, so no signature follows. The gain is the set on which an honest party tests and responds.
Real are the matrix, nonces, pads, commitments, offsets, scores and sets. Draws and nearest plane use floating point, and files travel as objects.
For a late file the judge reads the set that party 0 forms at Refine. On row 0 it applies the rule of the other rows to the indices of a session, and no party refines there.
"""
import sys
from copy import copy

import numpy as np

import rime_levers_centred_toy as T
from _rime_capped_parts import CELL, ML, Q, mat_vec, scores, turn

SESSIONS = 20


class Holder(T.Party):
    """The request of Open names a file, and the state keeps it. With the rule dropped, Refine reads the file of its own request."""
    keeps = True
    def open(p, cms, total, file): p.file = file; return super().open(cms, total)
    def refine(p, sds, named, file): p.g.pub = p.file if p.keeps else file; return super().refine(sds, named)


def filed(true, v):
    """The file with this vector in place of the short one."""
    x = copy(true); x.centre = true.centre; x.v = true.v.copy(); x.v[0] = 0; x.v[0, :len(v)] = ML.centred(v)
    x.t0 = np.stack([turn(mat_vec(true.ahat, x.v[0] % Q, T.Z), a) for a in range(512)]); x.turns = (x.t0[:, 256:] % Q).astype(np.int32)
    return x


def opened(g, file):
    """Commit and Open on this file. Gives the first seeds and the low indices of attempt 0."""
    cms, sw = zip(*[p.commit() for p in g.parties]); total = sum(sw) % (16 * g.n); sds = [p.open(cms, total, file) for p in g.parties]
    return sds, (g.low(total, sds)[0] % g.n).astype(np.uint8)


def solved(true, M, low, pin, aim):
    """The file whose index 0 puts the pinned places of rows 1 to 5 at these indices."""
    centre = true.centre(low[:256].tobytes(), 0)[1][256:]
    return filed(true, T.solve(M[pin, :len(pin)], (aim - low[256:][pin].astype(np.int64)) * true.step - centre[pin]))


def late(g, true, M, want, pin, aim, how, count=SESSIONS):
    """How often party 0 forms a set for attempt 0, and the mean share of this set that lies in want, read in the rows that want meets.
    dropped and kept: the file is made after Open and named at Refine, with index 0. ahead: it is made on the indices of the session before and named at Open, with the best index."""
    p, got, low = g.parties[0], [], opened(g, true)[1]; p.keeps = how != "dropped"
    for _ in range(count):
        file = solved(true, M, low, pin, aim) if how == "ahead" else true
        sds, low = opened(g, file)
        file = file if how == "ahead" else solved(true, M, low, pin, aim)
        p.refine(sds, [file.steer(low) if how == "ahead" else 0] * g.K, file)
        if p.sets[0] is not None:
            I = p.sets[0] - 256; got.append(np.isin(I[np.isin(I // 256, want // 256)], want).mean())
    return len(got), np.mean(got or [0])


def row_zero(g, file, low, i):
    """The indices of row 0 at each turn, under monomial i."""
    o = (file.centre(low[:256].tobytes(), i)[1][:256] + file.t0[:, :256]) % Q
    return (low[:256] + (o + g.step[0] // 2) // g.step[0]) % file.n0


def refined(g, file, want, count=60):
    """The share of the places of row 0 nearest an edge that lie in want, turned as the named index turns the vector, over attempts whose best index passes the score."""
    rng, got = np.random.default_rng(4), []
    for _ in range(count):
        low = opened(g, file)[1]; e = file.steer(low); ties = rng.integers(0, 2**32, 1536)
        if file.places(low, e, ties) is not None:
            x = row_zero(g, file, low, e // 512)[e % 512]
            got.append(np.isin(np.argsort(abs(2 * x - file.n0) * 2**32 + ties[:256])[:file.m], (want + e) % 256).mean())
    return len(got), np.mean(got)


def bound(parts, chance, m=1 << 19, th=0.0015):
    """The least bound that a sum of scores of uniform indices meets with this chance. parts holds tables of scores and numbers of places."""
    f, z, top = 1, 0, 0
    for score, n in parts:
        p = np.bincount(score) * np.exp(-th * np.arange(score.max() + 1)) / len(score)
        f, z, top = f * np.fft.rfft(p / p.sum(), m) ** n, z + n * np.log(p.sum()), top + int(n * score.mean())
    f = np.maximum(np.fft.irfft(f, m), 0); f[f < 1e-13] = 0
    return int(np.searchsorted(np.cumsum(f[:top] * np.exp(th * np.arange(top) + z)), chance))


def scored(g, file, count=12):
    """The mean number of indices that pass, with the score on rows 1 to 5 and on all six rows. Both bounds let 4 of J pass on uniform indices."""
    zero = scores(*np.sqrt(g.T * np.array([g.vw, g.vb])), 0, file.n0)[0]; six, got = bound([(file.score[:file.n], 1280), (zero, 256)], 4 / file.J), []
    for _ in range(count):
        low = opened(g, file)[1]; five = file.all(low, range(file.centres))
        got.append(((five <= file.s0).sum(), (five + np.concatenate([zero[row_zero(g, file, low, i)].sum(1) for i in range(file.centres)]) <= six).sum()))
    return np.mean(got, 0)


if __name__ == "__main__":
    ok = []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    g = T.Group(9, T.load()); g.parties = [Holder(g, i) for i in range(9)]; true, rng, n = g.pub, np.random.default_rng(1), g.n[-1]
    M = np.stack([mat_vec(g.ahat, r, T.Z)[256:] for r in np.eye(1280, dtype=np.int64)], 1)
    want = np.concatenate([256 * r + rng.choice(256, true.m, replace=False) for r in range(5)]); rest = rng.permutation(np.setdiff1d(np.arange(1280), want))
    line = "%s: a set passes the score in %d of %d sessions%s; under the rule in %d; named at Open, on older indices and with the best index, in %d, with %.2f"
    def play(text, want, pin, at, test, count=SESSIONS, part="it"):
        a, b, c = (late(g, true, M, want, pin, np.where(np.isin(pin, want), at, 0), how, count) for how in ("dropped", "kept", "ahead"))
        check(line % (text, a[0], count, ", with %.2f of %s on the chosen places" % (a[1], part) if a[0] else "", b[0], *c), test(*a) and b[0] <= count // 10 and c[0] >= .8 * count and abs(c[1] - true.m / 256) < (.03 if count > 1 else .08))
    print("a file named after Open, with its vector on polynomial 0:")
    play("200 chosen places and 56 others at centres", want, np.append(want, rest[:56]), 0, lambda a, b: a >= 15 and b == 0)
    play("200 chosen places at edges and 56 others at centres", want, np.append(want, rest[:56]), n // 2, lambda a, b: a == 0)
    play("all of row 1, with 40 chosen places a quarter of a cell from the centre and the others at centres", want[:true.m], np.arange(256), n // 4, lambda a, b: a >= 15 and b == 1, part="its places in this row")
    s = true.score[:n]; f = np.cumsum(np.fft.irfft(np.fft.rfft(np.bincount(s) / n, 1 << 19) ** 1024))
    print("   with 256 places at centres an index passes with chance %.2f at the bound for 4,096 indices, and %.2f at the bound for 2^16" % (f[true.s0], f[bound([(s, 1280)], 4 / 2**16)]))
    print("the same with a vector on all five polynomials, as a file on a basis may hold:")
    play("all 1,280 scored places, with 200 chosen", want, np.arange(1280), n // 4, lambda a, b: a == 1 and b == 1, 1)
    print("a file named at Open, whose vector moves 40 chosen places of row 0 by half a cell:")
    zero = rng.choice(256, true.m, replace=False); hostile = filed(true, T.solve(T.A00, np.isin(np.arange(256), zero) * (CELL // 2)))
    a, b = refined(g, hostile, zero), refined(g, true, zero)
    check("if row 0 were refined, a turn of these places would fill %.2f of its set (%d of 60 attempts pass the score), and %.2f under the true file (%d of 60)" % (a[1], a[0], b[1], b[0]), a[1] > .8 and b[1] < .25 and min(a[0], b[0]) > 50)
    a = scored(g, true)
    check("if row 0 were scored, %.0f of %d indices would pass under the true file, where the bound counts 4; on rows 1 to 5 alone %.1f pass" % (a[1], true.J, a[0]), a[1] > 1000 and a[0] < 8)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
