"""Section 7 of moulin-unaided.md."""
import numpy as np
from . import block, grid, signing as sg, params
from .channel import Run
from .deal import NK
from .encoding import Hash, pack
from . import program
from .plain import make_engine as Engine
from .field import P, q, mul, fmul, lagrange, INTT_P, Y_POWERS
from .party import BATCH, BLOCK, image, read_task
from .rows import Claim, AssertZero

_j = np.arange(1, 430, dtype=np.int64)
_EXT = np.stack([(_j - 2) * (_j - 3) // 2, -(_j - 1) * (_j - 3), (_j - 1) * (_j - 2) // 2], axis=1) % P


def Ext(phi):
    """Ext_j(phi) for j = 1 .. 429."""
    return mul(_EXT, phi[..., None, :]).sum(axis=-1) % P


def parts(v):
    return v[:2946], v[2946:2949], v[2949:]


def key_rows(mpc, out):
    return mpc.rows(out["keyrows"], [(np.s_[:, 3:6], out["ties"]["k9"]), (np.s_[:, 6:], out["ties"]["k17"])])


def key_claim(rows, D):
    d, d1, d2 = parts(D)
    d, d2 = d.reshape(982, 3), d2.reshape(982, 3)
    a = np.concatenate([np.broadcast_to(fmul(d1[None], Y_POWERS), (982, 3, 3)), fmul(d[:, None, :], Y_POWERS),
                        np.broadcast_to(Y_POWERS, (982, 3, 3))], axis=1)
    return Claim(rows, a, (fmul(d, d1[None]) - d2) % P)


def attempt_rows(mpc, out, n_a):
    """The four kinds of row of step 3, for all attempts."""
    ties, live = out["ties"], np.array(out["live"], dtype=np.int64)
    test = mpc.rows(out["test"], [(np.s_[:, :2816], ties["t19"]), (np.s_[:, 2816:3072], ties["t20"]),
                                  (np.s_[:, 3072:3200], ties["t13"][:128 * n_a]), (np.s_[live, 3200], [ties["e"][a] for a in live])])
    cell = mpc.rows(out["cell"], [(np.s_[live], [ties["cell"][a] for a in live])])
    digit = mpc.rows(out["digits"])
    cover = mpc.rows(out["cover"], [(np.s_[np.tile(np.arange(429) >= 3, n_a), 0], ties["t13"][128 * n_a:])])
    return live, test, cell, digit, cover


def lagrange_hash(S):
    return Hash("lagrange", pack(lagrange(S, P), P), pack(lagrange(S, q), q))


def dither_streams(run, a, dg):
    """The four streams of each part of attempt a."""
    return [[run.draw("dither", "dither", 4 * (2 * a + part) + k, dg) for k in range(4)] for part in (0, 1)]


def load_share(run, share, M):
    """L_i sh_i - M."""
    return (mul(share.sh, lagrange(run.S, P)[run.S.index(run.idx)]) - M) % P if run.computes else M


class Batch:
    pass


def batch(place, tk):
    kind, n_a, com_hash, S, name = read_task(tk)
    i, share = place.i, place.shares.get(name)
    blocks = share and share.committee.key_set in params.BLOCKS
    if i and not ((kind, n_a) in ([(BLOCK, grid.ATTEMPTS)] if blocks else [(BATCH, n) for n in range(4, 33, 4)]) and len(tk) == 6
                  and share and share.img == image(share.rho, share.t) and share.committee.hash() == com_hash
                  and i in S and S == sorted(set(S)) and len(S) >= share.committee.T
                  and 1 <= S[0] and S[-1] <= share.committee.N
                  and len(S) <= params.select(len(S), share.committee.key_set).size):
        Run(i, [i]).need(False, "C1")
    run = Run(i, S, place.hk, place.rand if i else None, share.keys)
    mpc, ps, A = Engine(run, "block" if blocks else "batch", n_a, seed=share.crs), params.select(len(S), share.committee.key_set), sg.matrix(share.rho)
    yield from run.start(tk, S)
    got = yield from run.round(run.toss_commit((1, 2, 3), S), *mpc.upload())
    coms = run.commitments(got, (1, 2, 3))
    mpc.uploaded(got)
    got = yield from run.round(run.toss_echo(1, S, S), *mpc.key_step())
    coin = run.toss_total(1, S, coms[1], got["toss-1"])
    got = yield from run.round(*mpc.products(got, coin))
    out = yield from mpc.program(lambda cx: block.program(cx, ps, run.sid, coin) if blocks else program.batch(cx, n_a, ps), got, 11)
    yield from mpc.final_check(coms, S)
    M = np.concatenate([mpc.value(out[k]) for k in ("m", "m1", "m2")])
    krows, (live, test, cell, digit, cover) = key_rows(mpc, out), attempt_rows(mpc, out, n_a)
    # 7.2
    lw, dg, n = lagrange_hash(S), run.dg, len(live)
    x = (INTT_P(test.m[live, :2816].reshape(n, 11, 256)) + run.zs(2816 * n, P, "nonce-pad", dg, lw).reshape(n, 11, 256)) % P
    y, w = [None] * n, np.zeros((n, 768), dtype=np.int64)
    if i:
        for k, a in enumerate(live):
            y[k], w[k] = sg.Lift(ps, A, x[k], dither_streams(run, int(a), dg))
    msg = np.concatenate([load_share(run, share, M), ((w - digit.m.reshape(n_a, 768)[live]) % P).ravel()])
    got = yield from run.round(*run.padded_sums([("load", msg, False)], "load", dg, lw))
    D, dw = got["load"][:NK], got["load"][NK:].reshape(n, 768)
    b = Batch()
    b.s1 = ((lagrange(S, q)[S.index(i)] * share.sq + run.zs(1280, q, "share", dg, lw)) % q).reshape(5, 256) if i else None
    yield from AssertZero(run, "load", [key_claim(krows, D)])
    run.ck = None
    b.run, b.share, b.ps, b.A, b.D, b.dg = run, share, ps, A, D, run.dg
    b.att = {}
    for k, a in enumerate(map(int, live)):
        x_pub = INTT_P(test.tie[a, :2816].reshape(11, 256))
        b.att[a] = dict(y=y[k], dw=dw[k], y_pub=sg.lift_round(ps, x_pub, np.zeros_like(x_pub)), test=test.pick(np.s_[a:a + 1]),
                        cell=cell.pick(np.s_[a:a + 1]), digit=digit.pick(np.s_[256 * a:256 * a + 256]),
                        cover=cover.pick(np.s_[429 * a:429 * a + 429]))
    place.batches[run.sid] = b
    return run.sid
