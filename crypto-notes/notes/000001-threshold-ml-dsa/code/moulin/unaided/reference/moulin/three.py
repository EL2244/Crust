"""moulin-unaided-three-rounds.md: the variant with three online rounds."""
import functools
import numpy as np
from . import signing as sg, params, fips204 as fips
from .batch import Batch, Ext, key_rows, key_claim, lagrange_hash, dither_streams, load_share
from .channel import Field, Run, RAW, xor
from .encoding import Abort, G, Hash, PRF, counted, pack, unpack
from . import program
from .plain import make_engine as Engine
from .field import P, q, mul, lagrange, INTT_P
from .online import test_claim, willing
from .party import BATCH3, image, read_task
from .rows import Claim, AssertZero

W14 = 2**14


# ---- 1 The two sets

def Select(ps, v):
    ok = sg.Admitted(ps, v)
    j = next(j for j in range(120) if ok[j] and not ok[(j + 1) % 120])
    J1, J2 = [], []
    while j % 8 != 7 and ok[j]:
        J1.append(j)
        j = (j - 1) % 120
    while len(J2) < 7 and all(ok[(j - k) % 120] for k in range(8)):
        J2.append(j // 8)
        j = (j - 8) % 120
    while len(J1) < 7 and ok[j]:
        J1.append(j)
        j = (j - 1) % 120
    return J1, J2


def vanishing(points):
    """Eight coefficients, from degree 0, of the product of X - j."""
    f = [1] + [0] * 7
    for j in points:
        f = [((f[k - 1] if k else 0) - j * f[k]) % P for k in range(8)]
    return f


# ---- 3 Loading

def mask_stream(sid, i, a, ws):
    s = G("mask", sid, i, a, ws)
    return s.read(64), s.uniform(1536, W14)


def hide_stream(sid, i, a, dg, ks):
    return G("hide", sid, i, a, dg, pack(ks, P)).uniform(1280, q)


def padded(run, name, v, m, purpose, *inp):
    val = pack((v.ravel() + run.zs(v.size, m, purpose, *inp)) % m, m) if run.computes else None
    return Field("sum", name, run.S, [(m, v.size)], val)


def batch(place, tk):
    kind, n_a, com_hash, S, name = read_task(tk)
    i, share = place.i, place.shares.get(name)
    if i and not (kind == BATCH3 and len(tk) == 6 and share and share.img == image(share.rho, share.t) and share.committee.hash() == com_hash
                  and i in S and S == sorted(set(S)) and len(S) >= share.committee.T
                  and 1 <= S[0] and S[-1] <= share.committee.N and n_a in range(4, 33, 4)
                  and len(S) <= params.select(len(S), share.committee.key_set).size and (n_a <= 28 or len(S) <= 113)
                  and share.committee.key_set in (0, 3)):
        Run(i, [i]).need(False, "C1")
    run = Run(i, S, place.hk, place.rand if i else None, share.keys)
    mpc, ps, A = Engine(run, "batch", n_a, False, len(S), share.crs), params.select(len(S), share.committee.key_set), sg.matrix(share.rho)
    n_l = 2 * len(S) + 2
    yield from run.start(tk, S)
    got = yield from run.round(run.toss_commit((1, 2, 3), S), *mpc.upload())
    coms = run.commitments(got, (1, 2, 3))
    mpc.uploaded(got)
    got = yield from run.round(run.toss_echo(1, S, S), *mpc.key_step())
    got = yield from run.round(*mpc.products(got, run.toss_total(1, S, coms[1], got["toss-1"])))
    out = yield from mpc.program(lambda cx: program.batch(cx, n_a, ps, len(S)), got, 11)
    yield from mpc.final_check(coms, S)
    M = np.concatenate([mpc.value(out[k]) for k in ("m", "m1", "m2")])
    ties, live = out["ties"], np.array(out["live"], dtype=np.int64)
    krows = key_rows(mpc, out)
    test = mpc.rows(out["test"], [(np.s_[:, :2816], ties["t19"]), (np.s_[:, 2816:3072], ties["t20"]),
                                  (np.s_[:, 3072:3200], ties["t13"][:128 * n_a]), (np.s_[live, 3200], [ties["e"][a] for a in live])])
    alive = np.repeat(np.isin(np.arange(n_a), live), 2 * n_l)
    lock = mpc.rows([r for a in out["lock"] for l in a for r in l],
                    [(np.s_[:, :2], ties["t13"][128 * n_a:]), (np.s_[alive, 2:], [ties["cell"][a] for a in live])])
    phi = mpc.value(out["phi"]).reshape(n_a, 3)
    # loading
    lw, dg, n = lagrange_hash(S), run.dg, len(live)
    x = (INTT_P(test.m[live, :2816].reshape(n, 11, 256)) + run.zs(2816 * n, P, "nonce-pad", dg, lw).reshape(n, 11, 256)) % P
    y, ws, ks, wc, w = [None] * n, [None] * n, np.zeros((n, 6), dtype=np.int64), b"", np.zeros((n, 1536), dtype=np.int64)
    if i:
        for k, a in enumerate(map(int, live)):
            ybar = sg.lift_round(ps, x[k], sg.dither(ps, dither_streams(run, a, dg)))
            ws[k] = run.draw("dither", "mask-seed", a, dg).read(64)
            ks[k] = run.draw("dither", "lock-seed", a, dg).uniform(6, P)
            com, stream = mask_stream(run.sid, i, a, ws[k])
            y[k], w[k], wc = ybar[:5], (sg.rd(A.abar(ybar)).ravel() + stream) % W14, wc + com
    got = yield from run.round(padded(run, "load", load_share(run, share, M), P, "load", dg, lw),
                               Field("list", "load-wc", S, [(RAW, 64 * n)], wc),
                               padded(run, "load-w", w, W14, "load-w", dg, lw))
    D, dw = got["load"], got["load-w"].reshape(n, 1536)
    b = Batch()
    b.s1 = ((lagrange(S, q)[S.index(i)] * share.sq + run.zs(1280, q, "share", dg, lw)) % q).reshape(5, 256) if i else None
    yield from AssertZero(run, "load", [key_claim(krows, D)])
    run.ck = None
    b.run, b.share, b.ps, b.A, b.D, b.dg, b.three = run, share, ps, A, D, run.dg, True
    b.att = {}
    for k, a in enumerate(map(int, live)):
        x_pub = INTT_P(test.tie[a, :2816].reshape(11, 256))
        b.att[a] = dict(y=y[k], ws=ws[k], ks=ks[k], wc=[e[64 * k:64 * k + 64] for e in got["load-wc"]], dw=dw[k],
                        y_pub=sg.lift_round(ps, x_pub, np.zeros_like(x_pub)), test=test.pick(np.s_[a:a + 1]), phi=phi[a],
                        lock=lock.pick(np.s_[2 * n_l * a:2 * n_l * (a + 1)]))
    place.batches[run.sid] = b
    return run.sid


# ---- 4 Signing online

def guards(n, p):
    """The places that place p guards, in rising order."""
    out = [(p + d) % n for d in range(1, (n - 1) // 2 + 1)]
    if n % 2 == 0 and p < n // 2:
        out.append(p + n // 2)
    return sorted(out)


def gate_part(run, guarded, guard):
    other = guard if guarded == run.idx else guarded
    return PRF(run.keys[other], "gate", guarded, guard, run.dg).read(32)


def gate_key(parts):
    return functools.reduce(xor, parts, bytes(32))


def gate_message(run, seeds):
    S, i = run.S, run.idx
    p = S.index(i)
    gk = gate_key([gate_part(run, i, S[g]) for g in range(len(S)) if p in guards(len(S), g)])
    return xor(seeds, G("gate", run.dg, i, gk).read(len(seeds))) + b"".join(gate_part(run, S[t], i) for t in guards(len(S), p))


def gate_open(S, dg, size, messages):
    """The coordinator forms all gate keys and removes the streams."""
    parts = {t: [] for t in range(len(S))}
    for p, m in enumerate(messages):
        mine = guards(len(S), p)
        if len(m) != size + 32 * len(mine):
            raise Abort("C3", "length")
        for k, t in enumerate(mine):
            parts[t].append(m[size + 32 * k:size + 32 * k + 32])
    return [xor(m[:size], G("gate", dg, S[p], gate_key(parts[p])).read(size)) for p, m in enumerate(messages)]


def lock_claim(rows, n_l, dt, v, F):
    a, const = np.zeros((2, n_l, 9, 3), dtype=np.int64), np.zeros((2, n_l, 3), dtype=np.int64)
    a[:, :, 0, 0], a[:, :, 1, 0] = 1, -v % P
    const[:, :, 0] = Ext(dt)[:n_l]
    for l in range(2):
        a[l, :, 2:, 1], const[l, :, 1] = F[l][1:], F[l][0]
    return Claim(rows, a.reshape(-1, 9, 3), const.reshape(-1, 3))


def locks(delta, n_s):
    """delta has shape (2, n_l, 3). Returns (2, 2|S|, 3)."""
    V = np.array([[pow(j, k, P) for j in range(1, 2 * n_s + 3)] for k in range(2 * n_s)], dtype=np.int64)
    return mul(V[None, :, :, None], delta[:, None, :, :]).sum(axis=2) % P


def online(place, sid, which, Mp):
    b = place.batches.get(sid)
    if place.i:
        if not (b and willing(place, sid, b.share, Mp) and which and which == sorted(set(which)) and all(a in b.att for a in which)):
            raise Abort("C12")
        place.spend(("sign", sid, Mp))
    return (yield from rounds(b, {a: b.att.pop(a) for a in which if a in b.att}, Mp))


def rounds(b, att, Mp):
    if not att:
        return {}
    S, sid = b.run.S, b.run.sid
    run = Run(b.run.idx, S, keys=b.run.keys)
    run.rno, run.dg = 1, Hash("sign", b.dg, counted(list(att)), Mp)
    n_l = 2 * len(S) + 2
    # round 1
    f = Field("list", "seeds", S, [(RAW, 64 * len(att))])
    if run.computes:
        f.own = b"".join(at["ws"] for at in att.values())
        f.value = gate_message(run, f.own)
    f.unwrap = functools.partial(gate_open, S, run.dg, 64 * len(att))
    seeds = (yield from run.round(f))["seeds"]
    mu, pick = fips.mu_of(sg.public_key(b.share.rho, b.share.t), Mp), {}
    for k, (a, at) in enumerate(att.items()):
        wt = at["dw"] + sg.rd(b.A.abar(at["y_pub"])).ravel()
        for j, e, wc in zip(S, seeds, at["wc"]):
            com, stream = mask_stream(sid, j, a, e[64 * k:64 * k + 64])
            run.need(com == wc, "C15")
            wt = wt - stream
        pick[a] = sg.Pick(mu, wt % W14, b.A)
    run.dg = Hash("pick", run.dg, *[p[0].to_bytes(2, "little") + p[2] if p else b"" for p in pick.values()])
    att = {a: at for a, at in att.items() if pick[a]}
    if not att:
        return {}
    # round 2
    vals = []
    for a, at in att.items():
        c = test_claim(b, at, pick[a][3])
        vals.append(np.concatenate([c.share(run.lead)[0, :1], (c.check_shares(0)[0] - at["phi"]) % P]))
    got = yield from run.round(padded(run, "online-2", np.array(vals), P, "online", bytes([2]), run.dg))
    got = dict(zip(att, got["online-2"].reshape(-1, 4)))
    # round 3
    hide_dg = run.dg
    lk, z, sets = np.zeros((len(att), 2, 2 * len(S), 3), dtype=np.int64), np.zeros((len(att), 1280), dtype=np.int64), {}
    for k, (a, at) in enumerate(att.items()):
        v, dt = int(got[a][0]), got[a][1:]
        sets[a] = Select(b.ps, v)
        if run.computes:
            p = S.index(run.idx)
            lk[k] = locks(lock_claim(at["lock"], n_l, dt, v, [vanishing(s) for s in sets[a]]).check_shares(0).reshape(2, n_l, 3), len(S))
            lk[k, :, 2 * p:2 * p + 2] += at["ks"].reshape(2, 3)
            z[k] = sg.response_share(at["y"], pick[a][3], b.s1).ravel() + hide_stream(sid, run.idx, a, hide_dg, at["ks"])
    fs = [padded(run, "locks", lk % P, P, "online", bytes([3]), run.dg), padded(run, "z", z % q, q, "online", bytes([4]), run.dg)]
    reply = yield ("last", run.rno, fs, {f.name: f.value for f in fs} if run.computes else {})
    if run.computes:
        return None
    out = {}
    lk, z = unpack(reply["locks"], lk.size, P).reshape(lk.shape), unpack(reply["z"], z.size, q).reshape(z.shape)
    for k, (a, at) in enumerate(att.items()):
        out[a] = dict(sig=None, why=[], lock=0, sets=sets[a])
        for l in (2, 1):
            total = z[k] - sum(hide_stream(sid, j, a, hide_dg, lk[k, l - 1, 2 * p:2 * p + 2]) for p, j in enumerate(S))
            sig = sg.Assemble((total % q).reshape(5, 256), pick[a], at["y_pub"][:5], b.A, b.share.t, Mp, out[a]["why"])
            if sig:
                out[a].update(sig=sig, lock=l)
                break
    return out
