"""Section 8 of moulin-unaided.md. Of the frame of M', C12 tests the first byte alone."""
import numpy as np
from . import signing as sg, fips204 as fips
from .batch import Ext, parts
from .channel import Run
from .encoding import Abort, Hash, counted, unpack
from .field import P, q, mul, embed, NTT_P, conj_slots, Y_POWERS
from .party import key_file
from .rows import Claim

_V = np.ones((427, 429), dtype=np.int64)
for _k in range(1, 427):
    _V[_k] = mul(_V[_k - 1], np.arange(1, 430))


def cover(delta):
    """delta holds the 429 check shares of the cover rows."""
    return (mul(_V[None], delta.T[:, None, :]).sum(axis=2) % P).ravel()[:1280]


def test_claim(b, at, c):
    d = parts(b.D)[0]
    uf, gf = sg.u_slot_factors(c), sg.gamma_factors(b.ps, c)
    xf = mul(conj_slots(NTT_P(d[:2816].reshape(11, 256))) * b.ps.by_poly(b.ps.g) % P, uf)
    a = np.concatenate([xf.ravel(), uf, gf, [1]])
    return Claim(at["test"], embed(a), embed(mul(gf, d[2816:2944]).sum() % P))


def request(sid, which, Mp):
    """The parts of a request."""
    return [sid, counted(which), Mp]


def willing(place, sid, share, Mp):
    if ("sign", sid, Mp) not in place.told:     # a consent names no sharing here, so none is compared with the batch's
        return False
    if Mp[:1] == b"\xff":
        return share.mark and Mp == key_file(share.committee, share.name, share.rho, share.t)
    return Mp[:1] in (b"\x00", b"\x01")


def online(place, sid, which, Mp):
    b = place.batches.get(sid)
    if place.i:
        if not (b and willing(place, sid, b.share, Mp) and which and which == sorted(set(which)) and all(a in b.att for a in which)):
            raise Abort("C12")
        place.spend(("sign", sid, Mp))
    return (yield from _rounds(b, {a: b.att.pop(a) for a in which if a in b.att}, Mp))


def _rounds(b, att, Mp):
    if not att:
        return {}
    run = Run(b.run.idx, b.run.S, keys=b.run.keys)
    run.rno, run.dg = 1, Hash("sign", b.dg, counted(list(att)), Mp)

    def fields(vals):
        both = np.concatenate([v.ravel() for v in vals.values()])
        return run.padded_sums([("online-%d" % run.rno, both, False)], "online", bytes([run.rno]), run.dg)

    def send(vals):
        name = "online-%d" % run.rno
        got = yield from run.round(*fields(vals))
        return dict(zip(vals, got[name].reshape(len(vals), -1)))

    for at in att.values():
        at["W"] = Claim(at["digit"], Y_POWERS, at["dw"].reshape(256, 3))
    W = yield from send({a: at["W"].share(run.lead) for a, at in att.items()})
    mu = fips.mu_of(sg.public_key(b.share.rho, b.share.t), Mp)
    pick = {a: sg.Pick(mu, sg.Unpack(W[a], b.A, at["y_pub"]), b.A) for a, at in att.items()}
    run.dg = Hash("pick", run.dg, *[p[0].to_bytes(2, "little") + p[2] if p else b"" for p in pick.values()])
    att = {a: at for a, at in att.items() if pick[a]}
    if not att:
        return {}
    for a, at in att.items():
        at["v"] = test_claim(b, at, pick[a][3])
    v = yield from send({a: at["v"].share(run.lead)[0, :1] for a, at in att.items()})
    masked = {}
    for a, at in att.items():
        accept = Claim(at["cell"], embed(sg.Admitted(b.ps, int(v[a][0])).astype(np.int64)), embed(P - 1))
        delta = at["W"].check_shares(W[a].reshape(256, 3)).sum(axis=0) + at["v"].check_shares(embed(v[a]))[0] + accept.check_shares(0)[0]
        masked[a] = (delta - at["cover"].m[:3, 0]) % P
    dt = yield from send(masked)
    last = {}
    for a, at in att.items():
        last[a] = np.zeros(1280, dtype=np.int64)
        if run.computes:
            cov = cover(Claim(at["cover"], Y_POWERS[0], embed(Ext(dt[a]))).check_shares(0))
            last[a] = (sg.response_share(at["y"], pick[a][3], b.s1).ravel() + cov) % P
    fs = fields(last)
    reply = yield ("last", run.rno, fs, {f.name: f.value for f in fs} if run.computes else {})
    if run.computes:
        return None
    out, totals = {}, unpack(reply["online-4"], 1280 * len(att), P).reshape(-1, 1280)
    for (a, at), total in zip(att.items(), totals):
        why = []
        sig = sg.Assemble((total % q).reshape(5, 256), pick[a], at["y_pub"][:5], b.A, b.share.t, Mp, why)
        out[a] = dict(sig=sig, why=why, total=total)
    return out
