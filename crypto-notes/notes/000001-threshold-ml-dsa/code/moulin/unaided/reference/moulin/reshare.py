"""Section 9 of moulin-unaided.md. C1 does not form the image in the old share again, and it does not test that the told old committee is that of the share, the form of the old committee, the size of S against the key set or what a new party's keys were drawn for. No test is made at storing."""
import numpy as np
from .batch import key_rows, key_claim, lagrange_hash, load_share
from .channel import Field, Run, RAW
from .deal import Deal, NK, conversion_rows, sd_claim
from .encoding import Abort, Hash
from . import program
from .plain import make_engine as Engine
from .field import P, q, centred
from .party import RESHARE, Share, image, key_hash, read_task, task
from .rows import mac_call


def reshare(place, role, tk, old, newc, name, rho, t):
    """role is old, new or coordinator. The last five arguments are what the application was told. C1 here leaves out six tests of section 9: the image in the old share, that the told old committee is that of the share, the form of the old committee, the size of S against the key set, keys drawn for a key generation, and the order of a stored key file. A new party does not repeat the test for a share of another key when it stores."""
    S, new = read_task(tk)[3], role == "new"
    news = [128 + j for j in range(1, newc.N + 1)]
    idx = place.i + (128 if new else 0)
    share = None if new else place.shares.get(name)
    if idx:
        ok = (("reshare", old, newc, name) in place.told and newc.well_formed() and newc.number() > old.number() and newc.key_set == old.key_set
              and not set(old.eks) & set(newc.eks) and S == sorted(set(S)) and len(S) >= old.T and 1 <= S[0] and S[-1] <= old.N)
        if new:
            ok = ok and all(s.rho == rho and (s.t == t).all() for s in place.shares.values()) and newc.eks[place.i - 1] == place.ek and tk == task(RESHARE, 0, old, S, name, newc, key_hash(rho, t, image(rho, t)))
        else:
            ok = ok and share and idx in S and old.eks[idx - 1] == place.ek and tk == task(RESHARE, 0, share.committee, S, name, newc, key_hash(share.rho, share.t, share.img))
        if not ok:
            raise Abort("C1")
        place.spend(("reshare", old, newc, name))
    run = Run(idx, S, place.hk, place.rand if idx else None, share.keys if share else None, split=True, new=new)
    mpc, everyone = Engine(run, "reshare", seed=share and share.crs), S + news
    ek = {j: old.eks[j - 1] for j in S} | {128 + j: e for j, e in enumerate(newc.eks, 1)}
    # 1
    yield from run.start(tk, everyone)
    peers = {j: (everyone if j > 128 else news) for j in everyone}
    cts = run.kem_out({j: ek[j] for j in peers[idx] if j != idx}) if idx else {}
    got = yield from run.round(run.toss_commit((4,), news, True), run.toss_commit((1, 2, 3), S), *mpc.upload(),
                               Field("hand", "kem", everyone, [(RAW, 1568)], cts, peers))
    coms = run.commitments(got, (1, 2, 3)) | run.commitments(got, (4,))
    mpc.uploaded(got)
    run.kem_in(place.dk, cts, got["kem"], Hash("task", *tk))
    # 2
    deal = Deal(run, newc.T, {j: j - 128 for j in news})
    M = program.reshare_masks(mpc.at, mpc.B)
    got = yield from run.round(run.toss_echo(1, S, everyone, news, True), *mpc.key_step(), deal.send(M, mpc.at(mpc.B.plain_at["bl"])))
    total1 = None if new else run.toss_total(1, S, coms[1], got["toss-1"])
    deal.take(got["dealt"])
    got = yield from run.round(run.toss_echo(4, news, everyone, for_new=True), *mpc.products(got, total1))
    deal.tossed(run.toss_total(4, news, coms[4], got["toss-4"]))
    out = yield from mpc.program(lambda cx: program.reshare(cx, deal.cv), got, 5, deal)
    crs = yield from mpc.final_check(coms, everyone)
    krows, (conv, sd) = (None, (None, None)) if new else (key_rows(mpc, out), conversion_rows(mpc, out))
    # 3
    msg = np.zeros(NK + 1301, dtype=np.int64) if new else np.concatenate([load_share(run, share, M), deal.conversion_share(conv)])
    got = yield from run.round(*run.padded_sums([("load", msg, True)], "load", run.dg, lagrange_hash(S)))
    D, db = got["load"][:NK], got["load"][NK + 1280:]
    dq = centred(got["load"][NK:NK + 1280] + D[:1280], P)
    # 4
    yield from mac_call(run, "seed", [4] if new else [sd_claim(sd)], [] if new else [key_claim(krows, D)], True,
                        after_first=lambda y: deal.weights(y[0].ravel()))
    # 5
    added = deal.cw @ centred(D[:1280], P) % P
    (xi,), extra = yield from mac_call(run, "convert", [7] if new else [deal.xi_claim(conv, db, added)], (), True,
                                       first=[Field("echo", "weights", S, [(RAW, 0)], b"", news, True, True)],
                                       last=lambda y: [deal.c11_field()])
    deal.check_c11(xi.ravel(), dq, extra["c11/points"])
    # 6
    got = yield from run.round(Field("echo", "crs-seed", S, [(RAW, 64)], crs, news, True, True))
    if run.computes:
        return None
    run.need(len(set(got["crs-seed"])) == 1, "C4", "the seeds differ")
    # 7
    out = Share(run.dg, newc, place.i, rho, t, image(rho, t), got["crs-seed"][0])
    if new:
        out.sh, out.sq = (deal.f + D) % P, (deal.fq + dq) % q
        out.keys = {j - 128: run.stored_key(j) for j in run.keys if j > 128}
    place.shares[out.name] = out
    yield from run.round(Field("echo", "stored", news, [(RAW, 0)], b"", news, True))
    out.mark = True
    return out.name
