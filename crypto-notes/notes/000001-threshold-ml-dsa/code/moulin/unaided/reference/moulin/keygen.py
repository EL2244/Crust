"""Section 6 of moulin-unaided.md. C1 does not test the order number, and no test for a stored share is made at storing."""
import numpy as np
from . import params, signing as sg
from .channel import Field, Run, RAW
from .deal import Deal, conversion_rows, sd_claim
from . import program
from .plain import make_engine as Engine
from .field import P, q, centred, INTT_P, Y_POWERS
from .party import KEYGEN, Share, image, task
from .rows import Claim, Reveal


def keygen(place, committee, tk):
    N, T, i = committee.N, committee.T, place.i
    S = list(range(1, N + 1))
    run = Run(i, S, place.hk, place.rand if i else None)
    if i:
        run.need(("keygen", committee) in place.told and committee.well_formed() and committee.eks[i - 1] == place.ek
                 and tk == task(KEYGEN, 0, committee, S, b"") and place.for_keygen and not place.shares, "C1")
        place.spend(("keygen", committee))
    ps = params.select(N, committee.key_set)
    mpc, wide = Engine(run, "key", 0, ps.lopsided), dict(g=ps.g, caps=ps.caps) if ps.lopsided else None
    yield from run.start(tk, S)
    cts = run.kem_out({j: committee.eks[j - 1] for j in S if j != i}) if i else {}
    got = yield from run.round(run.toss_commit((1, 2, 3, 4), S), *mpc.upload(),
                               Field("hand", "kem", S, [(RAW, 1568)], cts, dict.fromkeys(S, S)))
    coms = run.commitments(got, (1, 2, 3, 4))
    mpc.uploaded(got)
    run.kem_in(place.dk, cts, got["kem"], committee.hash())
    deal = Deal(run, T, {j: j for j in S})
    got = yield from run.round(run.toss_echo(1, S, S), *mpc.key_step(), deal.send(mpc.at(mpc.B.plain_at["R"]), mpc.at(mpc.B.plain_at["bl"])))
    total1 = run.toss_total(1, S, coms[1], got["toss-1"])
    deal.take(got["dealt"])
    got = yield from run.round(run.toss_echo(4, S, S), *mpc.products(got, total1))
    deal.tossed(run.toss_total(4, S, coms[4], got["toss-4"]))
    out = yield from mpc.program(lambda cx: program.keygen(cx, deal.cv, wide), got, 17, deal)
    crs = yield from mpc.final_check(coms, S)
    KR, (conv, sd) = out["KR"], conversion_rows(mpc, out)
    bits, trows = mpc.rows([out["bits"]], [(np.s_[:], out["ties"]["bits"])]), mpc.rows(out["trows"], [(np.s_[:], out["ties"]["t"])])
    # 6.3
    got = yield from run.round(*run.padded_sums([("convert", deal.conversion_share(conv), False)], "load", run.dg))
    dq, db = centred(got["convert"][:1280], P), got["convert"][1280:]
    (sdv,), _ = yield from Reveal(run, "seed", [sd_claim(sd)], after_first=lambda y: deal.weights(y[0].ravel()))
    rho = sg.rho_from(sdv.ravel())
    Ah = sg.matrix(rho).slots_P()                                    # (6, 5, 256)
    a = np.concatenate([Ah.reshape(2, 3, 5, 256).transpose(3, 0, 2, 1).reshape(512, 5, 3),
                        np.broadcast_to(Y_POWERS, (512, 3, 3))], axis=1)
    zero = np.zeros(3, dtype=np.int64)
    claims = [Claim(bits, Y_POWERS[:2], zero), deal.xi_claim(conv, db), Claim(trows, a, zero)]
    (b, xi, tt), extra = yield from Reveal(run, "key", claims, first=[deal.c11_field()])
    t = sg.OpenKey(rho, b[0, :2], INTT_P(tt.reshape(256, 6).T))
    run.need(t is not None, "C10")
    deal.check_c11(xi.ravel(), dq, extra["c11/points"])
    share = Share(run.dg, committee, i, rho, t, image(rho, t), crs)
    if i:
        share.sh, share.sq, share.keys = (deal.f + KR) % P, (deal.fq + dq) % q, {j: run.stored_key(j) for j in run.keys}
    place.shares[share.name] = share
    yield from run.round(Field("echo", "stored", S, [(RAW, 0)], b"", S))
    share.mark = True
    return share.name
