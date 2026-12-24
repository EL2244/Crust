"""Section 7 of specs/glaze-helped-ahead.md: the session in both forms, at all holders and the coordinator,
and the runs of tests/forms/ahead_vectors.rs."""
from types import SimpleNamespace as Named

import numpy as np

from base import OFFLINE, ONLINE, H, Meter, Seeds, cut, le, num, numbers, short
import fips
import keys
from attempt import Matrix, Twist
from coins import Coins
from deposits import FIELDS, FL, FP, Apply, Values, bits, first_part, second_part
from names import LEAF, SIZES, Q, add_cells, climb, content, depth, leaf, listed, name, path, pool, total, tree, turn, window
from online import CENTRES, KAPPA, Active, call, combine, public, steer, toss
from powers import below_P, joint
from relation import Claim, Fold, Statement, obj, weights
from values import L, P, Signers, Vec, elements, fe, fits, pack_masked, rho, unpack_masked, wire

SEEDS, CTX, MSG = Seeds("ahead"), b"vectors", b"a message"
others = lambda messages, l: b"".join(messages[:l] + messages[l + 1:])


class Pool:
    """Name to Ready, on the seeds of the tests for the pool with this number. j and l are places."""

    def __init__(p, meter, key, S, A, form, n, m, K, seeds, number):
        r, (A,), p.places = key.row, keys.turns(key.row, S, A), keys.places(S, A)  # (D1)
        p.meter, p.key, p.r, p.A, p.coin, p.n, p.m, p.K, p.seeds, p.number = meter, key, r, A, form == 2, n, m, K, seeds, number
        p.S, p.signers, p.public = Signers(p.places, r.f, key.sigma), range(r.f + 1), public(key)
        p.spent, p.next, p.used = set(), 0, 0
        meter.begin(OFFLINE)
        request = numbers(*S, *A) + bytes([form]) + numbers(n, m, K)
        assert r.version == 5 and form in (1, 2) and r.form & form, "(D4)"
        assert min(n, m, K) >= 1 and max(n * m, K) < 2**16 and n * m * K <= 2**16, "(D5)"
        named = meter.round(p.places, request, [H("fresh", seeds.get("name", i, number, 64)).read(32) for i in p.places])
        to = b"".join(named)
        assert cut(to, 32) == named, "(C2)"
        p.pid = pool(key.kid, request, named)
        p.V = Values(p.S, p.pid, p.coin, n, m, K)
        p.echo(p.toss(p.roots(p.engines(to))))

    def engines(p, to):
        coins = Coins(p.S, p.pid, [p.signers] * (p.n * p.m), p.K, p.r.nE, p.r.far)
        for sent, replies in joint(p.r.T, coins, *[p.V.powers.rounds()] * p.coin):
            p.meter.round(p.places, to, sent)
            to = replies
        p.d, p.g = coins.d, coins.g
        return to

    def roots(p, to):
        p.active = [[Active(p.key, p.pid, b, i, p.A, p.K, p.seeds.get("roots", i, p.number, 32)) for i in p.A] for b in range(p.n * p.m)]
        leaves = lambda s, l: [x for b in range(s * p.m, (s + 1) * p.m) for x in p.active[b][l].leaves(p.V.early(s, l).value)]
        p.trees, sent = [[tree(name(p.pid, s, i), leaves(s, l)) for l, i in enumerate(p.A)] for s in range(p.n)], []
        for l, i in enumerate(p.A):
            masked = obj(p.key.turn(i, p.A).kappa[:128]) + p.V.kappa(l).value
            assert fits(masked, KAPPA, p.r.extra), "(C3)"
            sent.append(pack_masked(masked, KAPPA, p.r.extra) + b"".join(t[l][1] for t in p.trees))
        p.meter.round(p.places, to, sent + [b""] * p.r.f)
        return sent

    def toss(p, roots):
        size = 16 * (14 + p.r.extra)
        assert all(len(x) == size + 64 * p.n for x in roots), "(C4)"
        p.kappa, p.root = [unpack_masked(x[:size], KAPPA, p.r.extra) for x in roots], [cut(x[size:], 64) for x in roots]
        dg = listed(p.pid, roots)
        p.lst = H("helped-list", p.pid, dg).read(64)
        points, coefficients = toss(p.S, p.lst)  # (C5)
        p.meter.round(p.places, [others(roots, l) for l in p.signers] + [dg] * p.r.f, points)
        return coefficients

    def tag(p, j, l): return p.S.under("helped-echo", (j, l), p.pid + numbers(p.places[j], p.places[l]) + p.tr).read(32)

    def echo(p, coefficients):
        """Echo and Ready."""
        holders, p.tr = range(p.r.T), turn(p.lst, p.g, p.d, coefficients)
        sent = [b"".join(p.tag(j, l) for l in p.signers if l != j) + (b"" if j in p.signers else p.V.deposits(j)) for j in holders]
        p.meter.round(p.places, coefficients, sent)
        tags = [b"".join(cut(sent[j], 32)[l - (j < l)] for j in holders if j != l) for l in p.signers]
        assert all(tags[l] == b"".join(p.tag(j, l) for j in holders if j != l) for l in p.signers), "(D6)"
        p.meter.round(p.A, tags)

    def sign(p, ctx, msg):
        """The signature, or None if no block is left. After a call the next block lies in the next series."""
        signature = None
        while not signature and (b := p.next) < p.n * p.m:
            signature = Block(p, b).run(ctx, msg)
            p.next, p.used = (b // p.m + 1) * p.m if b // p.m in p.spent else b + 1, p.used + p.K
        return signature


class Block:
    """Commit to Answer, Sums and Combine."""

    def __init__(x, p, b):
        assert b < p.n * p.m and b // p.m not in p.spent
        x.p, x.V, x.b, x.s, x.head, x.signers, x.own, x.d = p, p.V, b, b // p.m, le(b, 2), p.signers, p.active[b], cut(p.d, p.K)[b]

    def round(x, to, replies): return x.p.meter.round(x.p.A, to, replies)
    def fresh(x, purpose, i): return x.p.seeds.get(purpose, i, (x.p.number << 16) + x.b, 32)
    def named(x, l, ctilde, chi): return name(x.p.pid, x.b, x.p.A[l]) + x.ct + le(x.k, 2) + ctilde + numbers(x.s, chi)
    def pads(x, F, digest, byte, count): return x.p.S.pads("helped-pad-" + F.name, x.signers, digest + bytes([byte]), F.read(count), F.modulus)
    def part(x, F, l, points): return F.scale(L(F.weights, l, len(x.signers)), points[l])

    def run(x, ctx, msg, first=0):
        """The signature or None. first is the least attempt that the coordinator may call."""
        scores = x.score(*x.reveal(ctx, msg))
        x.k = call(x.p.r, x.d, scores, x.picks, 0, first)
        if x.k is None:
            return None
        request = x.called(x.prove([num(cut(m, 2)[x.k]) for m in scores]))
        return x.answer(x.open(x.second(x.coin(request)) if x.p.coin else request), ctx, msg)

    def reveal(x, ctx, msg):
        """Commit and Reveal."""
        p = x.p
        p.meter.begin(OFFLINE)
        sent = x.round(x.head, [s.commit(p.tr, x.fresh("commit", s.i)) for s in x.own])
        cms, padded = [m[:64] for m in sent], add_cells(sent, p.K)
        p.meter.begin(ONLINE)
        assert len(ctx) <= 255 and cms == [s.cm for s in x.own], "(C6)"
        mu = fips.message_hash(p.key.pk, ctx, msg)
        x.ct = content(p.tr, x.b, mu, cms, total(p.pid, x.b, padded))
        return mu, cms, x.round(x.head + b"".join(cms) + padded, [s.sd for s in x.own]), padded

    def score(x, mu, cms, sds, padded):
        x.picks, masks = steer(x.p.public, mu, [s.name for s in x.own], cms, sds, padded, x.p.K), rho(x.V.block(x.b))  # (C7)
        return x.round(x.head + b"".join(sds), [s.score(x.picks, masks[:, l], x.fresh("score", s.i)) for l, s in enumerate(x.own)])

    def prove(x, scores):
        p, r, k, series, sent = x.p, x.p.r, x.k, x.V.series(x.s), []
        p.spent.add(x.s)  # (D8)
        x.call, x.number = le(k, 2) + x.picks[k].ctilde + numbers(*scores), x.b % p.m * p.K + k
        for l, s in enumerate(x.own):
            assert k < p.K and s.n[k] is not None and s.o[k] == scores[l] and window(r.v0, r.v1, x.d[k], scores), "(C8)"
            chi, sums, masks = s.rho[k] ^ int(rho(series)[0, l]), series.value[0, l], obj(x.V.early(x.s, l).value, x.V.late(x.s, l).value)
            st, entries = s.entries(k, sums, chi)
            masked, s.masks = entries - CENTRES + masks[:311], masks[311:] % P
            assert fits(masked, SIZES, r.extra), "(C10)"
            h0, g = weights(x.named(l, x.picks[k].ctilde, chi), s.o[k], masked)
            s.X, s.Y, Z = Claim(st, g, entries, s.kept.kappa, sums, s.masks[-1])
            assert s.X @ s.Y % P == Z, "(C9)"
            F = first_part(s.X, s.Y, s.masks) if p.coin else Fold(s.X, s.Y, h0, s.masks)
            sent.append(s.salts[k] + path(p.trees[x.s][l], x.number) + pack_masked(masked, SIZES, r.extra) + le(chi, 2) + wire(F))
        return x.round(x.head + numbers(k, *scores), sent)

    def called(x, proofs):
        """The request of Coin, or of Open in the plain form, and the tests on it. It keeps what is public of each prover."""
        p, r, k, ctilde, scores = x.p, x.p.r, num(x.call[:2]), x.call[2:50], [num(v) for v in cut(x.call[50:], 2)]
        assert k < p.K and max(scores) < 2**13 and window(r.v0, r.v1, x.d[k], scores), "(C11)"
        assert all((k, ctilde, scores[l]) == (x.k, s.picks[k].ctilde, s.o[k]) for l, s in enumerate(x.own)), "(C12)"
        x.proofs, x.shown, x.c, start, v = proofs, [], fips.sample_in_ball(65, ctilde), 32 + 64 * depth(p.m * p.K), 30 if p.coin else 19
        for l, (i, proof) in enumerate(zip(p.A, proofs)):
            end = len(proof) - 2 - 32 * v
            masked, chi, F = unpack_masked(proof[start:end], SIZES, r.extra), num(proof[end:end + 2]), below_P(proof[end + 2:], v)
            assert chi < 2**13, "(C11)"
            rot, opened = Twist(p.tr, x.b, k, i), leaf(name(p.pid, x.b, i), k, proof[:32], masked[:LEAF])
            assert climb(name(p.pid, x.s, i), x.number, opened, proof[32:start]) == p.root[l][x.s] and not rot.void, "(D9)"
            st, (h0, g) = Statement(r, x.c, rot.sigma, Matrix(rot), scores[l], chi), weights(x.named(l, ctilde, chi), scores[l], masked)
            x.shown.append(Named(st=st, h0=h0, g=g, masked=masked, kappa=p.kappa[l], chi=chi, F=F))
        return [x.head + x.call + others(proofs, l) for l in x.signers]

    def coin(x, request):
        """The sum of the parts of z."""
        x.vw1 = H("helped-first", x.ct, x.call, *x.proofs).read(64)
        pads = x.pads(FP, x.vw1, 2, 1)
        sent = x.round(request, [wire((x.part(FP, l, x.V.z[:, x.s]) + pads[l]) % P) for l in x.signers])
        return le(sum(map(num, sent)) % P, 32)

    def second(x, z):
        (x.z,) = below_P(z, 1)  # (D10)
        x.seconds = x.round(x.head + z, [wire(second_part(s.X, s.Y, s.masks, x.vw1, x.z, s.i)) for s in x.own])
        for shown, part in zip(x.shown, x.seconds):
            shown.second = below_P(part, 11)  # (D11)
        return [x.head + others(x.seconds, l) for l in x.signers]

    def check(x, F, l):
        """The terms of lines 11 and 12 that read the values of the signer l, or those of Sums at l = None."""
        once, series = x.V.values(l, 0, 0, F.name), x.V.values(l, 1, x.s, F.name)
        if F is FL:
            chi = bits([v.chi >> np.arange(13) & 1 for v in x.shown])
            return x.V.values(l, 2, x.b, F.name)[x.k:x.k + 1] ^ series[:1] ^ F.times(chi, once)
        u, coin = cut(series, 96 if x.p.coin else 343), lambda p: (x.vw1, x.z, x.p.A[p]) if x.p.coin else None
        return obj([sum(w * Apply(x.shown[p], once[0], cut(once[1:], 128)[p], u[p], coin(p)) for p, w in enumerate(x.weights)) % P])

    def open(x, request):
        """Open and Sums. It gives e and e'."""
        view = H("helped-second", x.vw1, le(x.z, 32), *x.seconds) if x.p.coin else H("view", x.ct, x.call, *x.proofs)
        x.vw, x.weights, y = view.read(64), [fe(view) for _ in x.signers], {}
        for F in FIELDS:
            screen, pads = x.V.points(F.name, "screen", x.s), x.pads(F, x.vw, 0, 1)
            y[F.name] = [F.sum(F.less(x.check(F, l), x.part(F, l, screen)), pads[l]) for l in x.signers]
        if x.p.coin:
            gamma0, mu = fe(view), x.V.mu(x.s)
            y["p"] = [(y["p"][l] + gamma0 * x.part(FP, l, mu[1] - x.z * mu[0])) % P for l in x.signers]
        x.round(request, [b"".join(F.wire(y[F.name][l]) for F in FIELDS) for l in x.signers])
        return [F.wire(F.sum(*y[F.name], x.check(F, None))) for F in FIELDS]

    def answer(x, sums, ctx, msg):
        """Answer and Combine."""
        p, count = x.p, len(x.signers)
        vw, parts, own, found = H("helped-sums", x.vw, *sums).read(64), [], [], []
        for F, e in zip(FIELDS, (below_P(sums[0], 1), elements(sums[1]))):  # (D12)
            xi, pads = [F.read(1)(p.S.under("helped-key-" + F.name, [l], vw)) for l in x.signers], x.pads(F, vw, 1, count)
            nu, value = x.V.points(F.name, "factor", x.s, count), lambda l: x.V.values(l, 1, x.s, F.name)[-count:]
            key = lambda l: np.concatenate([xi[l] * (i == l) for i in x.signers])
            parts.append([F.sum(F.times(e, x.part(F, l, nu)), value(l), key(l), pads[l]) for l in x.signers])
            own.append([F.wire(v) for v in xi])
            found.append(cut(F.wire(F.sum(*parts[-1], value(None))), 32))
        locks = lambda xi: [Vec(H("helped-lock", vw, le(i, 2), a, b)) for i, a, b in zip(p.A, *xi)]
        mask = p.S.pads("mask", x.signers, vw, Vec, Q)
        z = [s.respond(x.k, x.c, mask[l] + lock) for l, (s, lock) in enumerate(zip(x.own, locks(own)))]
        x.round(x.head + b"".join(sums), [FP.wire(parts[0][l]) + FL.wire(parts[1][l]) + z[l] for l in x.signers])
        return combine(p.key, p.public, x.picks[x.k], z, locks(found), ctx, msg)


def runs(label, meter, key):
    """The lines of both forms on one key."""
    yield label + ", kid", key.kid.hex()
    for number, form in enumerate(("plain", "coin")):
        p, head = Pool(meter, key, *keys.sets(key.row, 1), number + 1, 3, 2, key.row.N, SEEDS, number), f"{label}, {form}, "
        yield from ((head + x, getattr(p, x).hex()) for x in ("pid", "lst", "tr"))
        yield head + "transcript with the pool", meter.transcript()
        signature = p.sign(CTX, MSG)
        yield head + "attempts used", str(p.used)
        yield head + "transcript with the signature", meter.transcript()
        yield head + "signature", short(signature)


def lines():
    for label, kind, N in ("ramp", "ramp", 5), ("stock", "stock triangle", 7):
        meter = Meter()
        yield from runs(label, meter, keys.generate(keys.row(5, 3, kind, N, N // 2 + 1), SEEDS, meter))
