"""Section 6 of specs/glaze-helped.md on section 9 of specs/pingo.md: the session with helpers online, at all parties and
the coordinator, and the runs of tests/vectors.rs."""
from base import OFFLINE, ONLINE, Draw, H, Meter, Seeds, cut, group, le, num, numbers, short, xor
import fips
import keys
import numpy as np
from attempt import Combine, Fix, Latent, Matrix, Nonce, Public, Score, Steer, Turn, Twist, times
from coins import Coins
from cryptography.hazmat.primitives.asymmetric import mldsa
from names import (CENTRES, LEAF, SIZES, Q, add_cells, climb, commit, content, cover, depth, leaf, listed, name, open_cells, pack_words,
                   path, pool, total, tree, turn, unpack_words, window)
from relation import Claim, Entries, Fold, Point, Statement, obj, weights
from values import L, P, Signers, Vec, fe, fes, fits, pack_masked, rho, unpack_masked, wire

CENTRES, KAPPA = obj(CENTRES), [14] * 128


class Active:
    """The private steps of party i in block b, among the active parties."""

    def __init__(s, key, pid, b, i, active, K, fresh):
        """Line 4, up to the salts."""
        s.key, s.b, s.i, s.K, s.name, s.kept = key, b, i, K, name(pid, b, i), key.turn(i, active)
        s.draw = lambda e, x: Draw(key.sigma((i,)), pid, b, i, e, x)
        d = s.draw(4, s.draw(3, fresh).read(32))
        s.fixed, s.salts = zip(*[(Fix(d, key.row.dealt), d.read(32)) for _ in range(K)])

    def leaves(s, masks):
        return [leaf(s.name, k, s.salts[k], obj(a, [u]) - CENTRES[:LEAF] + masks) for k, (_, a, u) in enumerate(s.fixed)]

    def commit(s, tr, fresh):
        """Lines 7 and 8."""
        r, t, d = s.key.row, s.kept, s.draw(5, fresh)
        s.turn, s.sd = Turn(s.key.rho, r.V1, r.V2, r.Bt, t.D, t.rest, t.kappa, t.inv, t.phi, r.cell), d.read(48)
        s.rot, s.latent, s.nonce = [Twist(tr, s.b, k, s.i, r.dealt) for k in range(s.K)], [], []
        for (ah, _, u), rot in zip(s.fixed, s.rot):
            s.latent.append(Latent(d, ah, u, rot))
            s.nonce.append(Nonce(d, s.turn, s.latent[-1][2]))
        s.cm, pad = commit(s.name, s.sd, s.K, r.cell)
        return s.cm + pack_words((np.array([cells for _, cells in s.nonce]) + pad) % 2**r.cell, r.cell)

    def score(s, picks, rho, fresh, shift=0):
        """Line 12. shift is 2^12 on dealt masks."""
        d, s.picks, s.rho = s.draw(7, fresh), picks, [int(x) for x in rho]
        s.n = [None if pick is None or rot.void else Score(d, s.turn, pick.c, g) for pick, rot, (*_, g) in zip(picks, s.rot, s.latent)]
        s.o = [0 if n is None else (n + shift - x) % 2**13 for n, x in zip(s.n, s.rho)]
        return numbers(*s.o)

    def entries(s, k, sums, chi=0):
        """Line 13, up to the masks: the statement and the entries of attempt k."""
        (_, a, u), (l, rad, _) = s.fixed[k], s.latent[k]
        st = Statement(s.key.row, s.picks[k].c, s.rot[k].sigma, Matrix(s.rot[k]), s.o[k], chi)
        return st, Entries(st, a, u, l, rad, s.kept.kappa, s.n[k], s.rho[k], sums)

    def respond(s, k, c, cover):
        """The response of line 18, for cover the sum of the masks and the lock."""
        return pack_words((s.nonce[k][0][:1280] + times(c, s.kept.share) + cover) % Q, 23)


def public(key): return Public(key.rho, key.t, key.fr, key.row.dev2, key.row.A, key.row.cell)


def steer(pub, mu, names, cms, sds, padded, K, c=10):
    """(C7) and line 11: the picks."""
    opened = [commit(x, sd, K, c) for x, sd in zip(names, sds, strict=True)]
    assert [cm for cm, _ in opened] == cms, "(C7)"
    return [Steer(pub, mu, x) for x in open_cells(padded, [pad for _, pad in opened], c)]


def call(r, d, scores, picks, shift=0, start=0):
    """The attempt that the coordinator calls from number start on, or None, for the messages of Score."""
    o = np.array([unpack_words(x, 16, len(picks)) for x in scores])
    assert o.max() < 2**13
    return next((k for k, pick in enumerate(picks) if window(r.v0, r.v1, d[k], o[:, k], shift) and pick and k >= start), None)


def combine(key, pub, pick, responses, locks, ctx, msg):
    """Combine on the responses and the locks. Both verifiers test a signature."""
    z = [unpack_words(x, 23, 1280) for x in responses]
    assert max(x.max() for x in z) < Q
    sig = Combine(pub, pick, sum(z) - sum(locks))
    if sig:
        assert fips.verify(65, key.pk, ctx, msg, sig)
        mldsa.MLDSA65PublicKey.from_public_bytes(key.pk).verify(sig, msg, ctx)
    return sig


def coefficients(points):
    """The polynomial through the points 1, 2, ..., lowest coefficient first."""
    n, out = len(points), 0
    for j, y in enumerate(points):
        line = obj([y])
        for l in set(range(n)) - {j}:
            line = np.convolve(line, obj([-l - 1, 1])) * pow(j - l, -1, P) % P
        out = (out + line) % P
    return out


def toss(sg, lst):
    """Line 5, the coefficients of the coordinator, and (C5)."""
    points = sg.fields("toss", lst, 1).points[:, 0]
    c = coefficients(points[:sg.f + 1])
    assert len(c) == sg.f + 1 and all(c @ obj((j + 1)**e for e in range(len(c))) % P == y for j, y in enumerate(points)), "(C5)"
    return [le(y, 32) for y in points], wire(c)


class Pool:
    def __init__(p, meter, key, S, named, blocks, K, seeds, number):
        r, p.key, p.S, p.K, p.pub = key.row, key, S, K, public(key)
        p.order, p.turns = keys.places(S, named), keys.turns(r, S, named)[:blocks]
        p.place, p.sg = {i: j for j, i in enumerate(p.order)}, Signers(p.order, r.f, key.sigma)
        p.actives = [p.turns[b % len(p.turns)] for b in range(blocks)]
        meter.begin(OFFLINE)

        # Name and Coins
        request = numbers(*S, blocks, K, *named)
        assert len(request) == 2 * r.T + 4 + 2 * r.A * bool(r.lists) and 1 <= blocks * K <= 2**16, "(C1)"
        fresh = meter.round(p.order, request, [H("fresh", seeds.get("name", i, number, 64)).read(32) for i in p.order])
        p.pid, to = pool(key.kid, request, fresh), b"".join(fresh)
        assert cut(to, 32) == fresh, "(C2)"
        coins = Coins(p.sg, p.pid, [p.places(x) for x in p.actives], K, r.nE, r.far)
        for sent, replies in coins:
            meter.round(p.order, to, sent)
            to = replies
        p.d = cut(coins.d, K)

        # Roots
        sent, p.active, p.trees = {i: b"" for i in p.order}, {}, {}
        for t, active in enumerate(p.turns):
            for i in active:
                masked = obj(key.turn(i, active).kappa[:128]) + p.kappa_masks(t, i).value
                assert fits(masked, KAPPA, r.extra), "(C3)"
                sent[i] += pack_masked(masked, KAPPA, r.extra)
        for b, active in enumerate(p.actives):
            for i in active:
                s = p.active[b, i] = Active(key, p.pid, b, i, active, K, seeds.get("roots", i, number, 32))
                p.trees[b, i] = tree(s.name, s.leaves(p.early(b, i).value))
                sent[i] += p.trees[b, i][1]
        roots = meter.round(p.order, to, list(sent.values()))

        # Toss and Ready
        p.kappa, p.root, size = {}, {}, 16 * (14 + r.extra)
        for i, x in zip(p.order, roots):
            turns, own = ([t for t, active in enumerate(lists) if i in active] for lists in (p.turns, p.actives))
            assert len(x) == size * len(turns) + 64 * len(own), "(C4)"
            p.kappa.update({(t, i): unpack_masked(y, KAPPA, r.extra) for t, y in zip(turns, cut(x, size))})
            p.root.update({(b, i): y for b, y in zip(own, cut(x[size * len(turns):], 64))})
        p.lst = listed(p.pid, roots)
        points, last = toss(p.sg, p.lst)
        meter.round(p.order, [b"".join(roots[:j] + roots[j + 1:]) for j in range(r.T)], points)
        meter.round(p.order, last)
        p.tr = turn(p.lst, coins.g, coins.d, last)

    def places(p, parties): return [p.place[i] for i in parties]
    def kappa_masks(p, t, i): return p.sg.masks("kappa", p.pid + numbers(t, i), KAPPA, 0, p.place[i])
    def early(p, b, i): return p.sg.masks("early", name(p.pid, b, i), SIZES[:LEAF], 0, p.place[i])

    def block(p, meter, b, approvals, ctx, msg, kept, fresh, answer=True, start=0):
        """The signature or None. approvals holds did, kid, set (None from outside) and party for each approver, kept the approval keys from
        outside, and fresh gives the bytes of Commit and Score. Without answer a call gives its proofs, and the block ends there."""
        key, r, sg, K, active, two = p.key, p.key.row, p.sg, p.K, p.actives[b], le(b, 2)
        own, keepers, idle = [p.active[b, i] for i in active], active[:r.f + 1], [j for j in p.order if j not in active]

        # Commit
        meter.begin(OFFLINE)
        sent = meter.round(active, two, [s.commit(p.tr, fresh("commit", s.i)) for s in own])
        cms, padded = [x[:64] for x in sent], add_cells(sent, K)

        # Reveal, and Approve from outside
        meter.begin(ONLINE)
        V, mu, digest = sorted(approvals), fips.message_hash(key.pk, ctx, msg), total(p.pid, b, padded)
        to = {j: two + group(V) + b"".join(cms) + (padded if j in active else digest) + (b"" if j in V else mu) for j in p.order}
        outside, ct = [j for j in V if j not in to], content(p.tr, b, mu, cms, digest, V)
        asked = [j for j in outside if j not in kept]
        assert len(V) == r.T0 > r.f and V[-1] < r.N and (r.form == 1 or not outside), "(A2)"
        assert all(approvals[j] == (key.record[:64], key.kid, p.S, j) for j in V if j in to), "(C14), (A3)"
        assert len(ctx) <= 255 and all(cut(to[s.i][10:], 64)[a] == s.cm for a, s in enumerate(own)), "(C6), (A4)"
        assert all(r.form == 1 and r.N > r.T and approvals[j] == (key.record[:64], key.kid, None, j) and j not in keepers for j in asked), "(A5) to (A7)"
        gate = lambda j, i: sg.under("gate", p.places((i, j)), ct + numbers(j, i)).read(32)
        ap = lambda j, i: H("helped-approval", key.sigma((i, j)), key.kid, mu, le(j, 2), le(i, 2)).read(32)

        def covered(x, i, gate, ap):
            for j in idle + outside if i in keepers else []:
                x = xor(x, cover(ct, j, i, gate(j, i) if j in idle else ap(j, i)))
            return x

        sent = {j: covered(p.active[b, j].sd, j, gate, ap) if j in active else b"".join(gate(j, i) for i in keepers) for j in p.order}
        kept.update({j: b"".join(ap(j, i) for i in sorted(keepers)) for j in asked})
        meter.round(p.order + asked, [*to.values()] + [group(keepers)] * len(asked), [*sent.values()] + [kept[j] for j in asked])
        gate, ap = lambda j, i: cut(sent[j], 32)[keepers.index(i)], lambda j, i: cut(kept[j], 32)[sorted(keepers).index(i)]
        sds = [covered(sent[i], i, gate, ap) for i in active]

        # Score
        picks, bits = steer(p.pub, mu, [s.name for s in own], cms, sds, padded, K), sg.bits("bit", p.pid + two, K, p.places(active))
        sent = meter.round(active, two + b"".join(sds), [s.score(picks, rho(bits)[:, a], fresh("score", s.i)) for a, s in enumerate(own)])
        if (k := call(r, p.d[b], sent, picks, 0, start)) is None:
            return None

        # Prove
        scores, pick, proofs = [num(cut(x, 2)[k]) for x in sent], picks[k], []
        early, late = {i: p.early(b, i) for i in active}, {i: sg.masks("late", ct + numbers(k, i), SIZES[LEAF:], 19, p.place[i]) for i in active}
        named = lambda i: name(p.pid, b, i) + ct + le(k, 2) + pick.ctilde
        for a, s in enumerate(own):
            assert k < K and s.n[k] is not None and s.o[k] == scores[a] and window(r.v0, r.v1, p.d[b][k], scores), "(C8)"
            sums, masks = bits.value[k, a], obj(early[s.i].value, late[s.i].value)
            st, x = s.entries(k, sums)
            masked = x - CENTRES + masks[:311]
            assert fits(masked, SIZES, r.extra), "(C10)"
            h, g = weights(named(s.i), s.o[k], masked)
            X, Y, Z = Claim(st, g, x, s.kept.kappa, sums, masks[-1])
            assert X @ Y % P == Z, "(C9): the equations hold, here in their weighted sum"
            proofs.append(s.salts[k] + path(p.trees[b, s.i], k) + pack_masked(masked, SIZES, r.extra) + wire(Fold(X, Y, h, masks[311:])))
        meter.round(active, two + numbers(k, *scores), proofs)
        called = le(k, 2) + pick.ctilde + numbers(*scores)
        view = H("view", ct, called, *proofs)
        p.k, p.ct, p.proofs, p.vw = k, ct, proofs, view.read(64)
        if not answer:
            return proofs

        # Answer
        c, vw, t, at, Delta = fips.sample_in_ball(65, pick.ctilde), p.vw, b % len(p.turns), 32 + 64 * depth(K), 0
        assert k < K and window(r.v0, r.v1, p.d[b][k], scores), "(C11)"
        assert all((s.picks[k].ctilde, s.o[k]) == (called[2:50], scores[a]) for a, s in enumerate(own)), "(C12)"
        for a, (i, proof) in enumerate(zip(active, proofs)):
            masked, F = unpack_masked(proof[at:-608], SIZES, r.extra), [num(x) for x in cut(proof[-608:], 32)]
            assert len(proof) == at + -(-(2843 + 311 * r.extra) // 8) + 608 and max(F) < P, "(C11)"
            rot, x = Twist(p.tr, b, k, i), name(p.pid, b, i)
            assert climb(x, k, leaf(x, k, proof[:32], masked[:LEAF]), proof[32:at]) == p.root[b, i] and not rot.void, "(C13)"
            st, (h, g) = Statement(r, c, rot.sigma, Matrix(rot), scores[a]), weights(named(i), scores[a], masked)
            masks, kappa, sums = np.hstack([early[i].points, late[i].points]), p.kappa[t, i] - p.kappa_masks(t, i).points, bits[k, a].points
            points = [Point(*Claim(st, g, masked + CENTRES - m[:311], kappa[j], sums[j], m[-1]), h, F, m[311:]) for j, m in enumerate(masks)]
            Delta = Delta + fe(view) * obj(points)
        xi, blind = sg.fields("key", vw, r.f + 1, p.places(keepers)), sg.fields("blind", vw, r.f + 1)
        pads, masks = sg.pads("pad", range(r.T), vw, fes(r.f + 1), P), sg.pads("mask", p.places(active), vw, Vec, Q)
        parts = [(L("p", j, r.T) * (xi.points[j] + blind.points[j] * Delta[j]) + pads[j]) % P for j in range(r.T)]
        locks = lambda xi: {i: Vec(H("lock", vw, le(i, 2), le(x % P, 32))) for i, x in zip(keepers, xi)}
        lock = locks(xi.value)
        z = {s.i: s.respond(k, c, masks[p.place[s.i]] + lock.get(s.i, 0)) for s in own}
        to = [two + called + b"".join(x for i, x in zip(active, proofs) if i != j) for j in p.order]
        p.answers = meter.round(p.order, to, [wire(parts[p.place[j]]) + z.get(j, b"") for j in p.order])
        return combine(key, p.pub, pick, z.values(), locks(sum(parts)).values(), ctx, msg)


RUNS = [("ramp 5 3", 0b10101), ("ramp 9 5", 0b110010011), ("ramp 9 9", 0b101101001), ("triangle 7 4", 0b1011001), ("stock 5 3", 0b11010),
        ("teams 25 6", 0b11 << 22 | 0b100011), ("closed 25 6", 1 << 21 | 0b11010010)]
SEEDS, CTX, MSG, BLOCKS = Seeds("vectors"), b"vectors", b"a message", 10


def run(label, V, meter, key):
    """The lines of one run after its key generation."""
    S, named = keys.sets(key.row, 1)
    p, approvals = Pool(meter, key, S, named, BLOCKS, 6, SEEDS, 0), {i: (key.did, key.kid, S if i in S else None, i) for i in V}
    yield from ((f"{label}, {x}", getattr(p, x).hex()) for x in ("pid", "lst", "tr"))
    yield f"{label}, transcript with the pool", meter.transcript()
    blocks, kept, fresh = iter(range(BLOCKS)), {}, lambda head, b: lambda what, i: SEEDS.get(head + what, i, b, 32)
    b, sig = next((b, x) for b in blocks if (x := p.block(meter, b, approvals, CTX, MSG, kept, fresh("", b))))
    yield f"{label}, blocks used", str(b + 1)
    yield f"{label}, transcript with the signature", meter.transcript()
    yield f"{label}, signature", short(sig)
    b, proofs = next((b, x) for b in blocks if (x := p.block(Meter(), b, approvals, CTX, MSG, {}, fresh("last ", b), False)))
    yield f"{label}, next block with a call", str(b)
    yield f"{label}, its ct", p.ct.hex()
    yield f"{label}, its proofs", short(b"".join(proofs))
    yield f"{label}, its view", p.vw.hex()


def lines():
    for label, approvers in RUNS:
        (kind, N, A), V, meter = label.split(), keys.members(approvers), Meter()
        r = keys.row(4, 129 if kind == "closed" else 1, {"stock": "stock triangle", "closed": "teams"}.get(kind, kind), int(N), int(A), len(V))
        key = keys.generate(r, SEEDS, meter)
        yield f"{label}, transcript of key generation", meter.transcript()
        yield f"{label}, kid", key.kid.hex()
        yield from run(label, V, meter, key)
