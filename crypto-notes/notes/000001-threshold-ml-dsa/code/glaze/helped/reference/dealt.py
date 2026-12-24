"""Section 9 of specs/glaze-helped-dealt.md: the session at all signers and the coordinator, and the runs of section 13."""
import numpy as np

import binary
import dealt_relation
import fips
import keys
import link
import names
from attempt import Matrix, Twist
from base import OFFLINE, ONLINE, H, Meter, Seeds, Stream, cut, group, le, num, numbers, short
from deals import Deal, Prime
from dealt_coins import engine, pool_draw
from online import Active, combine, public, steer
from prime import K, array, dec, enc, p, weights
from values import Vec

word = lambda bits: sum(int(x) << l for l, x in enumerate(bits))


class Pool:
    def __init__(s, meter, key, blocks, size, seeds, number):
        s.key, s.r, s.size, s.seeds, s.number, s.pub = key, key.row, size, seeds, number, public(key)
        T, n, m, s.all, s.keepers = s.r.T, blocks * size, 13 * blocks, range(s.r.T), range(s.r.f + 1)
        fresh = lambda what, i: seeds.get(what, i, number, 32)
        draw = lambda i, e, what: pool_draw(key.sigma((i,)), s.pid, i, e, fresh(what, i))
        meter.begin(OFFLINE)

        # Name and Coins
        request = numbers(*s.all, blocks, size)
        assert 1 <= n <= 2**16 and max(blocks, size) < 2**16, "(C1)"
        named = meter.round(s.all, request, [H("fresh", seeds.get("name", i, number, 64)).read(32) for i in s.all])
        s.pid, to = names.pool(key.kid, request, named), b"".join(named)
        assert cut(to, 32) == named, "(C2)"
        to, d, dig, own, points = engine(meter, key, s.pid, to, blocks, size, [fresh("note", i) for i in s.all])
        s.d, s.rho, s.twins = cut(d, size), own[:, :13 * n].reshape(T, blocks, size, 13) @ 2**np.arange(13), own[:, 13 * n:].tolist()
        s.beta, s.twin, nu = points[:, :13 * n].reshape(T, blocks, size, 13, T), points[:, 13 * n:-160], points[:, -160:]

        # Roots
        s.kappa = [key.turn(i, s.all).kappa[:128].tolist() for i in s.all]
        s.blocks = [[s.rooted(i, b, fresh("roots", i)) for i in s.all] for b in range(blocks)]
        deals, opening = [s.deal(i, 0, 0, 128 + m + 160) for i in s.all], [draw(i, 10, "opening").read(32) for i in s.all]
        dg = lambda i: H("dealt-toss", s.pid, le(i, 2), opening[i]).read(64)
        common = [b"".join(block[i].root for block in s.blocks) + x.root + enc(array(s.kappa[i] + s.twins[i]) - x.drafts[Prime][:, 0]) + dg(i)
                  for i, x in enumerate(deals)]
        meter.round(s.all, to, [x + y.listing for x, y in zip(common, deals)])

        # Toss
        to, parts = s.relay(common, deals)
        assert all(len(x) == 64 * blocks + 128 + 10 * (288 + m) for x in common), "(D1)"
        s.roots, masked = [cut(x, 64)[:blocks + 1] for x in common], [x[64 * blocks + 64:-64] for x in common]
        s.shared = [(array(dec(masked[i]))[:, None] + x.masks(s.roots[i][-1], parts[i])[0][:, 1:]) % p for i, x in enumerate(deals)]
        s.lst = names.listed(s.pid, common)
        meter.round(s.all, to, opening)

        # Link
        assert all(dg(i) == common[i][-64:] for i in s.all), "(D2)"
        s.tr = tr = names.turn(s.lst, dig, d, b"".join(opening), "dealt-turn")
        deals = [s.deal(i, 1, 0, link.count(m)) for i in s.all]
        common = [x.root + link.prove(tr, i, x.root, masked[i], s.kappa[i], s.twins[i][:m], s.twins[i][m:], x.drafts[Prime][:, 0],
                                      draw(i, 9, "link")) for i, x in enumerate(deals)]
        meter.round(s.all, b"".join(opening), [x + y.listing for x, y in zip(common, deals)])

        # Ready, where masks and point hold (T1) and (D4)
        to, parts = s.relay(common, deals)
        meter.round(s.all, to)
        h = H("dealt-linked", tr, *common)
        s.linked, g, s.Delta, s.Delta2 = h.read(64), K.many(h, T), 0, binary.node(0)
        for i, x in enumerate(s.shared):
            root, body = common[i][:64], common[i][64:]
            masks = deals[i].masks(root, parts[i])[0][:, 1:]
            s.Delta += g[i] * link.point(tr, i, root, masked[i], body, x[:128], x[128:-160], x[-160:], masks)
            tested = nu[i] ^ binary.add(link.tests(tr, i, m).T[:, :, None] * s.twin[i][:, None]) ^ np.array(link.parities(body))[:, None]
            s.Delta2 = s.Delta2 ^ binary.add(binary.scale(tested, binary.read(h, 160)[:, None]))

    def deal(s, i, use, b, residues, elements=0): return Deal(s.r.T, s.r.f, s.r.a, s.pid, i, use, b, (residues, elements), s.key.seed_of)
    def leaf(s, name, k, salt, masked): return H("dealt-leaf", name, le(k, 2), salt, masked).read(64)
    def root(s, name, leaves, deal): return H("dealt-block", name, leaves, deal).read(64)
    def passes(s, b, k, scores): return names.window(s.r.v0, s.r.v1, s.d[b][k], scores, 2**12 * s.r.T)

    def relay(s, common, deals, head=b""):
        """The request to each place, and the parts with their paths by dealer and place."""
        parts = [x.cut(x.listing)[1] for x in deals]
        return [head + b"".join(common[i] + parts[i][j] for i in s.all if i != j) for j in s.all], parts

    def rooted(s, i, b, fresh):
        """Line 3 for one block."""
        x = Active(s.key, s.pid, b, i, s.all, s.size, fresh)
        x.deal = s.deal(i, 2, b, 465, 51) if i in s.keepers else s.deal(i, 2, b, 462)
        masked = [enc(array([*a, *u]) - x.deal.drafts[Prime][:259, 0]) for _, a, u in x.fixed]
        x.tree = names.tree(x.name, [s.leaf(x.name, k, x.salts[k], y) for k, y in enumerate(masked)])
        x.root = s.root(x.name, x.tree[1], x.deal.root)
        return x

    def block(s, meter, b, V, ctx, msg, first=0):
        """The signature or None. first is the least attempt that the coordinator may call."""
        r, key, own, two, twins = s.r, s.key, s.blocks[b], le(b, 2), slice(13 * b, 13 * b + 13)
        fresh = lambda what, i: s.seeds.get(what, i, (s.number << 16) + b, 32)

        # Commit
        meter.begin(OFFLINE)
        sent = meter.round(s.all, two, [x.commit(s.tr, fresh("commit", x.i)) for x in own])
        cms, padded = [x[:64] for x in sent], names.add_cells(sent, s.size, r.cell)

        # Reveal
        meter.begin(ONLINE)
        mu = fips.message_hash(key.pk, ctx, msg)
        to = [two + group(V) + b"".join(cms) + padded + (b"" if i in V else mu) for i in s.all]
        assert len(V) == r.T0 > r.f and max(V) < r.N, "(A2)"
        assert all((i in keys.members(num(x[2:10]))) == (i in V) and cut(x[10:], 64)[i] == own[i].cm for i, x in enumerate(to)), "(A3), (A4)"
        assert len(ctx) <= 255, "(C6)"
        ct = names.content(s.linked, b, mu, cms, names.total(s.pid, b, padded), V)
        sds = meter.round(s.all, to, [x.sd for x in own])

        # Score
        picks = steer(s.pub, mu, [x.name for x in own], cms, sds, padded, s.size, r.cell)
        sent = meter.round(s.all, two + b"".join(sds), [x.score(picks, s.rho[x.i, b], fresh("score", x.i), 2**12) for x in own])
        scores = np.array([names.unpack_words(x, 16, s.size) for x in sent]).T.tolist()
        s.passing = [k for k, pick in enumerate(picks) if pick and s.passes(b, k, scores[k])]
        if (k := next((k for k in s.passing if k >= first), None)) is None:
            return None

        # Prove, where Entries holds (C9) and Rows holds (D3)
        o, pick, common = scores[k], picks[k], []
        named = lambda i: names.name(s.pid, b, i) + ct + le(k, 2) + pick.ctilde
        for i, x in enumerate(own):
            assert k < s.size and x.n[k] is not None and x.o[k] == o[i] and s.passes(b, k, o), "(C8)"
            (_, a, u), (l, rad, _), sigma, Ot, mine = x.fixed[k], x.latent[k], x.rot[k].sigma, Matrix(x.rot[k]), s.twins[i][twins]
            chi = x.rho[k] ^ word(mine)
            entries = dealt_relation.Entries(r, a, u, sigma, l, rad, s.kappa[i], pick.c, Ot, o[i], x.n[k], x.rho[k], chi, mine)
            body = dealt_relation.prove(r, named(i), o[i], chi, entries, s.kappa[i], mine, pick.c, sigma, Ot, x.deal.drafts[Prime][:, 0],
                                        x.draw(8, fresh("prove", i)))
            common.append(x.salts[k] + names.path(x.tree, k) + x.deal.root + le(chi, 2) + body)
        s.proofs = meter.round(s.all, two + numbers(k, *o), [x + y.deal.listing for x, y in zip(common, own)])

        # Answer, where masks and point hold (T1) and (D6)
        called, c, at = le(k, 2) + pick.ctilde + numbers(*o), fips.sample_in_ball(65, pick.ctilde), 32 + 64 * names.depth(s.size)
        to, parts = s.relay(common, [x.deal for x in own], two + called)
        assert all((x.picks[k].ctilde, x.o[k]) == (pick.ctilde, o[x.i]) for x in own), "(C12)"
        assert max(o) < 2**13 and s.passes(b, k, o), "(D5)"
        h = H("dealt-view", ct, called, *common)
        vw, blinds = h.read(64), []
        Delta, Delta2 = K.read(h) * s.Delta, binary.mul(binary.read(h, 1), s.Delta2)
        for i, x in enumerate(common):
            name, root, chi, body, rot = names.name(s.pid, b, i), x[at:at + 64], num(x[at + 64:at + 66]), x[at + 66:], Twist(s.tr, b, k, i, True)
            assert s.root(name, names.climb(name, k, s.leaf(name, k, x[:32], body[:2590]), x[32:at]), root) == s.roots[i][b], "(D7)"
            assert not rot.void, "(D8)"
            masks, elements = (y[:, 1:] for y in own[i].deal.masks(root, parts[i]))
            kappa, twin = s.shared[i][:128], s.shared[i][128:][twins]
            Delta += K.read(h) * dealt_relation.point(r, named(i), o[i], chi, body, kappa, twin, c, rot.sigma, Matrix(rot), masks)
            both = s.beta[i, b, k] ^ s.twin[i][twins] ^ (chi >> np.arange(13) & 1)[:, None]
            Delta2 = Delta2 ^ binary.add(binary.scale(both, binary.read(h, 13)[:, None]))
            blinds += [(K.rows(masks[462:])[0], binary.coefficients(elements.T))] if i in s.keepers else []

        # Lines 16 and 17. prime[j] and bits[j] hold what place j sends toward each keeper, in K and in L.
        pair = lambda label, i, j, x=b"": Stream(label, key.sigma((i, j)), (i, j), vw + x)
        lock = lambda i, x, y: Vec(H("dealt-lock", vw, le(i, 2), bytes(x) + binary.travel(y)))
        Delta, Delta2 = Delta * array(weights(range(1, r.T + 1))), binary.scale(binary.weights(r.T), Delta2)
        part = lambda label, read, zero, i: [read(pair(label, i, j, numbers(i, j)), 1) if i != j else zero for j in s.all]
        xi = [K.join(part("dealt-key-prime", K.many, array([0]), i)) for i in s.keepers]
        xi2 = [np.vstack(part("dealt-key-binary", binary.read, binary.node(0), i)) for i in s.keepers]
        prime = [x + blind * Delta for x, (blind, _) in zip(xi, blinds)]
        prime = [K.join([x[j:j + 1] for x in prime]) for j in s.all]
        bits = np.stack([x ^ binary.mul(blind, Delta2) for x, (_, blind) in zip(xi2, blinds)], 1)
        cover = [lock(j, xi[j].sum(), binary.add(xi2[j])) if j in s.keepers else 0 for j in s.all]
        for j in s.all:
            for l in s.all[j + 1:]:
                pad, pad2 = K.many(pair("dealt-pad-prime", j, l), r.f + 1), binary.read(pair("dealt-pad-binary", j, l), r.f + 1)
                mask = Vec(pair("mask", j, l))
                prime[j], prime[l], cover[j], cover[l] = prime[j] + pad, prime[l] - pad, cover[j] + mask, cover[l] - mask
                bits[[j, l]] ^= pad2
        toward = lambda j: b"".join(bytes(prime[j][i]) + binary.travel(bits[j, i]) for i in s.keepers)
        sent = s.answers = meter.round(s.all, to, [toward(j) + x.respond(k, c, cover[j]) for j, x in enumerate(own)])

        # The coordinator
        got = lambda start, size: b"".join(x[start:start + size] for x in sent)
        locks = [lock(i, K.dec(got(62 * i, 30)).sum(), binary.add(binary.parse(got(62 * i + 30, 32)))) for i in s.keepers]
        return combine(key, s.pub, pick, [x[62 * len(s.keepers):] for x in sent], locks, ctx, msg)


RUNS = (5, 11, 1, 4, 4), (7, 10, 2, 4, 5), (25, 11, 4, 3, 14), (5, 11, 2, 4, 4), (25, 11, 2, 7, 6)


def run(N, cell, a, blocks, size, meter):
    label, seeds, r = f"{N} holders, {cell} bits, {a} on a key, ", Seeds("vectors"), keys.row(4, 2, "ramp", N, N, N // 2 + 1, a, cell)
    if N < 25:
        key = keys.generate(r, seeds, meter)
        yield label + "transcript of key generation", meter.transcript()
    else:
        key = keys.deal(r, seeds.get("deal", 0, 0, 64))
    yield label + "public key", short(key.pk)
    yield label + "kid", key.kid.hex()
    s = Pool(meter, key, blocks, size, seeds, 0)
    yield from ((label + x, y.hex()) for x, y in (("pid", s.pid), ("lst", s.lst), ("tr", s.tr), ("tr'", s.linked)))
    yield label + "transcript with the pool", meter.transcript()
    b, sig = next((b, x) for b in range(blocks) if (x := s.block(meter, b, range(r.T0), b"vectors", b"a message")))
    yield label + "blocks used", str(b + 1)
    yield label + "transcript with the signature", meter.transcript()
    yield label + "signature", short(sig)


def lines(): return (x for one in RUNS for x in run(*one, Meter()))
