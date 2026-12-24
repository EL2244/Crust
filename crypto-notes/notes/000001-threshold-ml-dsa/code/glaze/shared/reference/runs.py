#!/usr/bin/env python3
"""Pingo: a second program for whole runs in the plain, the bound and the default form, written from sections 3, 4, 9 and 13 of
specs/pingo.md on the parts of ../../helped/reference (sections 2 and 5 to 8).

Run: python3 runs.py FILE   for runs.txt, bound.txt, late.txt, bound-keys.txt or far.txt of ../vectors.
     python3 runs.py FILE requests   prints the requests of the first run of runs.txt, bound.txt or late.txt.
It forms each line and exits 0 if all agree. All parties and the coordinator run in one process on honest messages, so the
tests of a party are assertions, and no refusal is played. PLANT=cm, cover, score, seal, state or veil in the
environment changes one rule of section 13, and a line of late.txt must then differ.
"""
import os
import sys
from functools import reduce
from itertools import combinations
from math import comb, lcm
from types import SimpleNamespace

sys.path.append(os.environ.get("PARTS") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "helped", "reference"))
from base import KEYGEN, OFFLINE, ONLINE, Draw, H, Hk, Meter, Seeds, bits, cut, judge, le, num, numbers, short, stream, xor
import fips
import keys
import mpmath
import numpy as np
from attempt import EXP, HI, LO, SC, TAIL, Fix, Horner, Latent, Matrix, Nonce, Score, Steer, Turn, Twist, four, mul, quot, rounded, times
from coins import Coins
from core import sample_from
from glaze_helped import below_q
from names import (CENTRES, LEAF, SIZES, Q, add_cells, climb, commit, content, cover, depth, leaf, listed, name, open_cells, pack_words,
                   path, pool, total, tree, turn, window)
from online import call, combine, public, toss
from relation import HIGH, Claim, Entries, Fold, Four, M, Point, Statement, obj
from names import signed
from values import L, P, Signers, Vec, fe, fes, fits, pack_masked, rho, unpack_masked, wire

PLANT = os.environ.get("PLANT")
xors = lambda parts: reduce(xor, parts, bytes(32))
two = lambda i: le(i, 2)


# Section 3

def row(T, N, A):
    one = next(x for x in (sum(map(keys.whole, c), []) for c in keys.table("pingo", 1)) if (x[0], x[1], x[3]) == (T, N, A))
    c = next(c for c in keys.table("pingo", 2) if (int(c[0]), int(c[1])) == (N, A))
    _, _, f, _, dev1, dev2, B, big, nE = one[:9]
    r = SimpleNamespace(T=T, N=N, f=f, A=A, dev1=dev1, dev2=dev2, nE=nE, nine=one[:9], stock=False, dealt=False, cell=10, g=N - A + 1)
    s, r.piece, noise, beta = int(c[2]), keys.whole(c[3]), keys.whole(c[4]), keys.whole(c[5])
    r.sizes, r.eleven = {s: (noise, beta)}, [N, A, s, *r.piece, *noise, *(beta + [0] * 4)[:4]]
    r.L = lcm(*range(1, min(r.g, A) + 1))
    r.D = r.L << 10
    delta, varpi = keys.DELTA, keys.VARPI
    r.Bt, r.v0, r.v1 = keys.floor(varpi * B / 10**4), keys.ceil(big / delta / 100), keys.ceil((big + 600) / delta / 100)
    r.far = 256 * ((r.v0 + r.v1 + 8192) // 512)
    r.extra = 44 + next(e for e in range(64) if 10**4 * 4**e > 2574**2 * comb(T - 1, f))
    r.V1, r.V2 = dev1**2 // A, dev2**2 // A - 5592406
    r.half = keys.nearest(2**26 * r.Bt**2 * mpmath.log(2))
    r.Theta = keys.floor(2**63 * (1 + mpmath.mpf(226) * r.Bt / 10**4 / 2**14 + 1 / delta / 10**5))
    assert [r.Bt, r.v0, r.v1, r.far, r.extra] == one[9:]
    r.pieces = {G: G[m % r.g] for m, G in enumerate(combinations(range(N), r.g))}
    return r


def head(r, version): return bytes([version]) + b"".join(le(x, 8) for x in r.nine + r.eleven)
def turns(r, S): return [[S[(j + a) % r.T] for a in range(r.A)] for j in range(r.T if r.A < r.T else 1)]


# Section 4, with the changes of section 13

def deal(r, S, fixed):
    """The dealer of the tests, on the first seed whose key passes the check on the turns of S."""
    for number in range(8):
        seed, nine = fixed.get("deal", 0, number, 64), b"".join(le(x, 8) for x in r.nine)
        draw = lambda what: H("deal", seed, nine, what).read(64)
        seeds = {G: H("deal-seed", draw(b"seeds"), le(m, 4)).read(32) for m, G in enumerate(r.pieces)}
        k = keys.Key(r, Hk("description", head(r, 1)).read(64), draw(b"sid"), draw(b"salt"), draw(b"rho")[:32], seeds)
        try:
            whole = sum(map(k.piece, r.pieces))
            k.seal(bytes(64), whole % 2**10, k.image(whole >> 10))
            for active in turns(r, S):
                for i in active:
                    k.turn(i, active)
            return k
        except AssertionError:
            pass


def generate(r, form, fixed, meter):
    N, q = r.N, Q
    everyone, pairs = range(N), [(i, j) for i in range(N) for j in range(N) if i != j]
    others = lambda i: [j for j in everyone if j != i]
    messages = lambda values, parts: [values[i] + b"".join(parts[i, j] for j in others(i)) for i in everyone]
    replies = lambda values, parts: [b"".join(values) + b"".join(parts[j, i] for j in others(i)) for i in everyone]
    lasting = [fixed.get("party", i, 0, 64) for i in everyone]
    identity = [fips.keygen(87, stream("enrol-identity", s).read(32)) for s in lasting]
    kem = [fips.kem_keygen(*cut(stream("enrol-kem", s).read(64), 32)) for s in lasting]
    did = Hk("description", head(r, form), *(identity[i][0] + kem[i][0] for i in everyone)).read(64)
    meter.begin(KEYGEN)

    # Round 1
    fresh = [fixed.get("run", i, 0, 64) for i in everyone]
    if form > 1:
        fresh = [Hk("build", lasting[i], bytes([i]) * 32, fresh[i]).read(64) for i in everyone]
    run = [Hk("run", lasting[i], did, two(i), fresh[i]).read(64) for i in everyone]
    draw = lambda i, kind, x, size: Hk("draw", run[i], bytes([kind]), x).read(size)
    coin = [draw(i, 0, le(0, 4), 64) for i in everyone]
    cm = [Hk("coin", did, two(i), coin[i]).read(64) for i in everyone]
    seeds, held, boxed = {}, [0] * N, {p: b"" for p in pairs}
    for G, dealer in r.pieces.items():
        seeds[G] = draw(dealer, 1, le(held[dealer], 4), 32)
        for j in G:
            held[j] += 1
            if j != dealer:
                boxed[dealer, j] += seeds[G]
    ss, ct, parcel = {}, {}, {}
    for i, j in pairs:
        ss[i, j], ct[i, j] = fips.kem_encaps(kem[j][0], draw(i, 2, le(j, 4), 32))
        x = did, two(i), two(j), cm[i], ct[i, j], ss[i, j]
        box = xor(boxed[i, j], Hk("pad", *x).read(len(boxed[i, j])))
        parcel[i, j] = ct[i, j] + box + Hk("tag", *x, box).read(32)
    meter.round(everyone, b"", messages(cm, parcel))

    # Round 2
    assert all(fips.kem_decaps(kem[j][1], ct[i, j]) == ss[i, j] for i, j in pairs), "(G2)"
    sid = Hk("view", did, *cm).read(64)
    tossed = Hk("toss", sid, *coin)
    seed, salt = tossed.read(32), tossed.read(64)
    k = keys.Key(r, did, sid, salt, seed, seeds)
    root = lambda i, j: k.root((min(i, j), max(i, j)))
    same = {(i, j): Hk("same", sid, two(i), two(j), ct[j, i], ss[j, i], root(i, j)).read(32) for i, j in pairs}
    sent = coin
    if form > 1:
        par = [Hk("parcels", sid, two(i), *(parcel[j, i] for j in others(i))).read(64) for i in everyone]
        sent = [xor(coin[i], Hk("veil", b"\0", sid, two(i), par[i], *(same[j, i] for j in others(i))).read(64)) for i in everyone]
    meter.round(everyone, replies(cm, parcel), messages(sent, same))

    # Round 3
    for A in combinations(everyone, r.A):
        for i in A:
            keys.key_check(r, k.share_and_rest(i, set(A))[1])  # (G5), which the bound forms run in round 5
    step, sd, entry = pow(2**10, -1, q), [], []
    for i in everyone:
        frac = sum((k.piece(G) for G, dealer in r.pieces.items() if dealer == i), np.zeros(2816, np.int64))
        img = k.image(frac * step % q)
        for j in others(i):
            x, y = k.masks(min(i, j), max(i, j))
            img, frac = (img + x, frac + y) if j > i else (img - x, frac - y)
        op = fips.pack(frac % 2**10, 10) + fips.pack(img % q, 23)
        sd.append(draw(i, 3, Hk("state", k.root((i,)), op).read(64) if form > 1 and PLANT != "state" else k.root((i,)), 64))
        s = Hk("commit", sid, two(i), sd[i])
        entry.append(s.read(64) + xor(op, s.read(7936)))
    meter.round(everyone, replies(coin, same), entry)

    # Rounds 4 and 5
    lst, sent, reply = Hk("list", sid, *entry).read(64), sd, b"".join(sd)
    if form > 1:
        gate = {(i, j): Hk("gate", lst, two(i), two(j), root(i, j)).read(32) for i, j in pairs}
        sent = messages([xor(sd[i], Hk("veil", b"\1", lst, two(i), *(gate[j, i] for j in others(i))).read(64)) for i in everyone], gate)
        reply = [reply + xors(gate[j, i] for j in others(i)) for i in everyone]
    meter.round(everyone, b"".join(entry), sent)
    fr, t = np.zeros(2816, np.int64), 0
    for l in everyone:
        s = Hk("commit", sid, two(l), sd[l])
        assert s.read(64) == entry[l][:64], "(G7)"
        op = xor(entry[l][64:], s.read(7936))
        fr, t = (fr + fips.unpack(op[:3520], 10)) % 2**10, t + fips.unpack(op[3520:], 23)
    k.seal(lst, fr, (t - k.image(fr * step % q)) % q)
    signed = [fips.sign(identity[i][1], b"pingo/certify", k.kid + two(i), draw(i, 4, k.kid, 32)) for i in everyone]
    meter.round(everyone, reply, signed)
    meter.round(everyone, b"".join(signed))
    assert len(k.record) == 8224 and all(fips.verify_listed(identity[i][0], b"pingo/certify", k.kid + two(i), signed[i]) for i in everyone), "(G8)"
    return k


# Late binding: radii, veils, entries and the relation

SHIFTS = [1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 0]
RADII = [14] + [10] * 14 + [13]
MIDDLES = [(2**15 + HIGH[0]) // 2] + [(HIGH[l - 1] - 1 + HIGH[l]) // 2 for l in range(1, 16)]
NEXT = obj(TAIL[1:])


def Radii(s):
    out = []
    for l in range(16):
        while True:
            rad = LO[l] + ((HI[l] - LO[l]) * bits(s, 128) >> 128)
            e = Horner(EXP, 5 * 2**117 + (-rad * rad >> 114), 120)
            h = (SC[l] * rad >> 116) * (e * e >> 120) >> 120
            for _ in range(8):
                h = h * h >> 120
            if bits(s, 120) >> SHIFTS[l] < h:
                break
        out.append(rad)
    return out


def LateLatent(ah, u, rot, radii):
    l = sum((u + rot.sigma) % M < p for p in TAIL[1:16])
    y = -obj(rot.s) * ah
    for t in range(256, -1, -1):
        v = rot.v[t].astype(object)
        y[t:] -= quot(v @ y[t:] << 41, v @ v) * v + 2**39 >> 40
    return l, radii[l], radii[l] * y >> 112


def VeiledNonce(s, key, g, veil):
    while True:
        n0 = sample_from(SimpleNamespace(n1=1280, n2=1536), four("sample", s, 136 * 80).tobytes(), (key.V[0], 1), (key.V[1], 1))
        if n0 is None:
            continue
        w = sum((obj(key.X[p].T @ n0[p]) << 96) // (key.D * V) for p, V in zip((slice(1280), slice(1280, None)), key.V))
        pull = (mul(key.inv, g[:256]) << 16) - mul(key.phi, w) >> 112
        limbs = np.stack([pull >> 26 * j & 2**26 - 1 for j in range(3)] + [pull >> 78], 1).astype(np.int64)
        y = rounded(s, (obj(n0) << 64) + (key.X @ limbs).astype(object) @ obj(2 ** (26 * j) for j in range(4)) // (key.D << 16))
        image = (fips.times_a(key.A, y[:1280]) + y[1280:] + veil) % Q
        if image.max() < Q - 1:
            return y, image // key.width


class Form:
    """The entries of a proof, their sizes and centres, and the claim."""

    def __init__(F, number):
        F.number, F.late = number, number == 3
        F.leaf = LEAF + 16 * F.late
        F.sizes = SIZES[:LEAF] + RADII * F.late + SIZES[LEAF:]
        F.centres = obj(CENTRES[:LEAF], MIDDLES * F.late, CENTRES[LEAF:])
        F.count = len(F.sizes)

    def entries(F, st, x, l, rt):
        if not F.late:
            return x
        r = x[257] + st.sigma - M * x[258]
        x[295:299] = obj(Four(4 * (r - NEXT[l]) * (TAIL[l] - 1 - r) + 1))
        assert x[274] == rt[l], "(R11)"
        return obj(x[:LEAF], rt, x[LEAF:])

    def weights(F, nm, o, masked):
        s = H("fold", b"\0", nm, two(o), signed(masked))
        return s.read(64), obj([fe(s) for _ in range(37 + F.late)])

    def claim(F, st, g, x, kappa, sums, star):
        if not F.late:
            return Claim(st, g, x, kappa, sums, star)
        rt, x = obj(x[LEAF:F.leaf]), obj(x[:LEAF], x[F.leaf:])
        X, Y, Z = Claim(st, g[:37], x, kappa, sums, star)
        e = obj([1 - sum(x[259:274])], x[259:274])
        X[434] -= e @ NEXT
        Y[405:421] += g[37] * rt
        return X % P, Y % P, (Z + g[37] * x[274]) % P


# Sections 9 and 13: the session

class Active:
    def __init__(s, F, key, pid, b, i, active, K, fresh):
        s.F, s.key, s.b, s.i, s.K, s.name, s.kept = F, key, b, i, K, name(pid, b, i), key.turn(i, active)
        s.draw = lambda e, x: Draw(key.sigma((i,)), pid, b, i, e, x)
        d = s.draw(4, s.draw(3, fresh).read(32) if F.number == 1 else b"")
        s.fixed, s.radii, s.salts = zip(*[(Fix(d), Radii(d) if F.late else [], d.read(32)) for _ in range(K)])
        s.rt = [[rad + 2**99 >> 100 for rad in x] for x in s.radii]

    def leaves(s, masks):
        return [leaf(s.name, k, s.salts[k], obj(a, [u], s.rt[k]) - s.F.centres[:s.F.leaf] + masks) for k, (_, a, u) in enumerate(s.fixed)]

    def commit(s, tr, fresh, veil):
        r, t, F = s.key.row, s.kept, s.F
        d = s.draw(5, fresh if F.number == 1 else tr + fresh)
        s.turn, s.sd = Turn(s.key.rho, r.V1, r.V2, r.Bt, t.D, t.rest, t.kappa, t.inv, t.phi), d.read(48)
        s.rot, s.latent, s.nonce = [Twist(tr, s.b, k, s.i) for k in range(s.K)], [], []
        for k, ((ah, _, u), rot) in enumerate(zip(s.fixed, s.rot)):
            s.latent.append(LateLatent(ah, u, rot, s.radii[k]) if F.late else Latent(d, ah, u, rot))
            s.nonce.append(VeiledNonce(d, s.turn, s.latent[k][2], veil(k)) if F.late else Nonce(d, s.turn, s.latent[k][2]))
        s.bound = s.name + (tr if F.number > 1 and PLANT != "cm" else b"")
        s.cm, pad = commit(s.bound, s.sd, s.K)
        return s.cm + pack_words((np.array([cells for _, cells in s.nonce]) + pad) % 1024, 10)

    def score(s, picks, masks, x):
        d, s.picks, s.rho = s.draw(7, x), picks, [int(v) for v in masks]
        s.n = [None if pick is None or rot.void else Score(d, s.turn, pick.c, g) for pick, rot, (*_, g) in zip(picks, s.rot, s.latent)]
        s.o = [0 if n is None else (n - v) % 2**13 for n, v in zip(s.n, s.rho)]
        return numbers(*s.o)


class Pool:
    def __init__(p, meter, form, key, S, blocks, K, seeds, number, bd):
        r, p.F, p.key, p.S, p.K, p.pub, p.seeds, p.number = key.row, Form(form), key, S, K, public(key), seeds, number
        p.turns, p.place, p.sg = turns(r, S)[:blocks], {i: j for j, i in enumerate(S)}, Signers(S, r.f, key.sigma)
        p.actives, p.next = [p.turns[b % len(p.turns)] for b in range(blocks)], 0
        meter.begin(OFFLINE)
        request, fresh = numbers(*S, blocks, K), lambda i: seeds.get("name", i, number, 64)
        if form == 1:
            sent = [H("fresh", fresh(i)).read(32) for i in S]
        else:
            request += seeds.get("request", 0, number, 32)
            sent = [H("fresh", key.sigma((i,)), two(i), bd(i), fresh(i)).read(32) for i in S]
        meter.round(S, request, sent)
        p.pid, to = pool(key.kid, request, sent), b"".join(sent)
        coins = Coins(p.sg, p.pid, [p.places(x) for x in p.actives], K, r.nE, r.far)
        for sent, replies in coins:
            meter.round(S, to, sent)
            to = replies
        p.d = cut(coins.d, K)
        sent, p.active, p.trees, p.kappa = {i: b"" for i in S}, {}, {}, {}
        for t, active in enumerate(p.turns):
            for i in active:
                p.kappa[t, i] = obj(key.turn(i, active).kappa[:128]) + p.kappa_masks(t, i).value
                assert fits(p.kappa[t, i], [14] * 128, r.extra), "(C3)"
                sent[i] += pack_masked(p.kappa[t, i], [14] * 128, r.extra)
        for b, active in enumerate(p.actives):
            for i in active:
                s = p.active[b, i] = Active(p.F, key, p.pid, b, i, active, K, seeds.get("roots", i, number, 32))
                p.trees[b, i] = tree(s.name, s.leaves(p.early(b, i).value))
                sent[i] += p.trees[b, i][1]
        roots = meter.round(S, to, list(sent.values()))
        p.lst = listed(p.pid, roots)
        points, last = toss(p.sg, p.lst)
        meter.round(S, [b"".join(roots[:j] + roots[j + 1:]) for j in range(r.T)], points)
        p.tr = turn(p.lst, coins.g, coins.d, last)
        if p.F.late:
            tag = lambda j, l: p.pair("echo", j, l, p.tr + numbers(j, l)).read(32)
            meter.round(S, last, [b"".join(tag(j, l) for l in S if l != j) for j in S])
            meter.round(S, [xors(tag(j, l) for j in S if j != l) for l in S])
        else:
            meter.round(S, last)

    def places(p, parties): return [p.place[i] for i in parties]
    def pair(p, label, i, j, x): return p.sg.under(label, p.places((i, j)), x)
    def kappa_masks(p, t, i): return p.sg.masks("kappa", p.pid + numbers(t, i), [14] * 128, 0, p.place[i])
    def early(p, b, i): return p.sg.masks("early", name(p.pid, b, i), p.F.sizes[:p.F.leaf], 0, p.place[i])

    def veil(p, b, i):
        def of(k):
            v = np.zeros(1536, np.int64)
            for l in p.actives[b]:
                if l != i:
                    v += (1 if p.place[l] > p.place[i] else -1) * np.array(below_q(p.pair("veil", i, l, p.pid + numbers(b, k)), 1536), np.int64)
            return v % Q * (PLANT != "veil")
        return of

    def block(p, meter, b, ctx, msg, count, answer=True, start=0):
        """The signature or None. count numbers the fresh bytes. Without answer the block ends after Prove."""
        key, r, sg, K, S, F, active = p.key, p.key.row, p.sg, p.K, p.S, p.F, p.actives[b]
        own, keepers, idle, bound = [p.active[b, i] for i in active], active[:r.f + 1], [j for j in S if j not in active], F.number > 1
        others, fresh = lambda i, among: [j for j in among if j != i], lambda what, i: p.seeds.get(what, i, count, 32)
        meter.begin(OFFLINE)
        sent = meter.round(active, two(b), [s.commit(p.tr, fresh("commit", s.i), p.veil(b, s.i)) for s in own])
        cms, padded = [x[:64] for x in sent], add_cells(sent, K)

        # Reveal
        meter.begin(ONLINE)
        mu, digest = fips.message_hash(key.pk, ctx, msg), total(p.pid, b, padded)
        ct = p.ct = content(p.tr, b, mu, cms, digest)
        gate = lambda j, i: p.pair("gate", i, j, ct + numbers(j, i)).read(32)
        covered = lambda s: reduce(xor, (cover(ct, j, s.i, gate(j, s.i)) for j in (others(s.i, S) if bound and PLANT != "cover" else idle if s.i in keepers else [])), s.sd)
        gates = lambda j: b"".join(gate(j, i) for i in (others(j, active) if bound else [] if j in active else keepers))
        meter.round(S, [two(b) + b"".join(cms) + (padded if j in active else digest) for j in S],
                    [gates(j) + (covered(p.active[b, j]) if j in active else b"") for j in S])

        # Score
        opened = [commit(s.bound, s.sd, K) for s in own]
        picks, shown = [Steer(p.pub, mu, x) for x in open_cells(padded, [pad for _, pad in opened])], sg.bits("bit", p.pid + two(b), K, p.places(active))
        to = [two(b) + b"".join(s.sd for s in own) + (xors(gate(j, i) for j in others(i, S)) if bound else b"") for i in active]
        sent = meter.round(active, to, [s.score(picks, rho(shown)[:, a], ct if bound and PLANT != "score" else fresh("score", s.i)) for a, s in enumerate(own)])
        if (k := call(r, p.d[b], sent, picks, 0, start)) is None:
            return None

        # Prove
        scores, pick, proofs = [num(cut(x, 2)[k]) for x in sent], picks[k], []
        early = {i: p.early(b, i) for i in active}
        late = {i: sg.masks("late", ct + numbers(k, i), SIZES[LEAF:], 19, p.place[i]) for i in active}
        named = lambda i: name(p.pid, b, i) + ct + two(k) + pick.ctilde
        for a, s in enumerate(own):
            assert s.n[k] is not None and window(r.v0, r.v1, p.d[b][k], scores), "(C8)"
            sums, masks, (_, dir, u), (l, rad, _) = shown.value[k, a], obj(early[s.i].value, late[s.i].value), s.fixed[k], s.latent[k]
            st = Statement(r, pick.c, s.rot[k].sigma, Matrix(s.rot[k]), s.o[k])
            x = F.entries(st, Entries(st, dir, u, l, rad, s.kept.kappa, s.n[k], s.rho[k], sums), l, s.rt[k])
            masked = x - F.centres + masks[:F.count]
            assert fits(masked, F.sizes, r.extra), "(C10)"
            h, g = F.weights(named(s.i), s.o[k], masked)
            X, Y, Z = F.claim(st, g, x, s.kept.kappa, sums, masks[-1])
            assert X @ Y % P == Z, "(C9)"
            proofs.append(s.salts[k] + path(p.trees[b, s.i], k) + pack_masked(masked, F.sizes, r.extra) + wire(Fold(X, Y, h, masks[F.count:])))
        assert {len(x) for x in proofs} == {32 + 64 * depth(K) + -(-((3010 if F.late else 2843) + F.count * r.extra) // 8) + 608}
        p.k, p.proofs, request = k, proofs, two(b) + numbers(k, *scores)
        if bound:
            passes = lambda j, i: p.pair("pass", i, j, ct + numbers(k, j, i)).read(32)
            seal = lambda i, o, n: H("seal", ct, two(k), two(i), two(o), b"\xff", b"".join(passes(j, i) for j in others(i, active if PLANT == "seal" else S))).read(n)
            sealed = {i: xor(x, seal(i, o, len(x))) for i, o, x in zip(active, scores, proofs)}
            p.replies = meter.round(S, [request if j in active else numbers(b, k) for j in S],
                                    [b"".join(passes(j, i) for i in others(j, active)) + sealed.get(j, b"") for j in S])
        else:
            p.replies = meter.round(active, request, proofs)
        called = two(k) + pick.ctilde + numbers(*scores)
        view = H("view", ct, called, *proofs)
        vw = p.vw = view.read(64)
        if not answer:
            return proofs

        # Answer
        c, t, at, Delta = fips.sample_in_ball(65, pick.ctilde), b % len(p.turns), 32 + 64 * depth(K), 0
        for a, (i, proof) in enumerate(zip(active, proofs)):
            masked, sent = unpack_masked(proof[at:-608], F.sizes, r.extra), [num(x) for x in cut(proof[-608:], 32)]
            rot, x = Twist(p.tr, b, k, i), name(p.pid, b, i)
            assert climb(x, k, leaf(x, k, proof[:32], masked[:F.leaf]), proof[32:at]) == p.trees[b, i][1] and not rot.void, "(C13)"
            st, (h, g) = Statement(r, c, rot.sigma, Matrix(rot), scores[a]), F.weights(named(i), scores[a], masked)
            masks, kappa, sums = np.hstack([early[i].points, late[i].points]), p.kappa[t, i] - p.kappa_masks(t, i).points, shown[k, a].points
            Delta = Delta + fe(view) * obj(Point(*F.claim(st, g, masked + F.centres - m[:F.count], kappa[j], sums[j], m[-1]), h, sent, m[F.count:])
                                           for j, m in enumerate(masks))
        xi, blind = sg.fields("key", vw, r.f + 1, p.places(keepers)), sg.fields("blind", vw, r.f + 1)
        pads, masks = sg.pads("pad", range(r.T), vw, fes(r.f + 1), P), sg.pads("mask", p.places(active), vw, Vec, Q)
        parts = [(L("p", j, r.T) * (xi.points[j] + blind.points[j] * Delta[j]) + pads[j]) % P for j in range(r.T)]
        locks = lambda xi: {i: Vec(H("lock", vw, two(i), le(x % P, 32))) for i, x in zip(keepers, xi)}
        lock = locks(xi.value)
        z = {s.i: pack_words((s.nonce[k][0][:1280] + times(c, s.kept.share) + masks[p.place[s.i]] + lock.get(s.i, 0)) % Q, 23) for s in own}
        salt = {i: x[:32] for i, x in zip(active, proofs)} if bound else {}
        to = [two(b) + called + b"".join(x for i, x in zip(active, proofs) if i != j) + salt.get(j, b"") for j in S]
        p.answers = meter.round(S, to, [wire(parts[p.place[j]]) + z.get(j, b"") for j in S])
        return combine(key, p.pub, pick, z.values(), locks(sum(parts)).values(), ctx, msg)

    def sign(p, meter):
        while True:
            p.next += 1
            if sig := p.block(meter, p.next - 1, b"vectors", b"a message", (p.number << 16) + p.next - 1):
                return sig


# The runs of tests/vectors.rs

SEEDS = Seeds("vectors")
ROWS = [(5, 5, 3, [0, 1, 2, 3, 4]), (5, 7, 3, [0, 2, 3, 5, 6]), (5, 7, 5, [1, 2, 3, 4, 5]), (7, 10, 4, [0, 1, 2, 4, 6, 8, 9])]


def runs(form):
    for T, N, A, S in ROWS if form == 1 else ROWS[:1] + ROWS[2:]:
        label, r, meter = f"{T} of {N}, {A} active", row(T, N, A), Meter()
        key = generate(r, form, SEEDS, meter) if N == T else deal(r, S, SEEDS)
        if N == T:
            yield f"{label}, transcript of key generation", meter.transcript()
        if form == 1:
            yield f"{label}, public key", short(key.pk)
        yield f"{label}, kid", key.kid.hex()
        p = Pool(meter, form, key, S, 6, 5, SEEDS, 0, lambda i: bytes([i if N == T else 7]) * 32)
        yield from ((f"{label}, {x}", getattr(p, x).hex()) for x in ("pid", "lst", "tr"))
        yield f"{label}, transcript with the pool", meter.transcript()
        sig = p.sign(meter)
        yield f"{label}, blocks used", str(p.next)
        yield f"{label}, transcript with the signature", meter.transcript()
        yield f"{label}, signature", short(sig)
        proofs = p.block(Meter(), 5, b"a context", b"a message", 5, False)
        yield f"{label}, ct of block 5", p.ct.hex()
        if form > 1:
            yield f"{label}, replies to Prove in block 5", short(b"".join(p.replies))
        yield f"{label}, proofs of block 5", short(b"".join(proofs))
        if form == 1:
            yield f"{label}, view of block 5", p.vw.hex()


class Recorder(Meter):
    """Prints each request of a run."""

    def round(m, parties, to, replies=()):
        print("step =", bytes([m.phase, m.step, bool(replies), *parties]).hex())
        for x in [to] * len(parties) if isinstance(to, bytes) else to:
            print("request =", x.hex())
        return super().round(parties, to, replies)


def requests(file, form):
    """The requests of the first run of the file, each part followed by the file's own line on its transcript."""
    kept, meter, S = dict(x.rstrip("\n").split(" = ") for x in open(file) if not x.startswith("#")), Recorder(), ROWS[0][3]
    line = lambda what: print("step = ff\ntranscript =", kept[f"5 of 5, 3 active, transcript {what}"])
    key = generate(row(5, 5, 3), form, SEEDS, meter)
    line("of key generation")
    p = Pool(meter, form, key, S, 6, 5, SEEDS, 0, lambda i: bytes([i]) * 32)
    line("with the pool")
    p.sign(meter)
    line("with the signature")


def bound_keys():
    for form, T, N, A in (2, 5, 5, 3), (3, 5, 7, 5):
        meter = Meter()
        key = generate(row(T, N, A), form, SEEDS, meter)
        yield f"form {form}, {T} of {N}, transcript", meter.transcript()
        yield f"form {form}, {T} of {N}, public key", short(key.pk)
        yield f"form {form}, {T} of {N}, kid", key.kid.hex()


def far():
    S = ROWS[1][3]
    key, bd = deal(row(5, 7, 3), S, SEEDS), lambda i: bytes([7]) * 32
    for form in 1, 2, 3:
        meter = Meter()
        p = Pool(meter, form, key, S, 270, 2, SEEDS, 0, bd)
        yield f"form {form}, long pool, tr", short(p.tr)
        p.next = 258
        for _ in range(2):
            sig = p.sign(meter)
            yield f"form {form}, long pool, signature in block {p.next - 1}", short(sig)
            yield f"form {form}, long pool, transcript with block {p.next - 1}", short(bytes.fromhex(meter.transcript()))
        p = Pool(meter, form, key, S, 1, 270, SEEDS, 1, bd)
        p.block(Meter(), 0, b"a context", b"a message", 0 if form == 1 else 1 << 16, True, 258)
        yield f"form {form}, wide pool, tr", short(p.tr)
        yield f"form {form}, wide pool, replies to Prove on attempt {p.k}", short(b"".join(p.replies))
        yield f"form {form}, wide pool, replies to Answer", short(b"".join(p.answers))


if __name__ == "__main__":
    part = os.path.basename(sys.argv[1]).split(".")[0]
    if sys.argv[2:] == ["requests"]:
        sys.exit(requests(sys.argv[1], {"runs": 1, "bound": 2, "late": 3}[part]))
    judge(sys.argv[1], {"runs": lambda: runs(1), "bound": lambda: runs(2), "late": lambda: runs(3), "bound-keys": bound_keys, "far": far}[part]())
