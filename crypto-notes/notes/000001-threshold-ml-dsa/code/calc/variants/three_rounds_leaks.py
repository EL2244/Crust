"""What the messages of Pingo in three rounds show when masks repeat, a state is copied or one store too many leaks.

Run: python3 three_rounds_leaks.py   (about five minutes on three cores)

The signers are those of _three_rounds.py, on the stock row for 5 of 5: real sizes, masks, relation, folding and locks, a dealt key, an ideal engine with true coins, and floats for directions, radii and nonces.
Each move reads messages, public values and the stores of the parties that it names. The values of honest signers serve only to judge the result.
"Norm and product" are the squared norm of the first 256 of the 257 entries of a direction and their part of the product in (R7). Three signers also hold all pieces on this row, so part 4 shows how locks and masks open, and no gain beyond the key.
"""
import sys
from fractions import Fraction
from math import exp, isqrt
from multiprocessing import Pool

from _shared_fixed import rest
from _three_rounds import *

at = lambda name: sp.PLACE[name].start
RADIUS, CHANCE, bad = 65570, exp(-LEVEL) * -expm1(-WINDOW), []  # 2^12 times a radius near the mean, and the chance that a total lies in the window


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def ready(seed, sizes, drop=(), corrupt=()):
    lead = Lead(World(seed, drop), 32, corrupt)
    assert lead.pool(sizes)
    return lead


class Fresh(View):
    """For controls: a second proof of an attempt reads field masks that no other proof reads."""

    def fold_mask(v, j, i, name): return super().fold_mask(j, i, (*name[:3], name[3] + LAZY))


def rms(x): return np.mean(np.square(x))**0.5
def forget(): twist.cache_clear(), matrix.cache_clear(), PICKS.clear()


def scores_from(vs):
    """All scores of one prover from four or more proofs whose later entries lie under one mask, or None.
    (R9) gives three linear equations in the gap and its two roots, and (R8) modulo 2^63 then leaves one radius."""
    d = [{x: int(v[at(x)] - vs[0][at(x)]) for x in ("gap", "gap_root", "gap_second", "gap_rest", "radius", "product")} for v in vs]
    rows = [[Fraction(2 * x[y]) for y in ("gap", "gap_root", "gap_second")] + [Fraction(-(x["gap"]**2 + x["gap_root"]**2 + x["gap_second"]**2 + x["gap_rest"]))] for x in d[1:4]]
    det = lambda m: sum(m[0][j] * (m[1][(j + 1) % 3] * m[2][(j + 2) % 3] - m[1][(j + 2) % 3] * m[2][(j + 1) % 3]) for j in range(3))
    if not det(rows):
        return None
    first = det([[r[3], r[1], r[2]] for r in rows]) / det(rows)
    if first.denominator != 1:
        return None
    gap = [int(first) + x["gap"] - HALF for x in d]
    for r in range(2**15, sp.HIGH[-1] + 1):
        s, k = min((((r + x["radius"]) & -(r + x["radius"])).bit_length() - 1, k) for k, x in enumerate(d))
        mod = 2**(63 - s)
        f = ((gap[k] >> s) * pow(r + d[k]["radius"] >> s, -1, mod) + mod // 2) % mod - mod // 2 - d[k]["product"]
        if all(((r + x["radius"]) * (f + x["product"]) - g) % 2**63 == 0 for x, g in zip(d, gap)):
            return [g - (r + x["radius"]) * (f + x["product"]) >> 63 for x, g in zip(d, gap)]


def late_label(job):
    """Blocks of four eager attempts among honest signers. Gives the provers with four proofs and those whose scores all come out."""
    seed, drop = job
    lead = ready(seed, ((4, 4),), drop)
    lead.score(0)
    full = [i for i in turn(0) if all((i, k) in lead.got[0]["proofs"] for k in range(4))]
    found = [scores_from([lead.got[0]["proofs"][i, k]["v"] for k in range(4)]) == lead.who[i].last["n"] for i in full]
    forget()
    return len(full), sum(found)


def first_values(one, two):
    """The squared norm of the first 256 entries of the direction and their part of the product. one and two are (weights, first value of the folding) under one field mask."""
    inv = pow(one[0][5] - two[0][5], -1, P)
    u, w, scale = (one[1] - two[1]) * inv % P, 4 * (one[0][0] - two[0][0]) * inv % P, 2**36
    a, b, dot = [scale, w], [0, P], lambda x, y: x[0] * y[0] + x[1] * y[1]
    while True:  # a reduced basis of the lattice of pairs (scale n, w n modulo P)
        a, b = sorted((a, b), key=lambda x: dot(x, x))
        m = (2 * dot(a, b) + dot(a, a)) // (2 * dot(a, a))
        if m == 0:
            break
        b = [b[0] - m * a[0], b[1] - m * a[1]]
    t, det = [scale * 2**26, u], a[0] * b[1] - a[1] * b[0]
    x, y = (2 * (t[0] * b[1] - t[1] * b[0]) + det) // (2 * det), (2 * (a[0] * t[1] - a[1] * t[0]) + det) // (2 * det)
    return (x * a[0] + y * b[0]) // scale, u - x * a[1] - y * b[1]


def weights(lead, b, ct, k, i, ctilde, o, proof): return sp.field(sp.first_coin((lead.pid, b, ct, k), i, dict(view=ctilde, o=o), proof["v"], ()), n=37), proof["sent"][0]
def guess(part, gap=0): return (gap - HALF - RADIUS * part) / 2**63


def true_parts(lead, x, b, k, i):
    """For the judge: the two values that first_values looks for."""
    a = obj(x["a"][k])[:256]
    return a @ a, a @ (np.append(x["kc"][k], isqrt(BI**2 - x["kc"][k] @ x["kc"][k])) @ matrix(lead.tr, b, k, i))[:256]


def both_kinds(job):
    """An eager attempt in the window is released, and its provers are then asked to prove it as a lazy one.
    Gives the count of requests, and for each second proof whether norm and product came out, the estimate of the score and the score."""
    seed, drop, fresh = job
    lead, asked, out = ready(seed, ((8, 7),), drop), 0, []
    lead.score(0)
    x = lead.got[0]
    for k in lead.good(0, "eager")[:1]:
        if lead.call(0, k)[0]["opened"]:
            for n, i in enumerate(turn(0)):
                asked += 1
                lead.who[i].view.__class__ = Fresh if fresh else View
                if second := lead.who[i].prove(block=0, k=k, scores=x["scores"][k]):
                    found = first_values(*(weights(lead, 0, x["ct"], k, i, x["pick"][k][2], x["scores"][k][n], p) for p in (x["proofs"][i, k], second)))
                    out.append((found == true_parts(lead, lead.who[i].last, 0, k, i), guess(found[1]), lead.who[i].last["n"][k]))
    forget()
    return asked, out


def gap_from(d):
    """The gaps that fit the differences of the gap and of the three entries for (R9) between two proofs."""
    low, high, sign = max(-TOL, -TOL + d[0]), min(TOL, TOL + d[0]), 1 if d[0] > 0 else -1
    if low >= high:
        return []
    while high - low > 1:
        m = (low + high) // 2
        low, high = (m, high) if sign * (isqrt(TOL**2 - m * m) - isqrt(TOL**2 - (m - d[0])**2)) > sign * d[1] else (low, m)
    return [e for e in range(low - 200, low + 200) if max(abs(e), abs(e - d[0])) <= TOL and [x - y for x, y in zip(rest(TOL**2 - e * e), rest(TOL**2 - (e - d[0])**2))] == d[1:]]


def last_weight(gap, norm, part):
    """Candidates for the size of the last entry of the rotated vector k. Radius times product is the gap less a multiple of 2^63, and the norm bounds the last entry of the direction."""
    low, high = isqrt(max(2**26 - 30000 - norm, 0)), isqrt(max(2**26 + 30000 - norm, 0)) + 1
    found, room = set(), high * BI * 2**24 * 5 // 16
    for n in range(-400, 400) if low >= 120 else ():
        N = gap - HALF - 2**63 * n
        ends = sorted(N / (part + e) for e in (-room, room))
        r = np.arange(54000, 78000) if abs(part) <= room else np.arange(max(54000, int(ends[0])), max(min(78000, int(ends[1]) + 2), 0))
        for q in r[((abs(N) >> 32) % r * (2**32 % r) + abs(N) % 2**32) % r == 0]:
            d = abs(N // int(q) - part)
            found |= {d // y for y in range(low, high + 1) if d % y == 0} if d <= room else set()
    return sorted(found)


def copied(job):
    """Three blocks of one pool pass Reveal. Then the memory of signer 1 is copied once, and both copies get the request of step 7 for each block. No other signer scores, and no call follows.
    Controls: with "none" there is no copy and proofs of two attempts stand in, and with "fresh" the copy reads other field masks."""
    seed, how = job
    lead, K, A, asked = ready(seed, (((EAGER_CAP, EAGER_CAP),) + ((1, 0),) * 4) * 3), EAGER_CAP, turn(0), {}
    lead.approve(b"", b"m")
    mu = ml.message_hash(dealt()[1]["pk"], b"", b"m")
    for b in (0, 5, 10):
        lead.commit(b)
        sent = lead.got[b]["commits"]
        digests, total = [sent[i][0] for i in A], ml.pack(sum(unpack(sent[i][1], 10) for i in A) % 1024, 10)
        got = {i: lead.who[i].reveal(block=b, digests=digests, total=total if i in A else H("sum", lead.pid, b, total)) for i in ALL}
        ct = H("content", lead.tr, b, mu, digests, H("sum", lead.pid, b, total))
        for i in A:
            for j in set(ALL) - set(A):
                got[i] = xor(got[i], H("cover", ct, j, i, got[j][i], size=48))
        asked[b] = ct, [got[i] for i in A], ((unpack(total, 10) - sum(lead.pad(b, i, got[i])[1] for i in A)) % 1024).reshape(-1, N2)
    two = [lead.who[1]] + ([] if how == "none" else [copy.deepcopy(lead.who[1], {id(lead.net): lead.net})])
    two[-1].view.__class__ = Fresh if how == "fresh" else View
    out = dict(tried=0, pairs=0, gaps=0, parts=0, among=0, errors=[], rows=[])
    for b, (ct, strings, cells) in asked.items():
        said, picks, x = [y.score(block=b, strings=strings) for y in two], [steer(mu, c) for c in cells], two[0].last
        for k in range(K):
            k2 = (k + 1) % K if how == "none" else k
            p, q, o = said[0][2][k], said[-1][2][k2], (said[0][0][k], said[-1][0][k2])
            if not (isinstance(p, dict) and isinstance(q, dict)):
                continue
            out["tried"] += 1
            if o[0] == o[1]:
                continue
            gaps = gap_from([int(p["v"][at(y)] - q["v"][at(y)]) for y in ("gap", "gap_root", "gap_second", "gap_rest")])
            norm, part = first_values(weights(lead, b, ct, k, 1, picks[k][2], o[0], p), weights(lead, b, ct, k2, 1, picks[k2][2], o[1], q))
            column, c = matrix(lead.tr, b, k, 1)[:, 256], picks[k][3]
            sizes = last_weight(gaps[0], norm, part) if len(gaps) == 1 and not how else []
            out["pairs"] += 1
            out["gaps"] += gaps == [x["entries"][k][at("gap")]]
            out["parts"] += (norm, part) == true_parts(lead, x, b, k, 1)
            out["among"] += abs(np.append(x["kc"][k], x["entries"][k][at("pad")]) @ column) in sizes
            out["errors"] += [guess(part, gaps[0]) - x["n"][k]] if len(gaps) == 1 else []
            if sizes:
                u = sp.spin(column[:256], np.concatenate([c[:1], -c[:0:-1]]))
                out["rows"].append((np.append(u[0], u[1:128] - u[:128:-1]).astype(float), float(column[256]), abs(fft(c)[:128])**2, np.array(sizes, float)))
    forget()
    return out


def fit(rows):
    """kappa from rows (linear form, weight of the pad, spectrum of the challenge, candidates), by steps of Gauss and Newton on the three quarters that fit best."""
    form, last, power = (np.array([r[j] for r in rows]) for j in range(3))
    roots = np.cos(np.pi * np.outer(2 * np.arange(128) + 1, np.arange(128)) / 256) * np.append(1, np.full(127, 2))
    kappa = np.append(BI / 8.5, np.zeros(127))
    for _ in range(60):
        value = roots @ kappa
        pad = np.floor(np.sqrt(np.maximum(BI**2 - power @ value**2 / 128, 1)))
        now = form @ kappa + last * pad
        miss = np.array([np.sign(y) * r[3][np.argmin(abs(r[3] - abs(y)))] for r, y in zip(rows, now)]) - now
        keep = abs(miss) <= np.quantile(abs(miss), 0.75)
        kappa += np.linalg.lstsq((form - (last / pad)[:, None] * (power * value / 128 @ roots))[keep], miss[keep], rcond=None)[0]
    return np.rint(kappa)


def late_store(seed):
    """Signers 1 and 2 cheat. Signer 1 moves nine attempts into the window by false scores, and the coordinator calls them. Later the store of signer 4 leaks, and the move reads only its seeds.
    Gives the calls, those that all answered, those that opened then, and the responses and the lists of entries of signer 3 that open from two stores and from three."""
    lead = ready(seed, ((16, 16),), corrupt=(1, 2))
    lead.score(0)
    x, liar, out = lead.got[0], lead.who[1], np.zeros(7, int)
    for k in [k for k in range(16) if all((i, k) in x["proofs"] for i in turn(0)) and not lead.inside(0, k, x["scores"][k])][:ANSWER_CAP + 1]:
        liar.lie = int(LOW + 100 - lead.coins[0, k] - sum(x["scores"][k])) % 2**13
        liar.last["o"][k], liar.last["n"][k] = (liar.last["o"][k] + liar.lie) % 2**13, liar.last["n"][k] + liar.lie
        x["scores"][k][0] = liar.last["o"][k]
        x["proofs"][1, k].update(liar.proof(0, k, liar.last, "eager") or {})
        call = lead.call(0, k)[0]
        out[:3] += 1, "vw" in call, call["opened"]
        for n, stores in enumerate(((1, 2), (1, 2, 4)) if "vw" in call else ()):
            held = {g: r for i in stores for g, r in lead.stores[i]["store"]["roots"].items()}
            sigma = lambda g: (H("sigma", lead.kid, g, held.get(g, bytes(32)), size=32), g)
            view = View({U: sigma(tuple(p for p in ALL if p not in U)) for U in combinations(ALL, F)}, {}, 0, True).under(k)
            z = unpack(call["sent"][3][1], 23) + sum(vec("mask", sigma((l, 3)), call["vw"]) for l in (1, 2)) - lead.lock(call["vw"], 3, int(sp.lock_key(view, 3, call["vw"])))
            w, truth = x["proofs"][3, k]["v"] + sp.CENTRE - view.mask(0, 3, (lead.pid, 0, x["ct"], k)), lead.who[3]
            out[3 + 2 * n:5 + 2 * n] += (z % Q == truth.plain[0, k]).all(), list(w) == list(truth.last["entries"][k])
    forget()
    return out


if __name__ == "__main__":
    dealt()
    with Pool(3) as pool:
        for title, drop, want in (("with no k in the label late", ["k in late"], True), ("control, under all rules", [], False)):
            full, found = np.sum(pool.map(late_label, [(n, drop) for n in range(6)]), axis=0)
            check("1. four proofs of a block, %s: each score comes out at %d of %d provers" % (title, found, full), full > 9 and found == full * want)
        both = ["lazy only", "eager values go"]
        for title, drop, fresh in (("where Prove takes an eager attempt from a lazy state that keeps its values", both, False), ("control, under all rules", [], False), ("control, the same under other field masks", both, True)):
            works = drop and not fresh
            asked, out = zip(*pool.map(both_kinds, [(100 + n, drop, fresh) for n in range(24 if works else 6)]))
            asked, out = sum(asked), sum(out, [])
            exact, off = sum(x[0] for x in out), rms([x[1] - x[2] for x in out]) if works else None
            more = "; the score of the released attempt is off by %.1f units in the root mean square, where scores spread by %.0f" % (off, np.std([x[2] for x in out])) if works else ""
            check("2. a second proof after a release, %s: %d of %d requests get it, norm and product exact in %d%s" % (title, len(out), asked, exact, more),
                  exact == len(out) > 30 and off < 5 if works else exact == 0 and asked > 0 and len(out) == asked * fresh)
        kappa, total, rows = split(dealt()[0], turn(0), 1)["kappa"].astype(float), dict(tried=0, pairs=0, gaps=0, parts=0, among=0, errors=[]), []
        for n, out in enumerate(pool.imap(copied, [(200 + n, None) for n in range(30)]), 1):
            rows += out.pop("rows")
            total = {x: total[x] + out[x] for x in total}
            if n % 5 == 0 and n >= 10:
                print("     %d copies, %d blocks, %d eager attempts, %d pairs with candidates: %d of 128 coefficients of kappa" % (n, 3 * n, total["tried"], len(rows), (fit(rows) == kappa).sum()), flush=True)
        off, count = rms(total["errors"]), [len(r[3]) for r in rows]
        check("3. a signer copied after Reveal: scores differ in %d of %d eager attempts; gap exact in %d, norm and product in %d; the score is off by %.1f units in the root mean square" % (total["pairs"], total["tried"], total["gaps"], total["parts"], off),
              total["gaps"] == total["parts"] == total["pairs"] and 0.3 < total["pairs"] / total["tried"] < 0.37 and off < 5)
        check("   %d pairs give candidates for the size of one form in kappa and the pad, %.1f in the mean and the true one among them in %d, and kappa comes out whole" % (len(rows), np.mean(count), total["among"]),
              total["among"] == len(rows) and (fit(rows) == kappa).all())
        print("     a copied block gives %.1f pairs, of which %.1f lie in the window in the mean, by its chance of %.3f" % (total["pairs"] / (3 * n), total["pairs"] / (3 * n) * CHANCE, CHANCE))
        none, fresh = pool.map(copied, [(400, "none"), (401, "fresh")])
        check("   controls: with no copy, on proofs of two attempts, the gap is exact in %d of %d pairs; with other field masks at the copy, norm and product are exact in %d of %d" % (none["gaps"], none["pairs"], fresh["parts"], fresh["pairs"]),
              none["gaps"] == fresh["parts"] == 0 < fresh["pairs"] == fresh["gaps"])
        out = np.sum(pool.map(late_store, range(500, 503)), axis=0)
        check("4. false scores in three blocks: all answer %d of %d calls, and %d open; a third store opens %d honest responses and %d lists of entries; control, two stores open %d and %d" % tuple(out[[1, 0, 2, 5, 6, 3, 4]]),
              list(out) == [27, 24, 0, 0, 0, 24, 24])
    sys.exit(1 if bad else 0)
