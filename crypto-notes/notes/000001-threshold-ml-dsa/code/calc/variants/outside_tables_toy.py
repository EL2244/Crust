"""Frazil for outside signers (proofs/outside-tables.md): a one-process toy at full size, under a stock verifier.

Run:  python3 outside_tables_toy.py   (about two minutes)

Batches and key generation are ideal: tables, scaled pieces, kits and the coin are computed on values as in moulin_tables_toy.py, makers get
additive shares in the two rings, floats stand for exact Gaussians, and outputs are dealt as points of degree h. The layer is that of
outside_serac_toy.py on the prime of Frazil. Enrolment, digits and rows of makers with their pads, bundles, commitments, the verdict, Take,
the coin from seeds, screens, factors, tokens, wraps, marks, steps 1 to 6, showings and listing again are real. Names are formed with no test
on salts, and a short bundle is filled with zeros. One list stands for one approval, and List tests that items are distinct and free.
All signers run the honest steps on one view, and the coordinator reads their sums. Each attack of Table 4 here runs with its rule dropped and
kept. A move reads messages and the values of corrupt helpers. Hidden values serve to judge, and to pick a list by its true verdict.
"""
import sys
from math import comb
from pathlib import Path

import _moulin_tables as MT

text = (Path(__file__).resolve().parent / "outside_serac_toy.py").read_text().split("E2, E4 =")[0].split("\n")
text = [x for x in text if not x.startswith(("SC = ", "exec(", "D_, TABLES"))]
exec("\n".join(text).replace('SC["P"], SC["star"], np.random.default_rng(17)', "60392640 * Q + 1, None, np.random.default_rng(19)"))
Layer, PICKS, one = World, {}, lambda v: v[None]
split = lambda total, count, m: (lambda a: np.concatenate([a, one((total - a.sum(0)) % m)]))(rng.integers(0, m, (count - 1, len(total))))
mulk = lambda a, b: circ("2", a.reshape(-1, 52), b).reshape(a.shape)
def invk(a):
    r, e = np.eye(52, dtype=np.int64)[0], 2 ** 260 - 2
    while e: r, a, e = (mulk(r, a) if e & 1 else r), mulk(a, a), e >> 1
    return r
over = lambda v, c: centre(intt(ntt(v.reshape(5, 256) % Q) * inverse(ntt(c % Q)) % Q)).ravel()
def pick(key, mu, w14, seed):
    at = hashed(key.pk, mu, w14, seed)
    if at not in PICKS: PICKS[at] = key.pick(mu, w14, seed)
    return PICKS[at]


class World(Layer):
    ENROL = dict(s1=("q", (1280,), 0), Gam=("P", (128,), 0), lam=("P", (4,), 0), lam2=("2", (52,), 0), lamGam=("P", (128, 4), 1))
    def __init__(w, M, h, T, T1, T2, r, key, off=""):
        w.M, w.h, w.T, w.key, w.off, w.kap, w.C = M, h, T, key, off, M - 2 * h, CONSTS.setdefault((M, h, T1, T2, r), None) or MT.Consts(3, h, T1, T2, comb(M, h), r=r)
        CONSTS[M, h, T1, T2, r] = w.C
        w.kid, w.S, w.H = rng.bytes(64), tuple(range(T)), range(1, M + 1); names = [("a", a) for a in w.H] + [("j", j) for j in range(T)]
        w.lk = {(u, v): hashed("F", rng.bytes(32), "layer", w.kid, n=32) for u in names for v in names if u < v}
        w.hb = w.sb = w.gb = 0; w.kept, w.items, w.n = {}, {}, dict.fromkeys("att kit rounds rel bad twice again".split(), 0)
        w.lock, w.gam = dict(lam=fresh("P", 4), lam2=fresh("2", 52)), w.C.g * key.gam % P
        w.pt = {x: w.share(kd, np.array([v] * n)) for x, kd, v, n in (("s1", "q", key.s[:1280] % Q, 1), ("Gam", "P", w.gam, 1), ("lam", "P", w.lock["lam"], w.kap), ("lam2", "2", w.lock["lam2"], w.kap))}
        w.en = w.enrol(w.S); w.enrolled = w.hb; w.hb = 0; w.restart()
    def enrol(w, S):
        if len(set(S)) != w.T or len(S) != w.T: raise Refused
        p, A = {x: {a: v[a][:1] for a in w.H} for x, v in w.pt.items()}, w.sets(S)
        p["lamGam"] = {a: one(mp(p["lam"][a], p["Gam"][a][0][:, None])) for a in w.H}
        return {x: w.hand(kd, p[x], A[i], ("enrol", hashed(S), x), S)[0] for x, (kd, _, i) in w.ENROL.items()}
    def keepers(w, name): return w.rule(w.h + 1, name[2])
    def token(w, a, j, X, al): return w.rs(a, j, "P" if X == "P" else "2", (6 if X == "P" else 52,), ("hand", al[0], al[1:] if w.off != "token" else 0, "token", X))
    def cm(w, use, name, a, *x): return hashed("G", use, w.kid, name, a if w.off != "keeper" else 0, *x, n=64 if use == "commit" else 32)
    def V(w, al, a, kp, k1): return w.G("q", (1280,), "V", al, a, kp, *[k1] * (w.off != "third"))

    def attempt(w, n):
        C, K = w.C, w.key; R2 = w.rule(C.T2, n[2]); R1, kp = R2[:C.T1], w.keepers(n); x = C.nonce(rng)
        r = rng.integers(0, 2 ** C.n, (C.pieces, 256)); e = (K.u(x) - r.sum(0)) % 2 ** C.n; half = 2 ** (C.n - 1)
        u = (MT.scaled(r, 2 ** C.n, P, half + 0 * r).sum(0) + MT.scaled(e, 2 ** C.n, P, half + 0 * e)) % P
        y = dict(zip(R1, np.rint(Q * split(C.k1 * x[:1280], C.T1, 2 ** C.n) / 2 ** C.n + rng.normal(0, C.V1 ** .5, (C.T1, 1280))).astype(np.int64) % Q))
        yp = dict(zip(R2, np.rint(Q * split(C.k2 * x[1280:], C.T2, 2 ** C.n2) / 2 ** C.n2 + rng.normal(0, C.V2 ** .5, (C.T2, 1536))).astype(np.int64) % Q))
        d = {a: (yp[a] + (K.A.times(y[a]) if a in y else 0) + w.pad("a", a, R2, "q", (1536,), *n, "w")) % Q for a in R2}
        J = sum((v << C.r) // Q for v in d.values()) % 2 ** C.r
        tk = {a: [plus("P" if X == "P" else "2", [w.token(a, j, X, n) for j in w.S]) for X in "P10"] for a in kp}
        rows = sum(y[a] + w.pad("a", a, R1, "q", (1280,), *n, "y") - (sum(w.rs(a, j, "q", (1280,), ("hand", *n, "y")) for j in w.S) + w.V(n, a, *tk[a][:2]) if a in kp else 0) for a in R1) % Q
        pt, (A1, A2), sh = w.share("P", bundles(u, w.kap)), w.sets(n, w.kap), (2, w.h + 1, 52)
        known = sum(w.pad("a", a, [a, b], "q", (1536,), *n, "w") for a in R2 if a > w.h for b in R2 if b <= w.h)      # pads of honest makers with corrupt ones
        w.items[n] = dict(u=u, y=y, w=MT.rd((Q * (2 * J + C.T2) + 2 ** C.r >> C.r + 1) % Q), y0=rows, tk=tk, yp=sum(v for a, v in yp.items() if a > w.h), om=sum(v for a, v in d.items() if a > w.h) - known, done=0,
                          u0=flat(w.hand("P", pt, A1, w.lab(n, "u")), 256), lu0=flat(w.hand("P", {i: mp(w.pt["lam"][i][:, None], pt[i][:, :, None]) for i in A2}, A2, w.lab(n, "lam u")), 256),
                          wr=plus("2", [w.G("2", sh, "wrap", n, a, tk[a][0]) ^ plus("2", [w.rs(a, j, "2", sh, ("hand", *n, "wrap")) for j in w.S]) for a in kp]))
        w.hb += C.T2 * 1536 * C.r + C.T1 * 1280 * 23 + (w.h + 1) * (512 + 520 * (w.h + 1))
        w.items[n]["cm"] = {a: w.cm("show", n, a, 0, tk[a][2]) + w.cm("show", n, a, 1, tk[a][1]) for a in kp}
        return w.items[n]["cm"]
    def kits(w, n):
        C, r, bits = w.C, [], []
        for _ in range(w.kap):
            m = rng.integers(0, P, C.pieces); rho, o, (lo, hi) = int(MT.scaled(m, P, 2 ** 22, rng.integers(0, P, m.shape)).sum()), int(rng.integers(2 ** 22)), C.coin(rng)
            r.append((sum(map(int, m)) + (P * ((o - lo - rho) % 2 ** 22) + 2 ** 21 >> 22)) % P); bits.append(C.bits_of(o, hi))
        (A1, A2), rp, bp, l2 = w.sets(n, w.kap), w.share("P", np.array(r)[:, None]), w.share("2", np.array(bits)), w.pt["lam2"]
        if w.off != "factor" or not hasattr(w, "fP"): w.fP = w.share("P", fresh("P", (w.kap, w.h + 1, 2, 4)))
        f = w.share("2", fresh("2", (w.kap, 2, w.h + 1, 52)))
        if w.off == "both": f = {a: v[:, [0, 0]] for a, v in f.items()}
        aP, a2 = (w.share(X, fresh(X, (w.kap, *SHAPE[X]))) if w.off != "screen" else {i: np.zeros((w.kap, *SHAPE[X]), np.int64) for i in w.H} for X in "P2")
        it = dict(bits=bits, r0=w.hand("P", rp, A1, w.lab(n, "r")), aP=w.hand("P", aP, A1, w.lab(n, "a")), a2=w.hand("2", a2, A1, w.lab(n, "a")), fP=w.hand("P", w.fP, A1, w.lab(n, "f")), f2=w.hand("2", f, A1, w.lab(n, "f")),
                  lr0=w.hand("P", {i: mp(w.pt["lam"][i], rp[i]) for i in A2}, A2, w.lab(n, "lam r")), lb0=w.hand("2", {i: MUL[l2[i][:, None, :], bp[i][:, :, None]] for i in A2}, A2, w.lab(n, "bits")),
                  faP=w.hand("P", {i: np.array([circ("P", x, a) for x, a in zip(w.fP[i], aP[i])]) for i in A2}, A2, w.lab(n, "f a")),
                  fa2=w.hand("2", {i: np.array([[mulk(x[0], a), mulk(x[1], a ^ l)] for x, a, l in zip(f[i], a2[i], l2[i])]) for i in A2}, A2, w.lab(n, "f a")))
        for s in range(w.kap): w.items[(*n, s)] = {x: v[s] for x, v in it.items()}
    def batch(w, atts=0, kits=0, coins=0, told=None, own=None):
        """Request, the program, the hand-off and Take. kits counts bundles. own changes commitments of a corrupt keeper before its MACs, and told what the coordinator hands on."""
        rid = hashed(w.kid, w.S, atts, kits, coins, *[rng.bytes(64) for _ in range(w.M + w.T)]); cms = {}
        for j in w.S: w.live[j].add(rid)
        for n in ((rid, "att", i) for i in range(atts)): cms[n] = w.attempt(n)
        for i in range(kits): w.kits((rid, "kit", i)); cms.update({(rid, "kit", i, s): {} for s in range(w.kap)})
        for n in ((rid, "coin", i) for i in range(coins)):
            w.items[n] = {a: plus("b", [w.rs(a, j, "b", (32,), ("hand", *n, "seed")) for j in w.S]) for a in w.keepers(n)}; cms[n] = {a: w.cm("commit", n, a, s) for a, s in w.items[n].items()}; w.hb += 512 * (w.h + 1)
        if own: own(cms)
        tags = w.verdicts(rid, (), list(cms.values())); w.hb += w.M * (512 + 256 * w.T); w.sb += 512; w.gb += 512 * (w.M + w.T) + 256 + 512 * sum(map(len, cms.values())) + atts * 14 * 1536
        w.log = (rid, told(cms) if told else cms, tags)
        for j in w.S: w.take(j, *w.log)
        return list(cms)
    def take(w, j, rid, cms, tags):
        if rid not in w.live[j] and w.off != "live": raise Refused
        w.live[j].discard(rid)
        if not same(tags[j], w.verdicts(rid, (), list(cms.values()))[j]): raise Refused
        for n, c in cms.items(): w.st[j][n] = "free"; w.rec[j][n] = dict(cm=c, w=w.items[n]["w"] if n[1] == "att" else None)

    def close(w, j, lid):
        r = w.rec[j][lid]; r["open"] = False
        for x in r["pos"]:
            for n in x["items"]:
                if w.st[j][n] != "spent": w.st[j][n] = "free" if w.off == "close" and w.st[j][n] == "listed" else "spent"
    def need(w, j, lid, ok):
        if not w.rec[j][lid].get("open"): raise Refused
        if not ok: w.close(j, lid); raise Refused
    def step1(w, j, lid, msg, pos):
        items = [lid] + [n for x in pos for n in x]
        if len(set(items)) != len(items) or any(w.st[j].get(n) != "free" for n in items): raise Refused
        for n in items: w.st[j][n] = "listed"
        w.st[j][lid] = "spent"; r = w.rec[j][lid]; mu = MT.message_representative(w.key.pk, msg)
        r.update(open=True, mu=mu, pos=[dict(items=x, step=0, shown=None) for x in pos], sd=None, d1=hashed("list", w.kid, w.S, mu, lid, *r["cm"].values(), *[hashed(a, w.rec[j][a]["w"]) for a, _ in pos], *[k for _, k in pos]))
        return np.array([w.rs(a, j, "b", (32,), ("hand", *lid, "seed")) for a in w.keepers(lid)]) ^ w.pad("j", j, w.S, "b", (w.h + 1, 32), r["d1"], "list")
    def fix(w, j, lid, sd):
        r = w.rec[j][lid]; w.need(j, lid, r["sd"] is None and list(sd) == list(r["cm"]) and (w.off == "commit" or all(w.cm("commit", lid, a, sd[a]) == c for a, c in r["cm"].items()))); r["sd"] = sd
    def shift(w, sd, d1, i): return hashed("H+", *sd.values(), d1, i)
    def step2(w, j, lid, i, late=None):
        r = w.rec[j][lid]; w.need(j, lid, 0 <= i < len(r["pos"])); x = r["pos"][i]; (al, kit) = x["items"]
        w.need(j, lid, r["sd"] is not None and x["step"] == 0 and (i == 0 or r["pos"][i - 1]["step"] > 0))
        p = pick(w.key, r["mu"], late if w.off == "late" and late is not None else w.rec[j][al]["w"], w.shift(r["sd"], r["d1"], i)); w.need(j, lid, p is not None)
        w.st[j][kit] = "masked"; x.update(step=2, p=p, tag=hashed(p[2], p[0]))      # the hash and the public part of the response, which fixes the offset
        return (w.number(p[3], p[4] % P, w.all_mine(j, "P", 256, (), w.sets(al, w.kap)[0], w.lab(al, "u"), w.kap), w.own(j, "Gam"), w.part(j, kit, "P", (1,), 0, "r")) + w.pad("j", j, w.S, "P", (1,), r["d1"], "mask", i, x["tag"])) % P
    def forms(w, p, D, lu, lg, lr, lam, lam2, lb, aP, a2): return [(w.number(p[3], p[4] % P, lu, lg, lr) - mp(D, lam) - aP) % P, lam2 ^ lb[w.C.first(D)] ^ a2]
    def step3(w, j, lid, i, D):
        r = w.rec[j][lid]; x = r["pos"][i]; (al, kit) = x["items"]; w.need(j, lid, x["step"] == 2 and 0 <= D < P); x.update(step=3, vw=hashed(r["d1"], i, x["tag"], D))
        f = w.forms(x["p"], D, w.all_mine(j, "P", 256, (4,), w.sets(al, w.kap)[1], w.lab(al, "lam u"), w.kap), w.own(j, "lamGam"), w.part(j, kit, "P", (4,), 1, "lam r"), w.own(j, "lam"), w.own(j, "lam2"),
                    w.part(j, kit, "2", (w.C.G, 52), 1, "bits"), w.part(j, kit, "P", (4,), 0, "a"), w.part(j, kit, "2", (52,), 0, "a"))
        return [plus(X, [v, w.pad("j", j, w.S, X, SHAPE[X], x["vw"], "open")]) for X, v in zip("P2", f)]
    def step4(w, j, lid, i, e):
        r = w.rec[j][lid]; x = r["pos"][i]; (al, kit), n = x["items"], w.h + 1; kp = w.keepers(al)
        w.need(j, lid, x["step"] == 3 and (i == 0 or r["pos"][i - 1]["shown"] == 0 or w.off in ("order", "final")))
        w.st[j][al] = w.st[j][kit] = "spent"; x["step"] = 4; vw = hashed(x["vw"], *e)
        return [plus("P", [np.array([w.token(a, j, "P", al) for a in kp]), circ("P", w.part(j, kit, "P", (n, 2, 4), 0, "f"), e[0]), w.part(j, kit, "P", (n, 6), 1, "f a"), w.pad("j", j, w.S, "P", (n, 6), vw, "answer")]),
                plus("2", [np.array([[w.token(a, j, X, al) for a in kp] for X in "10"]), mulk(w.part(j, kit, "2", (2, n, 52), 0, "f"), e[1]), w.part(j, kit, "2", (2, n, 52), 1, "f a"), w.pad("j", j, w.S, "2", (2, n, 52), vw, "answer")]
                     + [w.rs(a, j, "2", (2, n, 52), ("hand", *al, "wrap")) for a in kp if w.off != "wrap"])]
    def step5(w, j, lid, i):
        x = w.rec[j][lid]["pos"][i]; al = x["items"][0]; w.need(j, lid, x["step"] == 4 or (x["step"] == 3 and w.off == "respond"))
        return (MT.times_q(x["p"][3], w.own(j, "s1")) + sum(w.rs(a, j, "q", (1280,), ("hand", *al, "y")) for a in w.keepers(al)) + w.pad("j", j, w.S, "q", (1280,), x["vw"], "respond")) % Q
    def step6(w, j, lid, i, b, got):
        r = w.rec[j][lid]; x = r["pos"][i]; al = x["items"][0]
        w.need(j, lid, x["step"] == 4 and x["shown"] is None and len(got) == len(w.keepers(al)) and (w.off == "show" or all(w.cm("show", al, a, b, v) == w.rec[j][al]["cm"][a][32 * b:32 * b + 32] for a, v in zip(w.keepers(al), got))))
        x["shown"] = b
        if b:
            for y in r["pos"][i + 1:]:
                for n in y["items"]:
                    if w.st[j][n] == "listed" or (w.off == "kit" and w.st[j][n] == "masked") or (w.off == "final" and n[1] == "att"): w.st[j][n] = "free"
            held = {n: s for n, s in w.st[j].items() if s == "free"}; w.close(j, lid); w.st[j].update(held)

    # the coordinator
    def all(w, f):
        got = []
        for j in w.S:
            try: got.append(f(j))
            except Refused: pass
        if len(got) < w.T: raise Refused
        return got
    def free(w, kind): return [n for n, s in w.st[0].items() if s == "free" and n[1] == kind]
    def stock(w, n, size=4):
        lack = [max(size, n) * (len(w.free("att")) < n), -(-max(size, n) // w.kap) * (len(w.free("kit")) < n), size * (not w.free("coin"))]
        if any(lack): expand.cache_clear(); w.batch(*lack)
        return w.free("coin")[0], list(zip(w.free("att")[:n], w.free("kit")[:n]))
    def seeds(w, lid, msg, pos): w.sb += 256 * (w.h + 1); w.gb += 256 * (w.h + 1) + 1120 * len(pos); return dict(zip(w.keepers(lid), plus("b", w.all(lambda j: w.step1(j, lid, msg, pos)))))
    def start(w, msg, n):
        lid, pos = w.stock(n); sd = w.seeds(lid, msg, pos); w.all(lambda j: w.fix(j, lid, sd)); return lid
    def at(w, lid, i): return w.rec[0][lid]["pos"][i]
    def mask(w, lid, i, late=None):
        got = w.all(lambda j: w.step2(j, lid, i, late)); x = w.at(lid, i); A = w.items[x["items"][0]]; w.sb += 49; w.n["kit"] += 1; w.n["again"] += "seen" in A; A["seen"] = 1
        return int((sum(got) + w.number(x["p"][3], x["p"][4] % P, w.items[x["items"][0]]["u0"], w.en["Gam"], w.items[x["items"][1]]["r0"]))[0] % P)
    def open(w, lid, i, D):
        got = w.all(lambda j: w.step3(j, lid, i, D)); x, en = w.at(lid, i), w.en; (A, it) = (w.items[n] for n in x["items"]); w.sb += 456; w.gb += 49
        f = w.forms(x["p"], D, A["lu0"], en["lamGam"], it["lr0"], en["lam"], en["lam2"], it["lb0"], it["aP"], it["a2"])
        return [plus(X, [f[k]] + [g[k] for g in got]) for k, X in enumerate("P2")]
    def answer(w, lid, i, e):
        """The sums for the tokens, and the verdict that the commitments tell, or None."""
        got = w.all(lambda j: w.step4(j, lid, i, e)); al, kit = w.at(lid, i)["items"]; A, it, kp = w.items[al], w.items[kit], w.keepers(al); w.sb += (w.h + 1) * (294 + 520); w.gb += 456; w.n["att"] += 1; A["done"] += 1; w.n["twice"] += A["done"] > 1
        sP = plus("P", [circ("P", it["fP"], e[0]), it["faP"]] + [g[0] for g in got]); s2 = plus("2", [mulk(it["f2"], e[1]), it["fa2"]] + [g[1] for g in got])
        if w.off != "wrap": s2 = s2 ^ A["wr"] ^ plus("2", [w.G("2", s2.shape, "wrap", al, a, A["tk"][a][0] if a <= w.h else sP[k]) for k, a in enumerate(kp)])
        return sP, s2, next((b for b in (1, 0) if all(w.cm("show", al, a, b, s2[1 - b][k]) == A["cm"][a][32 * b:32 * b + 32] for k, a in enumerate(kp))), None)
    def show(w, lid, i, b, got): w.gb += 260 * (w.h + 1); w.all(lambda j: w.step6(j, lid, i, b, got))
    def respond(w, lid, i): x = w.at(lid, i); w.sb += 23 * 1280; return (sum(w.all(lambda j: w.step5(j, lid, i))) + MT.times_q(x["p"][3], w.en["s1"])) % Q
    def unlock(w, lid, i, sP, k1): al = w.at(lid, i)["items"][0]; return (w.respond(lid, i) + w.items[al]["y0"] + sum(w.V(al, a, sP[k], k1[k]) for k, a in enumerate(w.keepers(al)))) % Q
    def true(w, lid, i, z): x = w.at(lid, i); return same(z, (sum(w.items[x["items"][0]]["y"].values()) + MT.times(x["p"][3], w.key.s[:1280])) % Q)
    def release(w, lid, i, msg, s):
        """The signature, and the values that the simulator forms: the honest response, and the second part from the honest sum of the commitment."""
        x, K = w.at(lid, i), w.key; A, (pub, w1, ct, c, _) = w.items[x["items"][0]], x["p"]; z = w.unlock(lid, i, s[0], s[1][0]); Z = (z - sum(v for a, v in A["y"].items() if a <= w.h)) % Q; nu = MT.times(c, K.s)
        w.n["rel"] += 1; w.n["bad"] += int(((Z - sum(v for a, v in A["y"].items() if a > w.h) - nu[:1280]) % Q).any()) + int(((A["om"] - K.A.times(Z) + MT.times_q(c, K.t) - A["yp"] - nu[1280:]) % Q).any())
        return K.finish(msg, z + pub, w1, ct, c)
    def drop(w, lid):
        for j in w.S:
            if w.rec[j][lid].get("open"): w.close(j, lid)
    def sign(w, msg, step, length=6):
        while True:
            lid = w.start(msg, length); w.n["rounds"] += 1
            for i in range(length):
                if i % step == 0: D = [w.mask(lid, k) for k in range(i, i + step)]; e = [w.open(lid, k, v) for k, v in enumerate(D, i)]; w.n["rounds"] += 2
                s = w.answer(lid, i, e[i % step]); w.n["rounds"] += 1
                if s[2]: break
                w.show(lid, i, 0, s[1][1])
            if not s[2]: w.drop(lid); continue
            sig = w.release(lid, i, msg, s); w.n["rounds"] += 1; w.show(lid, i, 1, s[1][0]); assert sig is not False
            if sig: return


CONSTS, KEY = {}, MT.Key(rng)
def run(count, step, *par):
    w = World(*par, MT.Key(rng))
    for i in range(count): w.sign(b"m%d" % i, step)
    n = {x: v / count for x, v in w.n.items()}
    print("%d helpers, %d corrupt, %d signers, %d position(s) a step: %d verify; attempts %.2f, kits %.2f, rounds %.2f | kB a signature, with the stock that is unused at the end: commitment and hand-off %.1f (mean over helpers), signer %.1f sent, %.1f received; enrolment %.1f | %d releases, %d values off the simulator's, %d attempts answered twice, %d masked under a second coin"
          % (w.M, w.h, w.T, step, count, n["att"], n["kit"], n["rounds"], w.hb / w.M / 8e3 / count, w.sb / 8e3 / count, w.gb / 8e3 / count, w.enrolled / w.M / 8e3, w.n["rel"], w.n["bad"], w.n["twice"], w.n["again"]), flush=True)
    return w.n["bad"] == w.n["twice"] == 0
small = lambda off: World(3, 1, 3, 2, 3, 11, KEY, off)
steered = lambda p: p is not None and p[2][0] % 64 == 0
def ask(w, lid, i, lie=0, late=None): D = w.mask(lid, i, late); return w.answer(lid, i, w.open(lid, i, (D - lie) % P))
def one_of(w, want=None, keeper=None):
    """A list of one position that is masked, with this true verdict and this helper among its keepers."""
    while True:
        lid = w.start(b"x", 1); al, kit = w.at(lid, 0)["items"]; D = w.mask(lid, 0)
        if (want is None or w.items[kit]["bits"][w.C.first(D)] == want) and (keeper is None or keeper in w.keepers(al)): return lid, D, w.keepers(al)
        w.drop(lid)
def steer(off, how, runs):
    """Releases under a challenge whose first six bits the adversary has set to zero, the runs, and the attempts that they spend."""
    w, won, tries, mu = small(off), 0, 0, MT.message_representative(KEY.pk, b"x")
    while won < runs and tries < 4 * runs:
        tries += 1; late = None
        try:
            if how == "mac":      # the coordinator's own seeds and commitments at Take, ground ahead
                pos = w.stock(1)[1]; mine = {}
                def told(cms):
                    for n, c in cms.items(): mine[n] = {a: rng.integers(0, 256, 32) for a in c}
                    return {n: {a: w.cm("commit", n, a, s) for a, s in x.items()} for n, x in mine.items()}
                coins = w.batch(coins=400, told=told); d1 = lambda n: hashed("list", w.kid, w.S, mu, n, *w.rec[0][n]["cm"].values(), hashed(pos[0][0], w.items[pos[0][0]]["w"]), pos[0][1])
                lid = next(n for n in coins if steered(pick(KEY, mu, w.items[pos[0][0]]["w"], w.shift(mine[n], d1(n), 0)))); w.seeds(lid, b"x", pos); sd = mine[lid]
            else:
                lid, pos = w.stock(1); sd = w.seeds(lid, b"x", pos); w14, d1 = w.items[pos[0][0]]["w"], w.rec[0][lid]["d1"]
                if how == "commit": sd = next(x for x in ({a: rng.integers(0, 256, 32) for a in sd} for _ in range(999)) if steered(pick(KEY, mu, w14, w.shift(x, d1, 0))))
                if how == "late": late = next(x for x in (rng.integers(0, 2 ** 14, 1536) for _ in range(999)) if steered(pick(KEY, mu, x, w.shift(sd, d1, 0))))
                while how == "close" and not steered(pick(KEY, mu, w14, w.shift(sd, w.rec[0][lid]["d1"], 0))):      # close, and list the same attempt under a new coin
                    w.drop(lid); lid = (w.free("coin") or w.batch(coins=16))[0]; sd = w.seeds(lid, b"x", pos)
            w.all(lambda j: w.fix(j, lid, sd)); s = ask(w, lid, 0, late=late)
            won += bool(s[2]) and steered(w.at(lid, 0)["p"]) and w.true(lid, 0, w.unlock(lid, 0, s[0], s[1][0])); w.drop(lid)
        except (Refused, StopIteration): [w.drop(n) for n in list(w.rec[0]) if n[1] == "coin"]
    return won, tries, sum(s == "spent" for n, s in w.st[0].items() if n[1] == "att")
def again(off, how, runs):
    """One attempt responds under two challenges, which gives s1."""
    won = 0
    for _ in range(runs):
        w = small(off)
        try:
            if how == "live":      # all signers restart, and the recorded Take comes again
                w.batch(1, 2, 2); log, (lid, pos) = w.log, w.stock(1); at = 0; w.all(lambda j: w.fix(j, lid, sd)) if (sd := w.seeds(lid, b"x", pos)) else 0
                ask(w, lid, 0); al, c, z = pos[0][0], w.at(lid, 0)["p"][3], w.respond(lid, 0); w.restart(); w.all(lambda j: w.take(j, *log)); kit, l2 = w.free("kit")[1], w.free("coin")[1]
            else:      # the second position responds, the first one passes, and its showing frees the second
                while True:
                    lid = w.start(b"x", 2); D = [w.mask(lid, i) for i in (0, 1)]; e = [w.open(lid, i, D[i]) for i in (0, 1)]
                    if how == "final": w.answer(lid, 1, e[1])
                    al, c, z, s = w.at(lid, 1)["items"][0], w.at(lid, 1)["p"][3], w.respond(lid, 1), w.answer(lid, 0, e[0])
                    if s[2]: break
                    w.drop(lid)
                w.show(lid, 0, 1, s[1][0]); l2, ((_, kit),) = w.stock(1)
            sd = w.seeds(l2, b"y", [(al, kit)]); w.all(lambda j: w.fix(j, l2, sd)); ask(w, l2, 0)
            won += same(over(z - w.respond(l2, 0), c - w.at(l2, 0)["p"][3]), KEY.s[:1280])
        except Refused: pass
    return won
def two(off, how, runs):
    """Two releases on one approval: after a pass the next positions are answered too. With how = "show" a pass is shown as 0."""
    w, won = small(off), 0
    for _ in range(runs):
        lid, got = w.start(b"x", 6), 0
        try:
            for i in range(6):
                s = ask(w, lid, i); got += bool(s[2]) and w.true(lid, i, w.unlock(lid, i, s[0], s[1][0]))
                if how == "show" or not s[2]: w.show(lid, i, 0, s[1][1])
        except Refused: pass
        won += got > 1; w.drop(lid)
    return won
def verdict(off, runs):
    """A corrupt keeper reads its own tokens in K after a false D."""
    w, read = small(off), 0
    for _ in range(runs):
        lid, D, kp = one_of(w, keeper=1); D = (D - int(rng.integers(1, P // 2))) % P; s = w.answer(lid, 0, w.open(lid, 0, D)); al, kit = w.at(lid, 0)["items"]
        seen = [b for b in (0, 1) if same(s[1][1 - b][kp.index(1)], w.items[al]["tk"][1][2 - b])]; read += seen == [w.items[kit]["bits"][w.C.first(D)]]; w.drop(lid)
    return read
def refused(off, how, runs):
    """Responses of attempts that the test refuses."""
    won = 0
    for _ in range(runs):
        w = small(off); shift = 0
        if how == "both":      # a true D with e moved by d shows f d and f (key + d) to a corrupt keeper, in an order that the verdict sets
            got = []
            for d in np.eye(52, dtype=np.int64)[:2]:
                lid, D, kp = one_of(w, keeper=1); e = w.open(lid, 0, D); s = w.answer(lid, 0, [e[0], e[1] ^ d]); al = w.at(lid, 0)["items"][0]
                x = [s[1][k][kp.index(1)] ^ w.items[al]["tk"][1][1 + k] for k in (0, 1)]; got.append((mulk(x[0] ^ x[1], d), x)); w.drop(lid)
            (u, x), (v, y) = got; shift = mulk(u, invk(next((s for s in x for t in y if same(mulk(u, t), mulk(v, s))), x[0])))      # each list allows two values of the key, and they share one
        if how == "token":      # two attempts of one batch with the same keepers: a pass of the first shows the tokens of the second
            while True:
                new = w.batch(4, 2, 2); a = [ask(w, l, 0) for l, n, k in zip(new[6:], (new[0], new[3]), new[4:6]) if not w.all(lambda j, sd=w.seeds(l, b"x", [(n, k)]): w.fix(j, l, sd))[0]]
                if (a[0][2], a[1][2]) == (1, 0): break
            won += w.true(new[7], 0, w.unlock(new[7], 0, a[0][0], a[0][1][0])); continue
        lid, D, kp = one_of(w, 0); e = w.open(lid, 0, D)
        if how == "screen": e = [0 * e[0], 0 * e[1]]      # both values are told as zero
        s = w.answer(lid, 0, [e[0], e[1] ^ shift]); won += w.true(lid, 0, w.unlock(lid, 0, s[0], s[1][0]))
    return won
def factor(off, runs):
    won = 0
    for _ in range(runs):
        w, got = small(off), []
        while len(got) < 2:      # a false D with the true e, and then the true D with e moved by 1
            lid, D, kp = one_of(w, keeper=1); lie = 1 - len(got)
            if kp[0] == 1: e = w.open(lid, 0, (D - lie) % P); e[0] = (e[0] + np.array([1 - lie, 0, 0, 0])) % P; got.append((w.answer(lid, 0, e)[0][0] - w.items[w.at(lid, 0)["items"][0]]["tk"][1][0])[:4] % P)
            w.drop(lid)
        lam = m4(got[0], inv4(got[1])); lid, D, kp = one_of(w); e = w.open(lid, 0, (D - 12345) % P); e[0] = (e[0] - mp(12345, lam)) % P
        won += same(lam, w.lock["lam"]) and w.answer(lid, 0, e)[2] is not None
    return won
def kit_twice(off, runs):
    won = 0
    for _ in range(runs):
        w = small(off); T_ = lambda x: int(w.number(x["p"][3], x["p"][4] % P, w.items[x["items"][0]]["u"], w.gam, 0)[0])
        try:
            while True:
                lid = w.start(b"x", 2); D = [w.mask(lid, i) for i in (0, 1)]; s = w.answer(lid, 0, w.open(lid, 0, D[0]))
                if s[2]: break
                w.drop(lid)
            x = w.at(lid, 1); w.show(lid, 0, 1, s[1][0]); l2 = w.stock(1)[0]; sd = w.seeds(l2, b"y", [x["items"]]); w.all(lambda j: w.fix(j, l2, sd))
            won += (D[1] - w.mask(l2, 0) - T_(x) + T_(w.at(l2, 0))) % P == 0
        except Refused: pass
    return won
def copied(off, runs):
    """A corrupt keeper of the coin copies the honest commitment, and the honest seed is told twice. Lists that go on."""
    w, on = small(off), 0
    for _ in range(runs):
        pos = w.stock(1)[1]; lid, = w.batch(coins=1, own=lambda cms: [c.update({1: c[2]}) for c in cms.values()])
        sd = w.seeds(lid, b"x", pos); sd[1] = sd[2]
        try: w.all(lambda j: w.fix(j, lid, sd)); w.mask(lid, 0); on += 1
        except Refused: pass
        w.drop(lid)
    return on
def bare(part, n, k, V, table, me=4, bad=(1, 2)):
    """Seven helpers, two of them corrupt, and the makers 1 to 5 on points in GR(2^n, 5). The places of the nonce that the term of one maker shows, with no pad and with one, where the best guess is 0."""
    def gm(a, b):
        p = [0] * 9
        for i in range(5):
            for j in range(5): p[i + j] += a[i] * b[j]
        for i in range(8, 4, -1): p[i - 3] -= p[i]; p[i - 5] -= p[i]
        return [v % 2 ** n for v in p[:5]]
    pt, sub = lambda a: [a >> i & 1 for i in range(5)], lambda a, b: [(u - v) % 2 ** n for u, v in zip(a, b)]
    def inv(a):
        r, e = pt(1), 31 * 32 ** (n - 1) - 1
        while e: r, a, e = (gm(r, a) if e & 1 else r), gm(a, a), e >> 1
        return r
    def weight(a, A, at):
        r = pt(1)
        for b in A:
            if b != a: r = gm(r, gm(sub(pt(at), pt(b)), inv(sub(pt(a), pt(b)))))
        return r
    g = gm(weight(me, (1, 2, 3, 4, 5), 0), weight(0, (0, *bad), me))[0]      # the term is g k x plus what the two corrupt points give
    x, xs = table.draw(rng, part), table.xs[table.p > 0]; centres = Q * (g * k * xs % 2 ** n) / 2 ** n; out = []
    for pad in (0, 1):
        seen = (np.rint(Q * (g * k * x % 2 ** n) / 2 ** n + rng.normal(0, V ** .5, part)) + pad * rng.integers(0, Q, part)) % Q
        if part == 1536: seen = (seen * 2 ** 11 // Q + .5) * Q / 2 ** 11
        gap = (seen[:, None] - centres + Q / 2) % Q - Q / 2; out.append(int(max((xs[np.argmax(np.log(table.p[table.p > 0]) - gap ** 2 / (2 * V), 1)] == x).sum(), (x == 0).sum())))
    return out
def repeats(C, n):
    """The hand-off n times on fresh noise: places of a response that lie within a quarter step of the grid, once the differences of the rows are averaged out. The noise of corrupt makers stays in."""
    e = rng.normal(0, (C.V1 * C.T1) ** .5, (n, 1280)); z = C.d1 * C.tab[0].draw(rng, 1280) + MT.times(sample_in_ball(rng.bytes(48)), KEY.s[:1280]) + e.mean(0)
    return int((abs((z / C.d1 + .5) % 1 - .5) < .25).sum())


good = [run(60, 1, 3, 1, 3, 2, 3, 11), run(40, 2, 7, 2, 5, 3, 5, 11), run(16, 2, 13, 4, 17, 6, 9, 12)]
print("Three helpers with helper 1 corrupt, and three signers with two corrupt. Rule dropped; rule kept:")
def show(text, a, b, holds): print("  %s: %s; %s" % (text, a, b), flush=True); good.append(holds)
for how, text in (("commit", "no test of the coin's commitments"), ("mac", "commitments outside the verdict"), ("late", "the commitment told after the coin"), ("close", "closing frees listed items")):
    a, b = steer(how, how, 3), steer("", how, 3); show(text + ", releases under six chosen bits of the challenge, runs and attempts spent", a, b, a[0] == 3 and b[0] <= 1)
a, b = copied("keeper", 32), copied("", 32); show("no keeper in the commitment, a copied one, lists that go on of 32", a, b, a > 28 and b == 0)
for off, text in (("respond", "Respond before the Answer"), ("final", "Answer with no showing, and a spent attempt that is freed"), ("live", "Take on a batch that is not live")):
    a, b = again(off, off, 4), again("", off, 4); show(text + ", all of s1 in 4 runs", a, b, a == 4 and b == 0)
for off, text in (("order", "Answer with no showing of 0"), ("show", "no test of a showing")):
    a, b = two(off, off, 6), two("", off, 6); show(text + ", two or more releases on one approval in 6 lists", a, b, a >= 5 and b == 0)
a, b = verdict("wrap", 16), verdict("", 16); show("no wrap, verdicts on a false D that a corrupt keeper reads in 16 runs", a, b, a == 16 and b == 0)
for off, text, n in (("screen", "no screen", 6), ("both", "one factor for both tokens", 4), ("third", "V under one token", 4), ("token", "tokens that name no attempt", 4)):
    a, b = refused(off, off, n), refused("", off, n); show(text + ", responses that the test refuses in %d runs" % n, a, b, a == n and b == 0)
a, b = factor("factor", 4), factor("", 4); show("one factor for all kits, the key lambda and a verdict on a false D in 4 runs", a, b, a == 4 and b == 0)
a, b = kit_twice("kit", 4), kit_twice("", 4); show("a masked kit is freed, a difference of two numbers T in 4 runs", a, b, a == 4 and b == 0)
print("On values, seven helpers with helpers 1 and 2 corrupt, and the makers 1 to 5:")
C = MT.Consts(3, 2, 5, 5, 21, r=11)      # the narrow part does not read T1, so its row holds for R1 = 1 to 3
a, b = bare(1280, C.n, C.k1, C.V1, C.tab[0]); show("no pad on the row of maker 4, which is no keeper, places of the wide part read of 1,280", a, b, a > 3 * b)
a, b = bare(1536, C.n2, C.k2, C.V2, C.tab[1]); show("no pad on the digits of maker 4, outside R1, places of the narrow part read of 1,536", a, b, a > 3 * b)
a, b = repeats(C, 256), repeats(C, 1); show("the hand-off 256 times, places of a response near the grid of 1,280", a, b, a > 1100 and b < 720)
for bad in ((1, 2), (3, 4)): print("  the weight sets what shows: with no pad, maker 5 beside helpers %d and %d shows %d of 1,280 and %d of 1,536" % (*bad, bare(1280, C.n, C.k1, C.V1, C.tab[0], 5, bad)[0], bare(1536, C.n2, C.k2, C.V2, C.tab[1], 5, bad)[0]))
print("the runs hold and each dropped rule shows:", all(good))
sys.exit(0 if all(good) else 1)
