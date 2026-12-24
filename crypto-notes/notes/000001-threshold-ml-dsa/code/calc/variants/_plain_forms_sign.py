"""A holder of plain_forms_inputs.py: the steps after the message (short masks, as in Table F, and wide masks)."""
from _plain_forms_twins import *


class Holder(Twins):
    def approve(s, kid, msg): s.approved.add((kid, msg))
    def layer(s, l): return H("layer", s.pairs[l], s.kid)

    def at(s, name, stage, rule=None):
        """The attempt, at this step. A message out of turn closes it."""
        at = s.atts.get(name)
        base(at, "B2")
        if at["stage"] != stage and not s.corrupt and (rule is None or s.keeps(rule)):
            s.close(name)
            raise Refused(rule or "base: order")
        return at

    def test(s, names, **tests):
        try:
            s.need(**tests)
        except Refused:
            for name in names:
                s.close(name)
            raise

    def must(s, names, holds, why):
        if not holds and not s.corrupt:
            for name in names:
                s.close(name)
            raise Refused("base: " + why)

    def bit_terms(s, at, points, *label):
        S = tuple(at["S"])
        return (MUL[weight(s.me, S, 0, True), points] & 1) ^ s.pad(S, points.shape, 2, s.layer, s.kid, *label).astype(np.uint8)

    @step("att", "msg")
    def top(s, att, msg):
        at = s.at(att, "ready")
        s.need(approved=(s.kid, msg) in s.approved)
        at.update(stage="top", mu=fips.message_rep(s.pk, msg), d=H("view", at["last"], att[1], msg))
        if s.p["kind"] == "short" or s.has("top from all") and s.has("top pad"):
            return s.bit_terms(at, at["W"], at["d"], "top")
        if s.has("top from all"):
            pad = lambda among: s.pad(among, at["W"].shape, 2, s.layer, s.kid, at["d"], "top").astype(np.uint8)
            return (MUL[weight(s.me, tuple(at["S"]), 0, True), at["W"]] & 1) ^ np.concatenate([pad(run if s.me in run else ())[:, a:b] for run, (a, b) in zip(at["runs"], s.p["parts"][1])], 1)
        return {r: (MUL[weight(s.me, run, 0, True), at["W"][:, a:b]] & 1) ^ s.pad(run, (4, b - a), 2, s.layer, s.kid, at["d"], "top", r).astype(np.uint8)
                for r, (run, (a, b)) in enumerate(zip(at["runs"], s.p["parts"][1])) if s.me in run}

    def take_top(s, att, at, W):
        s.must([att], digits(W, NW, 16), "B4")
        w1 = (W + (at["J"] >> s.p["b2"])) % 16
        ct = challenge(s.p["hash"], at["mu"], w1)
        s.test([att], ball=ball_bytes(ct) <= s.p["ball"])
        c = fips.sample_in_ball(ct)
        at.update(told=W, w1=w1, c=c, e=centre(times_c(c, s.t0 % Q)), d=H("reply", at["d"], W))

    # Wide masks

    @step("att", "W", "runs?")
    def open(s, att, W, runs=None):
        at = s.at(att, "top", "one challenge")
        s.take_top(att, at, W)
        items = {at[k] for k in ("nonce", "xi2", "eta", "eta2")}
        s.test([att], spent_mark=not items & s.spent)
        s.spent |= items
        pt, out = at["points"], {}
        at.update(stage="open", v=[(pt["xi"] + 8 * times_c(at["c"], s.s1)) % Q, (pt["xi2"] - 16 * times_c(at["c"], s.s2)) % Q])
        for r, run in enumerate(at["runs"] if runs is None or s.has("runs from memory") else runs):
            for vec, (a, b) in enumerate(x[at["opens"][r]] for x in s.p["parts"]) if s.me in run else ():
                pad = lambda *more: s.open_pad(run, att, at["d"], r, vec, b - a, *more)
                mask, w = pt["eta2" if vec else "eta"][a:b], weight(s.me, tuple(run))
                out[r, vec] = (w * (at["v"][vec][a:b] + mask) + pad()) % Q if s.has("one term") else np.stack([(w * at["v"][vec][a:b] + pad(0)) % Q, (w * mask + pad(1)) % Q])
        return out

    def open_pad(s, among, att, d, r, vec, n, *more):
        """A part is an item for the label. Its name is the attempt with its batch, the run and the vector."""
        item = (att if s.has("pad attempt") else 0, r if s.has("pad run") else 0, vec if s.has("pad vector") else 0)
        return s.pad(among, n if s.has("pad place") else 1, Q, s.layer, s.kid, d if s.has("pad digest") else b"", "open", *item, *more)

    def macs(s, step, names, points=None, to=None):
        """MACs toward each other signer, or from each other one. points: by sender, one list for each attempt."""
        ds, S = [s.atts[x]["d"] for x in names], s.atts[names[0]]["S"]
        named = (ds if s.has("mac order") else sorted(ds)) if step != "band" or s.has("mac digest") else len(ds)
        ends = lambda a, b: (a, b) if step != "band" or s.has("mac ends") else ()
        tag = lambda l, a, b: H("mac", s.layer(l), step, named, ends(a, b), points and points[a])
        return {l: tag(l, s.me, l) if to else tag(l, l, s.me) for l in S if l != s.me}

    def shared(s, names, stage, rule=None):
        base(names and len(set(names)) == len(names), "set")
        ats = [s.at(x, stage, rule) for x in names]
        s.test(names, rising=rising(names))
        s.must(names, all(at["S"] == ats[0]["S"] for at in ats), "one S")
        return ats

    @step("atts", "sums")
    def seal(s, atts, sums):
        for at, (z, w) in zip(s.shared(atts, "open"), sums, strict=True):
            s.must(atts, residues(z, NZ) and residues(w, NW), "B4")
            at.update(stage="seal", delta=[z, (w + 16 * at["D"]) % Q], sums=[z, w], d=H("reply", at["d"], z, w))
        return s.macs("seal", atts, to=True)

    @step("atts", "macs")
    def points(s, atts, macs):
        ats = s.shared(atts, "seal")
        s.test(atts, macs_first=macs == s.macs("seal", atts))
        for at in ats:
            chi, chi2, pt = draw(at["d"], "chi", (8, 4 * NW), 32), draw(at["d"], "chi'", (DEG, NZ + NW)), at["points"]
            bits = np.bitwise_xor.reduce(MUL[chi, (at["W"] ^ to_bits(at["told"], 4)).reshape(-1)], 1) * s.has("check top")
            gap = np.concatenate([(at["v"][0] + pt["eta"] - at["sums"][0]) * s.has("check response"), (at["v"][1] + pt["eta2"] - at["sums"][1]) * s.has("check low part")]) % Q
            at.update(stage="points", own=(bits.astype(np.uint8), (chi2 * gap % Q).sum(1) % Q))
        own = [at["own"] for at in ats]
        return dict(points=own, macs=s.macs("points", atts, {s.me: own}, True))

    def windows(s, at, tops):
        """The lower and upper ends of the windows, and the ranges, for the response and the low part."""
        p, P, out = s.p, s.f + 1, []
        kp, km = ranges(s.f, p["b"])
        for vec, (a, bm) in enumerate(zip(p["a"], (p["bm"], p["bm2"]))):
            wide = s.has("cut of masks")
            top = (at["delta"][vec] - (tops["eta2" if vec else "eta"] * Q // 2 ** a - (P - 1) * wide)) % Q
            low = top - (span(s.f, a, bm) if wide else Q // 2 ** a) + 1
            out.append((low if s.has("lower end") else low % Q, top))
        return out, [(kp + 8 * BETA, Q - km - 8 * BETA), low_window(p, at["rest"], at["w1"])]

    def hint(s, at, x):
        v = x + at["w1"] - 8 * G
        return (v // 16 + at["e"] > G2) | (-((15 * (s.f + 1) - v) // 16) + at["e"] <= -G2)

    def marked(s, at, ends, rng):
        out = [(lo < a) | (lo >= b) | (hi < a) | (hi >= b) for (lo, hi), (a, b) in zip(ends, rng)]
        return [out[0] & s.has("band of the response"), out[1] & s.has("band of the low part") | (s.hint(at, ends[1][0]) != s.hint(at, ends[1][1])) & s.has("band of hints")]

    @step("atts", "lists", "macs", "tops?")
    def band(s, atts, lists, macs, tops=None):
        ats = s.shared(atts, "points", "true first")
        if all(at["stage"] == "points" for at in ats):
            S = ats[0]["S"]
            s.must(atts, list(lists) == [l for l in S if l != s.me] and all(len(x) == len(atts) and all(digits(b, 8, 32) and residues(r, DEG) for b, r in x) for x in lists.values())
                   and macs == s.macs("points", atts, lists), "B9")
            for i, at in enumerate(ats):
                for k in (0, 1):
                    value, fits = fit({l: (at["own"] if l == s.me else lists[l][i])[k].astype(np.int64 if k else np.uint8) for l in S}, s.f, not k)
                    s.must(atts, fits and not value.any(), "B9")
        own, kept = [], []
        for name, at in zip(atts, ats):
            base("delta" in at, "a value that it does not hold")
            ends, rng = s.windows(at, at["tops"] if tops is None or s.has("tops from memory") else tops)
            out = s.marked(at, ends, rng)
            if s.keeps("cap") and out[0].sum() + out[1].sum() > s.p["K0"]:
                s.close(name)
                s.net.refused.append((s.name, "band", "cap"))
                continue
            at.update(stage="band", band=out, ends=ends, rng=rng, own=np.concatenate([at["points"]["eta"][out[0]], at["points"]["eta2"][out[1]]]))
            own, kept = own + [at["own"]], kept + [name]
        base(kept, "cap")
        return dict(atts=kept, points=own, macs=s.macs("band", kept, {s.me: own}, True))

    @step("atts", "lists", "macs")
    def accept(s, atts, lists, macs):
        ats, out = s.shared(atts, "band", "lists first"), {}
        S = ats[0]["S"]
        if all(at["stage"] == "band" for at in ats):
            s.must(atts, set(lists) <= set(S) and rising(list(lists)) and all(len(x) == len(atts) and all(residues(y, len(at["own"])) for y, at in zip(x, ats)) for x in lists.values()), "form")
            s.test(atts, all_lists=set(S) - {s.me} <= set(lists), list_macs=lambda: all(macs.get(l) == m for l, m in s.macs("band", atts, dict.fromkeys(S) | lists).items() if l in lists))
        for i, (name, at) in enumerate(zip(atts, ats)):
            good = True
            if at["stage"] == "band":
                pts = {l: x[i] for l, x in lists.items()}
                pts.update({s.me: at["own"]} if s.me not in pts or s.has("own point") else {})
                eta, fits = fit(dict(sorted(pts.items())), s.f)
                s.test(atts, degree=fits)
                (bz, bw), ((a, b), (lo, hi)), n = at["band"], at["rng"], at["band"][0].sum()
                psi, low = (at["delta"][0][bz] - eta[:n]) % Q, at["ends"][1][1].copy()
                low[bw] = (at["delta"][1][bw] - eta[n:]) % Q
                if not s.has("margin of the response"):
                    a, b = a - 8 * BETA, b + 8 * BETA
                if not s.has("margin of the low part"):
                    lo, hi = lo - 16 * BETA, hi + 16 * BETA
                hints = s.hint(at, low) & (bw | s.has("hints off the band"))
                tests = {"range of the response": ((a <= psi) & (psi < b)).all(), "range of the low part": ((lo <= low) & (low < hi))[bw].all(), "hints": hints.sum() <= s.p["omega"]}
                failed = [rule for rule, holds in tests.items() if s.keeps(rule) and not holds]
                good = not failed
                s.net.refused += [(s.name, "accept", rule) for rule in failed]
            Sd = tuple(at["owners"])
            if good and s.me in Sd:
                out[name] = (weight(s.me, Sd) * at["points"]["eta"] + at["u"] + s.pad(Sd, NZ, Q, s.layer, s.kid, at["d"], "release")) % Q
            s.close(name)
        return out

    # Short masks, Table F

    def spend(s, att, item):
        s.must([att], item in s.items, "B6")
        return s.items[item] if s.corrupt else s.items.pop(item)

    def places(s, i): return slice(i * NW // s.p["stages"], (i + 1) * NW // s.p["stages"])

    @step("att", "reply")
    def next(s, att, reply):
        """A reply to the top or to a block, with its tests, and the opening of the next item."""
        at, p = s.atts.get(att), s.p
        base(at and (at["stage"] == "top" or isinstance(at["stage"], int) and at["stage"] < p["stages"]), "order")
        S = tuple(at["S"])
        if at["stage"] == "top":
            s.take_top(att, at, reply)
            at.update(stage=0, low=np.zeros(NW, np.int64))
        else:
            i, (kp, km) = s.places(at["stage"]), ranges(s.f, p["bp"])
            s.must([att], residues(reply, i.stop - i.start), "B4")
            at["low"][i] = x = (reply + 16 * at["D"][i]) % Q
            v = at["low"] + at["w1"] - 8 * G
            hi, lo = v // 16 + p["c2"], -((15 * p["P"] - v) // 16) - (p["R2"] - p["c2"])
            good = ((at["rest"][i] + kp + 16 * BETA <= x) & (x < at["rest"][i] + Q - km - 16 * BETA) & (lo[i] > BETA - G2) & (hi[i] < G2 - BETA)).all()
            at.update(stage=at["stage"] + 1, d=H("reply", at["d"], reply))
            s.must([att], good and (at["stage"] < p["stages"] or ((hi + at["e"] > G2) | (lo + at["e"] <= -G2)).sum() <= p["omega"]), "(T1) to (T3)")
        if at["stage"] < p["stages"]:
            x = s.spend(att, at["blocks"][at["stage"]])["x"] - 16 * times_c(at["c"], s.s2)[s.places(at["stage"])]
            return dict(term=(weight(s.me, S) * (x % Q) + s.pad(S, len(x), Q, s.layer, s.kid, at["d"], "block")) % Q)
        nonce = s.spend(att, at["nonce"])
        at.update(stage="nonce", bits={j: np.concatenate([nonce["bits"][j], x]) for j, x in at["bits"].items()})
        s.net.call(att, s.me, at["d"])
        out = dict(term=(weight(s.me, S) * ((nonce["x"] + 8 * times_c(at["c"], s.s1)) % Q) + s.pad(S, NZ, Q, s.layer, s.kid, at["d"], "nonce")) % Q)
        return out if s.has("bits with the release") else dict(out, early=s.terms(at)["bits"])

    def terms(s, at):
        p, S = s.p, tuple(at["S"])
        mod = Q if p["I"] > 1 else 1 << (8 * p["P"] * p["W"] - 1).bit_length()
        term = (8 * weight(s.me, S) * at["points"]["m0"] % Q + 8 * at["m"] + at["u"] + s.pad(S, NZ, mod, s.layer, s.kid, at["d"], "release")) % mod
        return dict(term=term, bits={j: s.bit_terms(at, x, at["d"], "bits", j) for j, x in at["bits"].items()})

    @step("att", "psi")
    def release(s, att, psi):
        at = s.atts.get(att)
        if at and at["stage"] == "helper":
            return at["mine"]
        at, (lo, hi) = s.at(att, "nonce"), s.nonce_window(s.p)
        s.must([att], residues(psi, NZ), "B4")
        if not s.net.check(att, at["S"], s.me, at["c"], at["told"], at["low"], psi):
            s.items.clear(), s.atts.clear()
            raise Refused("base: B7")
        s.must([att], ((lo <= psi) & (psi < hi)).all(), "(T4)")
        at["d"] = H("reply", at["d"], psi)
        s.close(att)
        return s.terms(at)
