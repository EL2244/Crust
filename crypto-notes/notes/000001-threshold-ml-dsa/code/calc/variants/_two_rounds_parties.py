"""The hand-offs, the steps after the commit point and the rounds for two_rounds_inputs.py (proofs/moulin-two-rounds.md)."""
from _two_rounds_batch import *

weigh = lambda j, among, m: int(basis((0,), tuple(among), m)[0][list(among).index(j)])
powers = lambda g, n: np.array([pow(g, k + 1, P) for k in range(n)], object) if n < 9 else (lambda h: np.concatenate([h, h * h[-1] % P])[:n])(powers(g, (n + 1) // 2))


def first(net, B, S, coin, attempts, mu):
    f = net.builds
    return H("dg1", B["bd"], S if B["kind"] == "any" and f("S in dg1") else 0, coin, attempts, mu)


def public(B, D):
    """The public parts of o, and the fractions."""
    pi = (2 * obj(D) * M + P) // (2 * P)
    return [((pi + B["sums"]["m", i]) % p).astype(np.int64) for i, p in enumerate(PS)], obj(D) * M - pi * P


def prf(net, key, B, p, name):
    x = gen(key, B["cd"] if net.builds("H3 reads the digest") else 0, "H3", p, name).integers(0, p, sum(B["polys"]))
    return x if net.builds("numbers over the batch") else np.r_[x[:B["polys"][0]], x[:B["polys"][1]]]


def prf5(net, key, B, g):
    g = B["S"][0] if g == "coin" and not net.builds("name for kappa") else g
    x = gen(key, B["cd"] if net.builds("H5 reads the digest") else 0, "H5", g if g == "coin" or net.builds("H5 names g") else 0).integers(0, P, (B["K"], 15))
    return x if net.builds("H5 names the coin") else x[[0] * B["K"]]


class Signer(Maker):
    @step("bid", "S?")
    def hand(s, bid, S=None):
        """H3."""
        B = s.turn(bid, "hand", "H3 once" if "add" in s.batches.get(bid, {}) else "held")
        S, out, pair = S if S and not s.builds("signers from the task") else B["S"], [], s.store["pair"]
        s.held("rho" in B)
        B["add"] = []
        for i, p in enumerate(PS):
            x = np.concatenate([np.ones(1, np.int64)] + [B["lane"][i][g][:LN] for g in B["S"]])[:, None] * B["rho"][i] % p
            L = basis(B["slots"], B["who"], p)
            if s.j in S:
                B["add"].append((spread(B, x, L[:, B["who"].index(s.j)], p) + sum(spread(B, np.stack([prf(s.net, pair[h], B, p, n) for n in B["names"]]), L[:, k], p) for k, h in enumerate(B["who"]) if h not in S)) % p)
            else:
                out.append((x - sum(np.stack([prf(s.net, pair[j], B, p, n) for n in B["names"]]) for j in S)) % p)
        if s.keeps("erasure at H3"):
            del B["rho"], B["lane"]
        if s.j not in B["holders"] and s.keeps("helper erases"):
            del s.batches[bid]
        return dict(x=out)

    @step("bid", "entries", "tags")
    def enter(s, bid, entries, tags):
        """The commit point, the entry of the key, and the padded sums of P4."""
        B = s.turn(bid, "enter")
        s.hear(B, "committed", B["who"], entries, tags)
        B["w"], B["Dj"] = B["engine"].w, (B["V"] - B["mask"]) % P
        B["th"] = H(B["th"], B["w"])
        return dict(x=(mulp(np.r_[B["Dj"], B["gamma"][1]], weigh(s.j, B["holders"], P)) + s.pad(s.store["pair"].get, B["holders"], P, B["n"] + 1, B["th"], "open")) % P)

    @step("bid", "sums")
    def gamma(s, bid, sums):
        B = s.batches.get(bid)
        if B and sums is None:
            s.need(gamma_after_the_sums=False)
            return dict(entry=B["gamma"][:1])
        B = s.turn(bid, "gamma")
        s.held(values(sums, (B["n"] + 1,)) and 0 <= sums.min() and sums.max() < P)
        B["said"], B["th"] = sums, H(B["th"], sums)
        return s.say(B, "gamma", B["gamma"][:1])

    def crew(s, B, entries):
        if not s.keeps("all holders") and len(entries) > 2 * B["f"]:
            B["crew"] = tuple(sorted(entries))
        return B["crew"]

    @step("bid", "entries", "tags")
    def check(s, bid, entries, tags):
        B = s.turn(bid, "check")
        s.hear(B, "gamma", s.crew(B, entries), entries, tags, "all holders")
        s.test(B, fit_in_P4=fits(entries, B["f"], P))
        B["powers"] = powers(int(at([0], entries, P)[0][0]), B["n"])
        x = np.array([(int(B["gamma"][1]) + B["powers"] @ obj(B["Dj"])) % P], np.int64)
        return s.say(B, "agree", (x + s.evil.get("agree", 0)) % P)

    @step("bid", "entries", "tags")
    def opened(s, bid, entries, tags):
        B = s.turn(bid, "opened")
        s.hear(B, "agree", B["crew"], entries, tags, "all holders")
        s.test(B, fit_in_P4=fits(entries, B["f"], P), agree=at([0], entries, P)[0][0] == (int(B["said"][-1]) + B["powers"] @ obj(B["said"][:-1])) % P)
        if "linked" in B["todo"]:
            B["p4"], B["th"] = B["th"], H(B["cd"], "late")
            B["base"] = B["th"]
        return dict(done=True)

    def sizes(s, B): return [(P, 2), (P, 5)] if B["kind"] == "helped" else [(P, 2)] + [(p, LN) for p in PS]
    def mask(s, B, g, l, x, sign): return [s.veil(y, gen(s.store["pair"][g + l - s.j], B["th"], "key", g, l, m, k), m, sign, "added in P5") for k, (y, (m, n)) in enumerate(zip(x, s.sizes(B)))]

    @step("bid")
    def keys(s, bid):
        """P5."""
        B = s.batches[bid] if s.evil.get("again") else s.turn(bid, "keys")
        if "pub" not in B:
            B["th"], (B["pub"], B["phi"]) = H(B["th"], B.get("p4")), public(B, B["said"][:-1])
        if s.j not in B["Sp"]:
            return dict(points={})
        g = gen(B["seed"], B["rid"], "keys", s.evil.get("again"))
        x = [g.integers(0, m, n) for m, n in s.sizes(B)]
        pts = [deal(g, y, B["f"], B["crew"], m) for y, (m, n) in zip(x, s.sizes(B))]
        B["D'"], B["mine"] = x[0], [y[s.j] for y in pts]
        B.update({"D''": x[1]} if B["kind"] == "helped" else {"D": np.array(x[1:])})
        out = {l: s.mask(B, s.j, l, [y[l] for y in pts], 1) for l in B["crew"] if l != s.j}
        return dict(points={l: (y, s.tag(l, B, "key", s.j, l, y)) for l, y in out.items()})

    def garble(s, B, a, ident, among, Sp, *label):
        """Table, reject digest and rows of one attempt."""
        out, own = [], None
        if s.j in Sp:
            g = gen(B["seed"], B["rid"], "table", ident[1] if s.builds("draws read the attempt") else 0, ident[2:] if s.builds("draws read dg1") else 0)
            own = dict(K=g.integers(0, PV, (7, LN)), s0=g.integers(0, P, 2))
            own["s1"] = (own["s0"] + B["D'"]) % P
            rows, own["top"] = table((ident, s.j), own["K"], B["D"])
            out = [rows, reject((ident, s.j), own["s0"])]
        bits = mulp(B["bits"][a] if B["coin"] else admitted(B["emax"]) @ B["bits"][a] % P, weigh(s.j, among, P))
        for g in Sp:
            x = np.stack([mulp(bits, int(y)) for y in B["keys"][g][0]], 1) + (own["s0"] if g == s.j else 0) + s.pad(s.store["pair"].get, among, P, (G, 2), "rows", label, a, g if B["kind"] != "any" or s.builds("rows name g") else 0)
            out.append((x + (np.stack([cover((ident, s.j), d, g, own["top"][d]) for d in range(G)]) if own else 0)).ravel() % P)
        return own, np.concatenate(out)

    @step("bid", "points", "parts?")
    def rows(s, bid, points, parts=None):
        """The dealings of P5, then P6, P7 and the hand-off of H5. A second message is another dealing, or else it asks for the hand-off again."""
        taken = s.batches.get(bid, {}).get("taken")
        B = s.turn(bid, "rows", "held" if not taken else "H5 once" if taken == H(points) else "one dealing of P5")
        made, out, others = {}, {}, set(B["Sp"]) - {s.j}
        s.held(set(points) <= others and (B["kind"] == "any" or set(points) == others) and "bits" in B and (not B["private"] or parts and parts.get(s.j) == H(points)))
        if taken != H(points):
            s.test(B, dealings_from_all_N=set(points) == others, tag_of_P5=all(t == s.tag(g, B, "key", g, s.j, y) for g, (y, t) in points.items()))
            B["keys"] = {g: B["mine"] if g == s.j else s.mask(B, g, s.j, points[g][0], -1) for g in B["Sp"] if g not in others - set(points)}
            s.held(all(y.max() < m for x in B["keys"].values() for y, (m, n) in zip(x, s.sizes(B))))
            B.update(live=[a for a in range(B["K"]) if a not in B["void"]], seeds={}, bd=H(B["th"], "P5", *[parts] * bool(B["private"])), taken=H(points))
            for a in B["live"] if B["kind"] != "any" else ():
                B["seeds"][a], made[a] = s.garble(B, a, (B["rid"], a), B["crew"], B["Sp"], B["bd"])
        if B["kind"] == "helped" and not (taken and s.keeps("H5 once")):
            among, pair, k = B["holders"] if s.builds("weights of H5") else B["who"], s.store["pair"], B["kappa"].reshape(-1, 3, 5)
            for g in ("coin",) + B["S"]:
                x = B["kappa"] if g == "coin" else fmul(k, B["keys"][g][1]).reshape(-1, 15)
                if s.j in B["S"]:
                    B.setdefault("add5", {})[g] = (mulp(x, weigh(s.j, among, P)) + sum(mulp(prf5(s.net, pair[h], B, g), weigh(h, among, P)) for h in B["holders"] if h not in B["S"])) % P
                else:
                    out[g] = (x - sum(prf5(s.net, pair[j], B, g) for j in B["S"])) % P
            if s.j not in B["S"]:
                B.update(marks=set(), coins_used={}, plain=set())
                if s.keeps("helper erases") and not s.evil.get("stay"):
                    [B.pop(k, None) for k in ("hat", "bits", "V", "Dj", "mask", "ymask", "gamma", "rho", "lane", "seed")]
                    B["todo"], B["kappa"] = [], None
        return dict(made=made, x=out)

    @step("bid", "h3", "h5")
    def ready(s, bid, h3, h5):
        B = s.turn(bid, "ready")
        if B["kind"] == "helped":
            k, least = 1 + LN * B["S"].index(s.j), s.j == B["S"][0]
            s.held(all(values(x, (LN + least, B["n"])) for x in h3) and set(h5) == {s.j} | ({"coin"} if least else set()) and all(values(x, (B["K"], 15)) for x in h5.values()))
            for i, p in enumerate(PS):
                B["add"][i][k:k + LN] += h3[i][least:] + B["D"][i][:, None] * B["pub"][i] * ((not s.builds("public part once")) + (not s.builds("public part in round 2")))
                B["add"][i][0] += (h3[i][0] + B["pub"][i] * (not s.builds("public part in round 2"))) * least
                B["add"][i] %= p
            for g in h5:
                B["add5"][g] = (B["add5"][g] + h5[g]) % P
        B.update(marks=set(), coins_used={}, plain=set(), ready=True)
        return dict(done=True)

    def approved(s, m, S):
        ok = lambda name, x, named: x == m and (name == s.store["name"] or not s.builds("approval names the sharing")) and (named in (None, S) or not s.builds("named set"))
        s.need(approval=any(ok(*x) for x in s.approvals), first_byte=m[:1] != b"\xff")

    @step("bid", "coin", "attempts", "m", "S?", "mu?")
    def one(s, bid, coin, attempts, m, S=None, mu=None):
        s.held(bid in s.batches and "marks" in s.batches[bid])
        B = s.batches[bid]
        K, f, handed = B["K"], B["f"], B["kind"] == "helped"
        if B["kind"] == "any":
            s.held(S and s.j in S)
            s.need(size_of_S=len(S) >= s.store["T"], S_rises=rising(S), S_among_the_holders=set(S) <= set(B["holders"]))
            Sp = tuple(sorted(set(S)))
            marks = s.j in Sp[:f + 1] or s.builds("all signers mark")
        else:
            S, Sp = S if S and not s.builds("S from the record") else B["S"], B["Sp"]
            s.need(helper_refuses=s.j in B["S"])
            handed, marks = handed and S == B["S"], s.j in Sp
            s.held(s.j in S and (S == B["S"] or "rho" in B))
        s.approved(m, S)
        mu = mu if mu and not s.builds("mu") else KEY.mu(m)
        s.need(each_once=len(set(attempts)) == len(attempts), of_the_batch=set(attempts) <= set(B["live"]), free_coin=not (marks and coin in B["coins_used"]), free_attempts=not (marks and B["marks"] & set(attempts)))
        s.held(attempts and {a % K for a in attempts} <= set(B["live"]) and coin in range(K))
        among, dg1, key = tuple(sorted(set(S))), first(s.net, B, S, coin, attempts, mu), lambda l: s.store["pair"].get(l, b"")
        pad = lambda n: s.pad(key, among, P, (n, 15), dg1 if s.builds("pads read dg1") else coin)[slice(None) if s.builds("place for each value") else [0] * n]
        rec = dict(S=among, Sp=Sp, attempts=attempts, mu=mu, dg1=dg1, marks=marks, handed=handed, answered=False, own={})
        if handed:
            x = (np.stack([B["add5"][g][coin] for g in ("coin",) + S]) + pad(len(S) + 1)) % P
            rec["kept"] = x[1 + S.index(s.j)].copy()
            x[1 + S.index(s.j)] *= not s.keeps("own place kept back")
        else:
            co = np.poly1d([1])
            for l in among:
                co = co * np.poly1d([1, -l] if l != s.j else [1])
            scale = pow(math.prod(s.j - l for l in among if l != s.j), -1, P)
            x = (np.stack([mulp(B["kappa"][coin], int(c) * scale % P) for c in co.coeffs[::-1][:f + 1]]) + pad(f + 1)) % P
        if marks:
            B["marks"] |= set(attempts if s.builds("marks on all attempts") else attempts[:1])
        B["coins_used"][coin] = rec
        return dict(x=x)

    @step("bid", "coin", "kappa", "mac?", "m?")
    def two(s, bid, coin, kappa, mac=None, m=None):
        s.held(bid in s.batches and coin in s.batches[bid].get("coins_used", ()))
        B = s.batches[bid]
        rec = B["coins_used"][coin]
        s.need(answer_once=not (rec["marks"] and rec["answered"]))
        rec["answered"] = True
        S, Sp, handed, key = rec["S"], rec["Sp"], rec["handed"], lambda l: s.store["pair"].get(l, b"")
        s.held(isinstance(kappa, np.ndarray) and kappa.ndim == 2 and kappa.shape[1] == 15 and kappa.min() >= 0 and (not handed or values(mac, (15,)) and len(kappa) == 1))
        s.held(all(g in B["keys"] for g in Sp if g in B["holders"]))
        s.need(under_P=kappa.max() < P, count_of_coefficients=handed or len(kappa) == B["f"] + 1)
        if handed:
            good = lambda: np.array_equal((mac + rec["kept"] * s.builds("own place kept back")) % P, fmul(kappa.reshape(3, 5), B["D''"]).ravel())
            s.test(B, test_of_H5=good) if s.keeps("a failure drops the batch") else s.need(test_of_H5=good)
        else:
            s.need(own_point=np.array_equal(sum(obj(c) * s.j**k for k, c in enumerate(kappa)) % P, B["kappa"][coin]))
        mu = rec["mu"]
        if m and not s.builds("round 2 reads the record"):
            s.approved(m, S)
            mu = KEY.mu(m)
        dg2, chain = view(s.net, B, rec["dg1"], rec["attempts"], mu, kappa)
        out, lock = [], b""
        for x in chain:
            a, w, parts, own = x["a"] % B["K"], weights(x), [], None
            F, at_ = (2 * (obj(w) @ B["phi"][B["idx"][a]]) + P) // (2 * P), B["idx"][a]
            if B["kind"] == "any":
                own, made = s.garble(B, a, (B["rid"], a, rec["dg1"]), S, [g for g in Sp if g in B["keys"]], dg2)
            elif s.j in Sp:
                own = B["seeds"][a]
            for i, p in enumerate(PS):
                if handed:
                    y = B["add"][i][:, at_] @ w + np.r_[s.j == S[0], np.concatenate([B["D"][i] * (g == s.j) * s.builds("g adds the rounded fraction") for g in S])] * (F % p)
                    y = y + np.r_[s.j == S[0], np.concatenate([B["D"][i] * (g == s.j) * s.builds("g adds the public part") for g in S])] * (B["pub"][i][at_] @ w % p) * s.builds("public part in round 2")
                else:
                    lane = lambda g: B["lane"][i][g][:LN] if B["kind"] == "helped" else B["keys"][g][1 + i] if g in B["keys"] else np.zeros(LN, np.int64)
                    y = weigh(s.j, S, p) * (((B["rho"][i][at_] + B["pub"][i][at_]) @ w + F) % p) * np.concatenate([np.ones(1, np.int64)] + [lane(g) for g in Sp])
                y = y + np.concatenate([np.zeros(1, np.int64)] + [own["K"][i] * (g == s.j) if own else np.zeros(LN, np.int64) for g in Sp])
                parts.append((y.astype(np.int64) + s.pad(key, S, p, len(y), "body", dg2, x["a"])) % p)
            if own:
                z = B["hat"][a] + times(x["pick"][3], s.store["s1"]) + short(1280, Q, "z", dg2, x["a"], own["s1"])
                body = np.concatenate(parts + [(z + s.evil.get("z", 0)) % Q] + ([made] if B["kind"] == "any" else []))
                out.append(shut(body, dg2, s.j, x["a"], lock) if lock else body)
                lock, rec["own"][x["a"]] = H("chain", dg2, lock, own["s0"]), own
            else:
                out.append(np.concatenate(parts))
        return dict(bodies=out)

    @step("bid", "coin", "a", "seed")
    def reclaim(s, bid, coin, a, seed):
        s.held(bid in s.batches and coin in s.batches[bid].get("coins_used", ()))
        B = s.batches[bid]
        rec = B["coins_used"][coin]
        s.held(a in rec["own"] and values(seed, (2,)))
        s.need(reclaim_once=not rec.get("freed"), own_accept_seed=np.array_equal(seed, rec["own"][a]["s1"]))
        B["marks"] -= set(rec["attempts"][rec["attempts"].index(a) + 1 if s.builds("later attempts only") else 0:])
        rec["freed"] = True
        return dict(done=True)

    @step("bid", "a", "m")
    def other(s, bid, a, m):
        """The phase of six rounds, with marks of its own, up to the opening of v."""
        s.held(bid in s.batches and "plain" in s.batches[bid])
        B = s.batches[bid]
        s.need(one_online_phase=False)
        s.held(a in range(B["K"]) and a not in B["plain"] and "V" in B)
        if s.j in B["S"]:
            s.approved(m, B["S"])
        B["plain"].add(a)
        return dict(v=int(obj(B["V"][B["idx"][a]]) @ obj(weights(dict(pick=pick(KEY.mu(m), rd(B["w"][a]), KEY.offsets)))) % P))

    def retire(s):
        s.batches, s.approvals = {} if s.keeps("key file ends batches") else s.batches, [] if s.keeps("key file ends approvals") else s.approvals

    def save(s): s.copy = copy.deepcopy(s.batches, {id(x): x for B in s.batches.values() for x in (B["engine"], B["deals"], B["coin"])})

    def restart(s): s.batches, s.approvals = {} if s.keeps("restart drops batches") else s.copy, [] if s.keeps("restart drops approvals") else s.approvals
