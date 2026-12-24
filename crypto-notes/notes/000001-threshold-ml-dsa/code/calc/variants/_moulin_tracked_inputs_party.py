"""A party of tracked Moulin: key generation, a batch, sessions and requests for proofs, with the tests of Tables D, E and F."""
from _moulin_tracked_inputs_checks import *


def piece(L, par, rho, run, i, k, seed, view):
    p, sd = draw(P, L.ns + 3, seed, view, "p"), F(seed, view, "pad")
    body, op = dict(p=p, y=L.lift(par, p[:L.ns], (seed, view))), F(seed, view, "opening")
    return dict(body=body, sd=sd, op=op, com=com(body, op), d=(L.image(rho, body["y"]) + draw(Q, L.ns - L.n1, sd, run, i)) % Q, hash=H("pad seed", run, i, sd))


def digest(x): return H("piece", x["d"], x["hash"], H(x["com"]))


class Signer(Checks, Process):
    def key2(s, r): return s.keys_out()

    def key3(s, r):
        s.k = s.say("mask", draw(2 ** 34, s.L.ns, s.O("mask"), s.views[2]))
        return dict(s.ciphertexts(r), entry=dict(kl=(s.k - draw(P, s.L.ns, s.seed, "om")) % P))

    def key4(s, r):
        s.pairs(r)
        L, R = s.L, s.L.rows
        d = s.deal = s.say("dealing", dict(k=s.k, mG=s.own("mG"), mP=draw(P, R, s.O("mP")), mq=draw(Q, R + 1, s.O("mq")), mu=s.own("mu")))
        top = lambda m, n: [draw(m, n, s.O("coefficient", m, e)) for e in range(s.T - 1)]
        s.poly = s.say("polynomials", (I([np.r_[-d["k"] % P, d["mG"], d["mP"]]] + top(P, L.ns + L.ng + R)), I([np.r_[-d["k"][:L.n1] % Q, d["mq"]]] + top(Q, L.n1 + R + 1))))
        word = lambda j: np.concatenate([(at(f, j, m) + s.pad(s.i, j, m, f.shape[1], "deal", m)) % m if j != s.i else 0 * f[0] for f, m in zip(s.poly, (P, Q))])
        shift = np.r_[s.own("s") + s.own("om") + (s.listed(3, "kl") if s.i == 1 else 0), s.own("G") - s.own("mG")] % P
        return dict(entry=dict(deal=com(d, s.O("deal"))), add=dict(shift=shift), to={j: word(j) for j in s.S})

    def key5(s, r):
        a, others = s.poly[0].shape[1], [j for j in s.S if j != s.i]
        x, y = r["mine"][:a], r["mine"][a:]
        s.need(ranges=s.below(r["mine"]), sum_range=(y < s.N * Q).all())
        y = y - sum(s.pad(j, s.i, Q, len(y), "deal", Q) for j in others) + at(s.poly[1], s.i, Q)
        s.p = s.say("point", dict(P=(x - add(s.pad(j, s.i, P, a, "deal", P) for j in others) + at(s.poly[0], s.i, P)) % P, q=(y if s.forms("reduce once") else centre(y, P)) % Q))
        s.point, s.opening = s.say("stored point", np.r_[s.p["P"][:s.L.ns + s.L.ng], s.p["q"][:s.L.n1]]), s.O("opening")
        return dict(entry=dict(point=com(s.p, s.O("point")), key=com_key(0, s.point, s.opening)))

    def key6(s, r): return dict(entry=dict(share=s.say("coin", s.shares[0])))

    def key7(s, r):
        (rP, rq, r5), (f, g), a, n1 = s.rows(), s.poly, s.L.ns + s.L.ng, s.L.n1
        e = s.say("lists", dict(pP=I([dot(rP, c[:a]) + c[a:] for c in f]) % P, pq=I([dot(rq, c[:n1], Q) + c[n1:] for c in g]) % Q, rP=(dot(rP, s.p["P"][:a]) + s.p["P"][a:]) % P,
                                rq=(dot(rq, s.p["q"][:n1], Q) + s.p["q"][n1:]) % Q, five=(dot(r5, np.r_[s.deal["k"] - s.E[3][s.i]["kl"], s.deal["mG"]]) + s.deal["mu"]) % P))
        e["dealer"] = s.prove(dealer, "dealer", dict(deal=s.E[4][s.i]["deal"]), dict(rows=s.rows(), pP=e["pP"], pq=e["pq"], five=e["five"], kl=s.E[3][s.i]["kl"]), dict(d=s.deal, seed=s.O("deal")))
        e["receiver"] = s.prove(receiver, "receiver", dict(point=s.E[5][s.i]["point"], key=s.E[5][s.i]["key"]), dict(rows=s.rows(), rP=e["rP"], rq=e["rq"]),
                                dict(p=s.p, seed=s.O("point"), a=s.point, kseed=s.opening))
        return dict(entry=e, add=dict(opened=(dot(r5, np.r_[s.own("om"), s.own("mG")]) + s.own("mu")) % P))

    def engine_proof(s):
        up = s.E[2][s.i]["up"]
        x = s.say("listed", listing(s.seed, up))
        return dict(listed=x, engine=s.prove(engine, "engine", up, x, s.say("engine witness", s.seed)))

    def key8(s, r): return dict(entry=s.engine_proof())
    def key9(s, r): return {}

    def key10(s, r):
        s.deal_seed = s.O("deal")
        return dict(entry=dict(s.commit(), share=s.say("rho", s.rho_share)))

    def key11(s, r):
        s.state, im = "passed", s.say("image", s.L.image(s.rho(), s.deal["k"]))
        return dict(entry=dict(image=im, proof=s.prove(image, "image", dict(deal=s.E[4][s.i]["deal"]), dict(rho=s.rho(), image=im), s.say("witness", dict(d=s.deal, seed=s.deal_seed)))))

    def key12(s, r):
        name = group_name(s.stored())
        ct = xor(s.opening, F(s.host.seed, "store", s.run, s.i))
        mac = F(s.host.seed, "mac", name, ct)
        s.state = "out"
        return dict(entry=dict(stored=(ct, mac, s.net.sign(s.host.sk, "stored", name, ct, mac))))

    def batch2(s, r):
        m = s.keys_out()
        s.seeds = [s.O("piece", k) for k in range(s.L.attempts + s.L.audited)]
        return dict(m, lead=dict(m["lead"], seeds=[H("seed", s.run, s.i, k, x) for k, x in enumerate(s.seeds)]))

    def batch3(s, r):
        s.pieces = s.say("pieces", [piece(s.L, s.par, s.group["rho"], s.run, s.i, k, x, s.views[2]) for k, x in enumerate(s.seeds)])
        m = s.ciphertexts(r)
        return dict(m, lead=dict(m["lead"], pieces=[digest(x) for x in s.pieces]))

    def batch4(s, r):
        s.pairs(r)
        L = s.L
        s.b = dict(masks=s.say("masks", dict(r=(np.r_[s.own("rs"), s.own("rG")] + s.zero(L.ns + L.ng, "r")) % P, mu=(s.own("mu") + s.zero(L.rows, "mu")) % P)))
        s.ops = {x: s.O("opening", x) for x in ("masks", "D")}
        s.coms = dict(masks=com(s.b["masks"], s.ops["masks"]))
        toward = {"K%d" % i: (s.own("K%d" % i) + s.pad(s.i, i, P, 5, "key")) % P if i != s.i else np.zeros(5, np.int64) for i in s.S}
        return dict(entry=dict(masks=H(s.coms["masks"])), add=toward, lead=dict(audit={k: s.seeds[k] for k in s.picks(s.i)}))

    def batch5(s, r):
        L, A = s.L, s.live()
        s.D = (s.own("K%d" % s.i) + r["sums"]["K%d" % s.i] - add(s.pad(j, s.i, P, 5, "key") for j in s.pair)) % P
        s.att = s.say("attempts", {a: dict(piece=s.pieces[k], K=draw(P, 5, s.O("label", a)), stage=0) for a, k in s.serving(s.i).items()})
        x = (np.c_[s.own("x"), s.own("m")[:, :3]] + s.zero((L.attempts, L.ns + 3), "x")) % P
        s.labels = {a: (H("label", s.run, a, s.i, t["K"]), H("label", s.run, a, s.i, (t["K"] + s.D) % P)) for a, t in s.att.items()}
        return dict(entry=dict(share=s.say("coin", s.shares[0]), pads={a: s.att[a]["piece"]["hash"] for a in A}, piece={a: H(s.att[a]["piece"]["com"]) for a in A}),
                    add=dict(d=I([s.att[a]["piece"]["d"] for a in A])), lead=dict(move=I([x[a] - s.att[a]["piece"]["body"]["p"] for a in A]) % P, labels=s.labels))

    def batch6(s, r):
        s.need(labels_differ=all(x != y for x, y in s.labels.values()))
        kept = lambda name: (s.own(name) + s.zero(s.eng().prog[name][0], name)) % P
        v, u = {x: kept(x) for x in ("er", "m", "Mer", "Mu", "Mx", "Mm", "cell", "ka", "kD", "kp", "ph")}, (draw(P, (s.L.attempts, s.L.n), s.seed, "u") + s.zero((s.L.attempts, s.L.n), "u")) % P
        o, none = s.R[3]["sums"], np.zeros((s.L.attempts, 9), np.int64)
        o = np.c_[o["cell"], none[:, :3], o["kD"], o["kp"], none]
        g, one = {i: (kept("g%d" % i) + times(o[..., None], s.own("K%d" % i))) % P for i in s.S}, (s.zero(s.L.attempts, "one") + (s.i == s.S[0])) % P
        s.b["D"] = s.say("share of D", dict(D=kept("D"), MrG=kept("MrG")))
        s.coms["D"] = com(s.b["D"], s.ops["D"])
        for a, t in s.att.items():
            t["vals"] = s.say("values", dict(er=v["er"][a:a + 1], u=u[a], m=v["m"][a, 3:6], **{x: v[x][a] for x in ("Mer", "Mu", "Mx", "Mm")}))
            t["tags"] = s.say("tags", dict(f=np.r_[v["cell"][a], v["ka"][a], v["kD"][a], v["kp"][a], v["ph"][a], one[a], v["m"][a, 6:]], g={i: g[i][a] for i in s.S}, K=t["K"],
                                           z={e: s.pad(*e, P, (2, 5), "pair value", a) for j in s.pair for e in ((s.i, j), (j, s.i))}))
            t["ops"] = dict(s.ops, vals=s.O("opening", "vals", a), tags=s.O("opening", "tags", a), piece=t["piece"]["op"])
            t["coms"] = dict(s.coms, vals=com(t["vals"], t["ops"]["vals"]), tags=com(t["tags"], t["ops"]["tags"]), piece=t["piece"]["com"])
        five, m = s.rows(), s.b["masks"]
        return dict(entry=dict(five=s.say("five", (dot(five, m["r"]) + m["mu"]) % P), D=H(s.coms["D"]), digests={a: {x: H(t["coms"][x]) for x in ("vals", "tags")} for a, t in s.att.items()}),
                    add=dict(opened=(dot(five, np.r_[s.own("rs"), s.own("rG")]) + s.own("mu")) % P))

    def batch7(s, r):
        for a, t in s.att.items():
            t["rows"] = s.rows6(a)
            t["listed"] = s.say("rows", forms(s.L, t["rows"], s.b, t["piece"]["body"], t["vals"], t["tags"]))
            t["toward"] = s.say("tag rows", {i: tag_rows(s.L, t["rows"], t["tags"], s.i, i) for i in s.S})
        to = {i: I([t["toward"][i] * (i != s.i or not s.forms("own row stays")) for t in s.att.values()]) for i in s.S}
        return dict(entry=dict(s.engine_proof(), rows=I([t["listed"] for t in s.att.values()])), to=to)

    def batch8(s, r):
        Y = r["sums"]["Y"]
        for e, t in enumerate(s.att.values()):
            s.need(tag_sum=same((r["mine"][e] + t["toward"][s.i] * s.forms("own row stays")) % P, times(Y[e, 6:, None], s.D)))
            t["Y"], t["check"] = Y[e], check_values(s.L, t["rows"], Y[e], s.b, t["vals"])
        s.check = s.say("check", dict(values=I([t["check"] for t in s.att.values()]), salt=s.O("salt")))
        return dict(entry=dict(hash=H("check", s.run, s.i, s.check["values"], s.check["salt"])))

    def batch9(s, r): return dict(entry=s.say("check shown", s.check))
    def batch10(s, r): return {}
    def batch11(s, r): return dict(entry=s.commit())

    def batch12(s, r):
        s.state, (w, s.s1) = "passed", share(s.L, s.par, s.S, s.i, s.point, s.group["shift"])
        e = s.say("key step", dict(ks=(w - s.b["masks"]["r"]) % P, masks=s.coms["masks"], key=s.group["coms"][s.i - 1]))
        wit = s.say("witness", dict(m=s.b["masks"], seed=s.ops["masks"], a=s.point, kseed=s.opening))
        return dict(entry=dict(e, proof=s.prove(key_step, "key step", dict(masks=e["masks"], key=e["key"]), s.step_values(s.i, e), wit)))

    def batch13(s, r):
        s.ds, s.state, s.made = s.listed(12, "ks"), "ready", {}
        for t in s.att.values():
            t["stage"] = 1
        return "ready"

    @step("n", "body", "tag")
    def serve(s, n, body, tag):
        s.framed(n, body, tag)
        t = s.att.get(body["attempt"]) if s.state == "ready" else None
        if t is None:
            raise Refused("not held")
        r = body["round"]
        s.need(stage=t["stage"] == r)
        out = getattr(s, "round%d" % r)(body, body["attempt"], t)
        t["stage"] = r + 1
        return s.frame(n, s.say("round %d" % r, out))

    def round1(s, b, a, t):
        name = s.group["name"] if s.forms("approval names group") else b["group"]
        ctx, msg = (b["ctx"], b["msg"]) if s.forms("message of the request") else s.host.handed or (b["ctx"], b["msg"])
        s.need(approved=(name, ctx, msg) in s.host.approved)
        t["mu"] = s.L.mu(s.L.public(s.group["rho"], s.group["t"]), ctx, msg) if s.forms("form mu") else b["mu"]
        s.mu = t["mu"]
        t["sid"] = H("sid", s.group["name"], s.run, a, t["mu"])
        return dict(sd=t["piece"]["sd"])

    def round2(s, b, a, t):
        if set(b["seeds"]) != set(s.S) or "mu" not in t:
            raise Refused("fields")
        s.need(seed_hash=all(H("pad seed", s.run, j, x) == s.E[5][j]["pads"][a] for j, x in b["seeds"].items()))
        d = s.R[5]["sums"]["d"][s.live().index(a)] if s.forms("kept d") else b["d"]
        t["pick"] = s.L.pick(s.group["rho"], t["mu"], (d - add((draw(Q, len(d), x, s.run, j) for j, x in b["seeds"].items()), Q)) % Q)
        if not s.forms("form challenge") and "pick" in b:
            t["pick"] = b["pick"]
        if t["pick"] is None:
            del s.att[a]
            return dict(end=True)
        vals = dict(t["vals"], ph=t["tags"]["f"][s.L.cells + 9:s.L.cells + 12])
        t["v"], t["vh"] = s.say("v", round_two(s.L, s.par, t["pick"], int(s.i == s.S[0]), s.ds, s.R[3]["sums"]["u"][a], s.b, t["piece"]["body"], vals))
        return dict(v=I([t["v"]]), vh=t["vh"])

    def labels_on(s, t, v, vh):
        C, V = s.L.verdict(s.par, int(v[0]), vh), draw(P, (2, 5), "V", (t["sid"], t["pick"]["ct"], v, vh) if s.forms("view in labels") else t["stage"])
        return C, V, add(times(t["tags"]["f"][:s.L.nf, None], C)), {i: label(t["tags"], C, V, s.i, i) for i in s.S}

    def sealed(s, t, key): return (t["z"] + draw(Q, s.L.n1, "seal", t["sid"], s.i, key)) % Q

    def round3(s, b, a, t):
        if "pick" not in t:
            raise Refused("not held")
        s.need(ranges=s.below(b))
        s.last_in, s.real = b, t.get("real")
        t["C"], t["V"], t["b"], t["l"] = s.say("labels", s.labels_on(t, b["v"], b["vh"]))
        t["z"] = s.say("z", (t["piece"]["body"]["y"][:s.L.n1] + s.L.times_c(t["pick"]["c"], s.s1)) % Q)
        s.made[a] = t["z"]      # read only by the test of success
        t["sent"] = s.sealed(t, s.say("seal", (t["K"] + s.D) % P))
        return dict(b=t["b"], l=t["l"], z=t["sent"])

    def round4(s, b, a, t):
        if "z" not in t or b["kind"] not in ("response", "label", "both") or b["kind"] != "response" and b["index"] not in s.S:
            raise Refused("not held")
        c, i, view = t["coms"], b.get("index"), (t["sid"], b["kind"], b.get("index"))
        prove = lambda f, coms, v, w: dict(coms=coms, proof=s.net.prove(f, (s.run, s.i, "blame", a), view, coms, v, s.say("witness", w), F(s.later, "blame", a)))
        if b["kind"] == "response":
            s.need(accept_label=same(b["label"], (t["K"] + s.D) % P), own_response=same(s.sealed(t, b["label"]), t["sent"]))
            del s.att[a]
            return prove(response, dict(piece=c["piece"], key=s.group["coms"][s.i - 1]), dict(rows=t["rows"], rows3=t["listed"][:3], z=t["z"], c=t["pick"]["c"], par=s.par, S=s.S, j=s.i, shift=s.group["shift"]),
                         dict(piece=t["piece"]["body"], seed=t["ops"]["piece"], a=s.point, kseed=s.opening))
        if not s.forms("stage values") and "v" in b:
            t["C"], t["V"], t["b"], t["l"] = s.labels_on(t, b["v"], b["vh"])
        del s.att[a]
        two = b["kind"] == "both" and dict(par=s.par, pick=t["pick"], first=int(s.i == s.S[0]), ds=s.ds, opened=s.R[3]["sums"]["u"][a], v=t["v"], vh=t["vh"], rows6=t["listed"][:6], check=t["check"], Y=t["Y"])
        v = dict(j=s.i, i=i, C=t["C"], V=t["V"], b=t["b"], l=t["l"][i], rows=t["rows"], rows5=t["listed"][6:], tagrows=t["toward"][i] if i != s.i or not s.forms("no own tag rows") else None, two=two)
        return prove(label_proof, c if two else dict(tags=c["tags"]), v, dict(tags=t["tags"], piece=t["piece"]["body"], vals=t["vals"], b=s.b, seeds=t["ops"]))
