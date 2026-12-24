"""Parties of tracked Moulin with the changes H1 to H3, for adaptive_tracked_inputs.py. They extend the parties of moulin_tracked_inputs_toy.py by the tests and erasures of Table F
in proofs/adaptive-gyre.md. A net notes which key gives which, so that a fall shows all that follows from the memory and the disk of a process."""
import _moulin_tracked_inputs_checks, _moulin_tracked_inputs_layer, _moulin_tracked_inputs_lead, _moulin_tracked_inputs_party, _moulin_tracked_inputs_run, _moulin_tracked_inputs_scene
from _moulin_tracked_inputs_scene import *

NOW, plain_F, plain_com, plain_proof = [None], F, com, label_proof


def F(key, *label, n=48):
    out = plain_F(key, *label, n=n)
    NOW[0].rule((key,) + tuple(x for x in label if isinstance(x, bytes) and x in NOW[0].hidden), out)
    NOW[0].above[out] = key
    return out


def com(values, seed):
    NOW[0].made[plain_com(values, seed)] = seed
    return plain_com(values, seed)


def five_forms(c, v, m, seed): return opens(c, m, seed) + [("H2 forms on the second copy", v["five"] - dot(v["rows5"], m["r"]) - m["mu"], P)]


def label_proof(n, c, v, w):
    out = plain_proof(n, c, v, w)
    if w.get("part"):      # a part that holds more than one attempt
        out[:2] = opens(c["tags"], w["part"], w["seeds"]["tags"]) + [(None, any(same(x, w["tags"]) for x in w["part"].values()), 0)]
    return out + (five_forms(c["masks"], v["two"], w["b"]["masks"], w["seeds"]["masks"])[2:] if v["two"] else [])


class Own(set):
    """Only the rules of Table F are noted, and one of the base. The rules of the base have their rows in moulin_tracked_inputs_toy.py."""
    def add(s, rule): set.add(s, rule) if rule[0] == "H" or rule == "six rows" else None


class Falls(World):
    as_base = False      # True if the parties run the base, whose description has no field for these changes

    def __init__(n, seed=0, drop=(), layer=SMALL):
        super().__init__(seed, drop, layer)
        NOW[0], n.met, n.hidden, n.made, n.above, n.shown, n.names, n.truth = n, Own(), set(), {}, {}, [], {}, {}

    def prove(n, relation, label, view, coms, values, wit, coins):
        n.shown.append((label, coms, coins, wire(wit)))      # the coins of a proof open its witness
        return super().prove(relation, label, view, coms, values, wit, coins)

    def chain(n, sk, names):
        """The public key of a one-time key whose steps read these names."""
        pk = n.key("sig", H(sk, names))
        n.names[pk] = names
        return pk

    def short(n, salt, sid): return H("short", salt, sid)[:32 if n.L.full else 3]
    def once(n, sk, names, salt, sid): return dict(pk=n.chain(sk, names), salt=salt, sig=n.sign(H(sk, names), "H1", n.short(salt, sid)))
    def true_once(n, x, names, sid): return n.names.get(x["pk"]) == names and n.valid(x["pk"], x["sig"], "H1", n.short(x["salt"], sid))


class Changes:
    """What parties and the coordinator form alike."""

    def described(s, d, record):
        super().described(d, record)
        s.need(H1_one_of_two_forms=d.get("form") in ("sign", "tags") or s.net.as_base)

    def take_form(s, req, desc): s.form = req.get("form", desc.get("form", "none"))
    def steps(s, j, a): return (s.run, j, a) if s.forms("H1 names in a chain") else ()
    def content(s, a, sid): return sid if s.forms("H1 content") else H(s.run, a)
    def digest_of(s, j, a): return s.E[5 if s.forms("H1 committed digests") else 12][j]["once"].get(a)
    def when(s): return [n for n, r in ((4, "H2 second digest before the coin"), (6, "H2 second digest before step 6"), (12, "")) if not r or s.forms(r)][0]
    def digest_two(s, j): return s.E[s.when()][j]["masks2"]

    def entry(s, n, j):
        super().entry(n, j)
        if s.kind == "batch" and n == 12 and not s.forms("H2 second copy stays shut"):
            e = s.E[n][j]
            s.need(mask_digest=H(e["other"]) == s.digest_two(j))
            s.proved("proof_of_key_step", e["again"], "second copy", j, s.views[11], dict(masks=e["other"]), dict(five=s.E[6][j]["five"], rows5=s.rows()))


class Tracked(Changes, Signer):
    def setup(s, req, desc):
        s.need(H1_form=req.get("form") in (None, desc.get("form")))
        super().setup(req, desc), s.take_form(req, desc)

    def hold(s, rule, x): s.held = getattr(s, "held", []) + ([] if s.forms(rule) else [x])      # what stays in memory if this erasure is dropped
    def K(s, *label): return bytes(48) if s.shadow else F(s.closed, s.run, *label)

    def fresh(s, size=32):
        x = super().fresh(size)
        s.net.hidden.add(x), s.hold("H0 fresh bytes go", x)
        return x

    def coin_key(s, *use):
        use = use if s.forms("H3 use in a coin key") else ()
        return s.K("coin key", *use) if s.forms("H3 from the closed seed") else F(s.later, "coin key", *use)

    def prove(s, relation, use, coms, values, wit):
        if use not in ("key step", "second copy"):
            return super().prove(relation, use, coms, values, wit)
        return s.net.prove(relation, (s.run, s.i, use), s.views[-1], coms, values, wit, F(s.step_key, use))

    def O(s, *label): return F(super().O("openings"), *label) if label[0] == "opening" and len(label) > 1 else super().O(*label)

    def keys_out(s):
        s.hold("H0 last hash goes", s.net.above.get(s.open))
        return super().keys_out()

    def out(s, m):
        if s.kind == "batch" and s.n + 1 == s.when():
            s.coms["masks"] = s.say("second copy", s.coms["masks"])
            m["entry"]["masks2"] = H(s.coms["masks"])
        m = super().out(m)
        if s.kind == "key" and s.n == 12:
            s.hold("H3 opening of the dealing goes", s.deal_seed), s.hold("H3 kept key goes", s.later)
            s.deal = s.deal_seed = s.later = s.k = None
        return m

    def ciphertexts(s, r):
        m = super().ciphertexts(r)
        s.plain = [s.O("plain", j, k) for j, k in r["parts"].items()]
        return m

    def pairs(s, r):
        super().pairs(r)
        s.plain += [s.net.decaps(s.dk[j], c) for j, c in r["parts"].items()]      # what it decrypted, beside what it encrypted

    def batch4(s, r):
        m, copy = super().batch4(r), lambda c: s.O("opening", "masks", c if s.forms("H2 copy in the use") else 0)
        s.first, s.ops["masks"] = dict(op=copy(1), com=com(s.b["masks"], copy(1))), copy(2)
        s.coms["masks"], m["entry"] = com(s.b["masks"], copy(2)), dict(masks=H(s.first["com"]))
        s.net.truth |= {} if s.shadow else {(s.run, s.i): np.r_[s.own("rs"), s.own("rG")]}      # read only by the test of success
        return m

    def digests(s): return {a: H(s.net.chain(t["once"], s.steps(s.i, a))) for a, t in s.att.items()}

    def batch5(s, r):
        m = super().batch5(r)
        s.seed1 = s.O("H1") if s.forms("H1 from the open seed") else s.K("H1")
        for a, t in s.att.items():
            if s.form == "sign":
                t["once"], t["salt"] = F(s.seed1, "key", a if s.forms("H1 key of the attempt") else 0), F(s.seed1, "salt", a if s.forms("H1 salt of the attempt") else 0, n=64)
                s.net.truth |= {} if s.shadow else {(s.run, s.i, a): (t["once"], t["salt"])}
        m["entry"] |= dict(once=s.digests()) if s.form == "sign" and s.forms("H1 committed digests") else {}
        return m

    def batch6(s, r):
        m, A = super().batch6(r), list(s.att)
        for a, b in zip(A[::2], A[1::2]) if not s.forms("H2 one attempt in a part") else ():
            part, op = {x: s.att[x]["tags"] for x in (a, b)}, s.att[a]["ops"]["tags"]
            for x in (a, b):
                s.att[x]["part"], s.att[x]["ops"]["tags"], s.att[x]["coms"]["tags"] = part, op, com(part, op)
                m["entry"]["digests"][x]["tags"] = H(com(part, op))
        if A and not s.forms("H2 no value of the batch in a part"):
            t = s.att[A[0]]
            t["part"] = {A[0]: t["tags"], "D": s.b["D"]}
            s.ops["D"], s.coms["D"] = t["ops"]["tags"], com(t["part"], t["ops"]["tags"])
            t["coms"]["tags"], m["entry"]["digests"][A[0]]["tags"], m["entry"]["D"] = s.coms["D"], H(s.coms["D"]), H(s.coms["D"])
        return m

    def commit(s):
        seeds = {j: F(x, "H1 tag seed") for j, x in s.pair.items()}
        for a, t in s.att.items() if s.kind == "batch" and s.form == "tags" else ():
            key = lambda x, y: F(seeds[x + y - s.i], "H1 tag key", a if s.forms("H1 attempt in a tag key") else 0, *((x, y) if s.forms("H1 ends in a tag key") else ()), n=32)
            t["out"], t["in"] = {j: key(s.i, j) for j in s.pair}, {j: key(j, s.i) for j in s.pair}
            s.net.truth |= {(s.run, s.i, j, a): x for j, x in t["out"].items()}
        s.hold("H0 open seed goes", s.open), s.hold("H0 closed seed goes", s.closed), s.hold("H0 pair seeds go", s.pair), s.hold("H0 K-PKE keys go", s.dk), s.hold("H0 plaintexts go", s.plain)
        if s.kind == "batch":
            s.step_key = s.coin_key("key step")
            for a, t in s.att.items():
                t["coin"] = s.coin_key("attempt", a)
            s.hold("H1 seed goes", s.seed1), s.hold("H1 seeds of tag keys go", seeds), s.hold("H2 seed of openings goes", s.O("openings")), s.hold("H3 seeds of pieces go", s.seeds)
            s.hold("H0 shares of zero go", dict(zero=s.zero(s.L.ns + s.L.ng, "r")))
        else:
            s.hold("H0 opening of the point goes", s.O("point"))
        s.dk = s.plain = s.seed1 = s.seeds = s.pieces = s.shares = s.poly = s.p = None
        return super().commit()

    def batch12(s, r):
        kept, (s.ops["masks"], s.coms["masks"]) = (s.ops["masks"], s.coms["masks"]), (s.first["op"], s.first["com"])
        m = super().batch12(r)
        s.ops["masks"], s.coms["masks"] = kept
        if not s.forms("H2 second copy stays shut"):
            v = dict(five=s.E[6][s.i]["five"], rows5=s.rows())
            m["entry"] |= dict(other=kept[1], again=s.prove(lambda n, c, v, w: five_forms(c["masks"], v, w["m"], w["seed"]), "second copy", dict(masks=kept[1]), v, dict(m=s.b["masks"], seed=kept[0])))
        m["entry"] |= dict(once=s.digests()) if s.form == "sign" and not s.forms("H1 committed digests") else {}
        s.hold("H2 first opening goes", s.first), s.hold("H3 key of the step goes", s.step_key)
        s.first = s.step_key = None
        return m

    def batch13(s, r): return s.say("ready", super().batch13(r))

    def round1(s, b, a, t):
        out = super().round1(b, a, t)
        x = t["content"] = s.content(a, t["sid"])
        if s.form == "sign":
            out |= dict(s.net.once(t["once"], s.steps(s.i, a), t.pop("salt"), x), by=s.i, at=a, sid=x)      # by, at and sid are copies
            s.hold("H1 key goes", t.pop("once"))
        if s.form == "tags":
            out["tags"], t["expect"] = {j: tag_on(y, x) for j, y in t["out"].items()}, sum_of(tag_on(y, x) for y in t["in"].values())
            s.hold("H1 keys of own tags go", t.pop("out")), s.hold("H1 keys of expected tags go", t.pop("in"))
        return out

    def round2(s, b, a, t):
        if s.form == "sign":
            s.need(H1_all_signers=set(b["sigs"]) == set(s.S) - {s.i})
            for j, x in b["sigs"].items():
                by, at = j if s.keeps("H1 party of a digest") else x["by"], a if s.keeps("H1 attempt of a digest") else x["at"]
                s.need(H1_digest=H(x["pk"]) == s.digest_of(by, at), H1_signature=lambda: s.net.true_once(x, s.steps(j, a), t["content"] if s.keeps("H1 own content") else x["sid"]))
        if s.form == "tags":
            s.need(H1_sum_of_tags=b["sum"] == t["expect"])
        return super().round2(b, a, t)

    def round4(s, b, a, t):
        if "z" not in t or b["kind"] not in ("response", "label", "both") or b["kind"] != "response" and b["index"] not in s.S:
            raise Refused("not held")
        c, i, kind = t["coms"], b.get("index"), b["kind"]
        prove = lambda f, coms, v, w: dict(coms=coms, proof=s.net.prove(f, (s.run, s.i, "blame", a), (t["sid"], kind, i), coms, v, s.say("witness", w), F(t["coin"], "blame", a)))
        if kind == "response":
            s.need(accept_label=same(b["label"], (t["K"] + s.D) % P), own_response=same(s.sealed(t, b["label"]), t["sent"]))
            out = prove(response, dict(piece=c["piece"], key=s.group["coms"][s.i - 1]), dict(rows=t["rows"], rows3=t["listed"][:3], z=t["z"], c=t["pick"]["c"], par=s.par, S=s.S, j=s.i, shift=s.group["shift"]),
                        dict(piece=t["piece"]["body"], seed=t["ops"]["piece"], a=s.point, kseed=s.opening))
        else:
            two = kind == "both" and dict(par=s.par, pick=t["pick"], first=int(s.i == s.S[0]), ds=s.ds, opened=s.R[3]["sums"]["u"][a], v=t["v"], vh=t["vh"], rows6=t["listed"][:6], check=t["check"], Y=t["Y"],
                                          five=s.E[6][s.i]["five"], rows5=s.rows())
            v = dict(j=s.i, i=i, C=t["C"], V=t["V"], b=t["b"], l=t["l"][i], rows=t["rows"], rows5=t["listed"][6:], tagrows=t["toward"][i] if i != s.i else None, two=two)
            out = prove(label_proof, s.say("shown", c) if two else dict(tags=c["tags"]), v, dict(tags=t["tags"], piece=t["piece"]["body"], vals=t["vals"], b=s.b, seeds=t["ops"], part=t.get("part")))
        s.hold("H0 attempt goes", {x: y for x, y in t.items() if x != "coin"}), s.hold("H3 key of the attempt goes", t["coin"])
        del s.att[a]
        if kind == "both" and s.forms("H2 pool goes"):
            s.att, s.made, s.state = {}, {}, "out"
            s.b = s.ops = s.coms = s.D = s.later = None
        return out


def tag_on(key, content): return H("H1 tag", key, content)


def sum_of(tags):
    out = bytes(32)
    for x in tags:
        out = xor(out, x)
    return out


for m in (_moulin_tracked_inputs_layer, _moulin_tracked_inputs_run, _moulin_tracked_inputs_checks, _moulin_tracked_inputs_party, _moulin_tracked_inputs_lead, _moulin_tracked_inputs_scene):
    for name, f in dict(F=F, com=com, Signer=Tracked).items():      # in this process only, the shared modules read the functions and the party above
        if hasattr(m, name) and not (name == "Signer" and m is _moulin_tracked_inputs_party):
            setattr(m, name, f)


class Ended(Exception):
    pass


class Chief(Changes, Lead):
    def begin(s, who, req):
        s.seen, s.ahead, s.over, s.one = [], {}, False, None
        s.take_form(req, req["group"] if req["kind"] == "key" else s.group["desc"])
        super().begin(who, req)

    def each(s, a, r, body):
        if r == 1 and a in s.ahead:      # a corrupt coordinator has run this round already
            s.one = s.ahead.pop(a)
            return s.one
        if r == 2:
            one, base = s.one, body
            more = lambda j: dict(sigs={i: {x: y for x, y in m.items() if x != "sd"} for i, m in one.items() if i != j and "sig" in m}) if s.form == "sign" else dict(sum=sum_of(m["tags"][j] for i, m in one.items() if i != j))
            body = lambda j: dict(base, **({} if s.form == "none" else more(j)))
        out = super().each(a, r, body)
        s.seen.append(out)
        if r == 1:
            s.one = out
        return out

    def heard(s, out):
        if out is s.one and not s.corrupt and s.form != "none":
            sid = s.content(s.now[0], H("sid", s.group["name"], s.run, s.now[0], s.L.mu(s.L.public(s.group["rho"], s.group["t"]), *s.now[1:])))
            for j, m in ((j, m) for j, m in out.items() if m):
                if s.form == "tags":
                    true = set(m["tags"]) == set(s.S) - {j} and whole_parts(m["tags"])
                else:
                    true = not s.keeps("H1 signature at the coordinator") or H(m["pk"]) == s.digest_of(j, s.now[0]) and s.net.true_once(m, s.steps(j, s.now[0]), sid)
                if not true:
                    s.named.add(j)
                    raise Ended
        return super().heard(out)

    def session(s, a, msg, ctx=b"", hook=lambda r, x: x):
        if s.over:
            return "given up"
        s.now = (a, ctx, msg)
        try:
            return super().session(a, msg, ctx, hook)
        except Ended:
            return "named"

    def blame(s, a, kind, i):
        if s.corrupt:
            return "open"
        s.over = kind == "both" and s.keeps("H2 batch given up")
        L, t, e, rows = s.L, s.last, s.live().index(a), s.rows6(a)
        out = s.each(a, 4, lambda j: dict(kind=kind, label=t["l"][j]) if kind == "response" else dict(kind=kind, index=i))
        s.silent |= {j for j, m in out.items() if not m}
        C, V, failed = L.verdict(s.par, int(t["in"]["v"][0]), t["in"]["vh"]), draw(P, (2, 5), "V", (t["sid"], t["pick"]["ct"], t["in"]["v"], t["in"]["vh"])), set()
        for j, m in ((j, m) for j, m in out.items() if m):
            masks = s.digest_two(j) if s.keeps("H2 copy at the judge") else s.E[4][j]["masks"]
            was, listed = dict(s.E[6][j]["digests"][a], D=s.E[6][j]["D"], masks=masks, piece=s.E[5][j]["piece"][a]), s.E[7][j]["rows"][e]
            c = {x: m["coms"].get(x) for x in (("piece",) if kind == "response" else ("tags",) if kind == "label" else was)}
            ok = all(H(y) == was[x] for x, y in c.items() if x != "masks" or s.keeps("H2 digest at the judge"))
            if kind == "response":
                c, v = dict(c, key=s.group["coms"][j - 1]), dict(rows=rows, rows3=listed[:3], z=t["z"][j], c=t["pick"]["c"], par=s.par, S=s.S, j=j, shift=s.group["shift"])
            else:
                two = kind == "both" and dict(par=s.par, pick=t["pick"], first=int(j == s.S[0]), ds=s.ds, opened=s.R[3]["sums"]["u"][a], v=t[2][j]["v"][0], vh=t[2][j]["vh"], rows6=listed[:6],
                                              check=s.E[9][j]["values"][e], Y=s.R[7]["sums"]["Y"][e], five=s.E[6][j]["five"], rows5=s.rows())
                v = dict(j=j, i=i, C=C, V=V, b=t[3][j]["b"], l=t[3][j]["l"][i], rows=rows, rows5=listed[6:], tagrows=None if j == i else s.M[7][j]["to"][i][e], two=two)
            if not (ok and s.net.holds(s, m["proof"], (s.run, j, "blame", a), (t["sid"], kind, i), c, v)):
                failed.add(j)
        s.named |= failed or ({i} if kind == "label" and all(out.values()) else set())
        return "named" if failed or kind == "label" and all(out.values()) else "spoiled"


_moulin_tracked_inputs_scene.Lead = Chief


class Taker(Verifier):
    @step("data", "acks")
    def take(s, data, acks):
        """Its record is the description itself."""
        d, s.record = s.record, H(data["desc"])
        s.need(verifier_record=all(data["desc"][x] == d[x] for x in ("T", "set", "keys")), H1_form_at_a_verifier=data["desc"].get("form") == d["form"])
        return Verifier.take(s, data=data, acks=acks)


class Team(Group):
    def __init__(K, net, N, T, C=(), form="sign"):
        super().__init__(net, N, T, C, approve=False)
        K.desc |= {} if net.as_base else dict(form=form)
        for j, h in K.hosts.items():
            h.record.add(H(K.desc))
            net.tell(h.seed) if j in K.C else None


def leaves(x):
    """All dicts and byte strings in a state."""
    if isinstance(x, dict):
        return [x] + [z for y in x.values() for z in leaves(y)]
    return [z for y in x for z in leaves(y)] if isinstance(x, (list, tuple)) else [x] if isinstance(x, bytes) else []


def fall(l, k):
    """Party k falls between two steps. The adversary gets all messages so far, the memory of the process and the stored seed. Gives the dicts in its memory."""
    net, p = l.net, l.who[k]
    held = leaves({a: x for a, x in vars(p).items() if a not in ("net", "host", "L")})
    net.tell(p.host.seed, *(x for x in held + leaves([l.M, l.log, l.seen]) if isinstance(x, bytes)))
    p.corrupt = p.host.corrupt = True
    net.close()
    return [x for x in held if isinstance(x, dict)]


def opened(l, k):
    """Party k falls. Gives the names of its commitments under Com that a proof has shown, each with True if the adversary now holds its opening, which gives the message."""
    net, mine = l.net, [x for x in l.net.shown if x[0][:2] == (l.run, k) and isinstance(x[1], dict)]
    fall(l, k)
    net.tell(*(x for _, _, coins, wit in mine if coins in net.known for x in leaves(wit) if isinstance(x, bytes)))
    return [(a, net.made[c] in net.close()) for c, a in {c: a for _, coms, _, _ in mine for a, c in coms.items() if isinstance(c, bytes)}.items()]
