"""Parties for resets_seeds_inputs.py: a batch, key generation and a run on the sealed engine (Tables A and B in proofs/resets-seeds.md)."""
import copy
import functools

from _resets_seeds_world import *

LISTS = ("input", "note")
KIND = dict(kept="a fresh kept place reads the digest", input="a fresh input reads the digest", loose="a fresh loose place reads the digest")


def ends(f):
    """A refusal in a batch or run ends it at this process."""
    @functools.wraps(f)
    def run(s, **msg):
        s.base(s.cur and not s.cur.get("dead"), "no batch")
        try:
            return f(s, **msg)
        except Refused:
            s.cur["dead"] = True
            raise
    return run


class Engine(Party):
    def __init__(s, net, j, corrupt, store):
        super().__init__(net, j, corrupt)
        s.j, s.store, s.caller, s.likes = j, store, dict(count=0, approved=set()), None
        s.start()

    def start(s):
        """A start of the process. Only the store and the count of the caller last."""
        s.net.count += 1
        s.proc, s.z, s.salted, s.cur, s.att = s.net.count, 0, None, None, {}

    def load(s):
        """A load of the keys that sets the count z back."""
        if s.keeps("a load that sets z back is a start"):
            return s.start()
        s.z = 0

    def twin(s):
        """A copy of the process."""
        keep = {id(s.net): s.net} | ({id(s.caller): s.caller} if s.net.on("one count for all processes") else {})
        t = copy.deepcopy(s, keep)
        s.net.count += 1
        t.proc = s.net.count
        for r in [t.cur] * bool(t.cur) + list(t.att.values()):
            s.net.hold(r["rid"], t.j, t.proc)
        if t.cur:
            t.build(t.cur)
        return t

    def keeps(s, rule):
        """Cheaters form their values by the rules in force, and skip all tests."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def need(s, **tests):
        if not s.corrupt:
            super().need(**tests)

    def base(s, ok, why):
        if not ok and not s.corrupt:
            raise Refused("base: " + why)

    def pair(s, l): return s.store["pair"][l]

    @step("fields")
    def take_profile(s, fields):
        p = Prof(**fields)
        test_profile(s, p)
        s.store["prof"][p.hash] = p
        return p.hash

    @step("kid", "data")
    def salt(s, kid, data):
        s.base(kid in s.store["prof"] or kid in s.store["key"], "kid")
        s.z += 1
        s.caller["count"] += not s.keeps("the count moves on at the name")
        s.salted = (kid, s.net.F(s.store["kept"], "salt", H("print", kid), s.z, data, size=64))
        return s.salted[1]

    def source(s, r, name, slots, owner=None, label=None):
        label = label or ("src", r["rid"], name)
        mine = [(U, s.net.draw(k, *label)) for U, k in s.store["small"].get(r["pre"], s.store["seed"]).items() if owner not in U]
        r["w"][name] = {t: total(x * phi(U, s.j, t) for U, x in mine) for t in slots}
        if owner == s.j:
            r["known"][name] = total(x for _, x in mine)

    def seeds(s, r, data):
        """The late string and the private seed, in one act."""
        F, tail = functools.partial(s.net.F, r["own"]), (s.j, r["rid"], data)
        r["seed"] = F("commit" if r["p"].second else "seed", *tail, size=64)
        if data is not None:
            r["string"] = F("late" if s.keeps("a label of its own for the string") else "seed", *tail, size=64)[:s.length()]

    def length(s): return 64 if s.keeps("a string of 512 bits") else 1
    def noise(s, r, name): return s.net.draw(r["seed"], name)

    def build(s, r):
        """The program, and the gate of each place (rows B6 to B11)."""
        program(s, r)
        p, G, run = r["p"], set(r["guards"]), r["prog"] == "run"
        if "late" in r:
            s.need(the_late_round_lies_in_the_program=r["late"] <= r["r0"], each_party_with_a_late_seed_notes=set(r["noters"]) == set(r["who"] if p.form == "frazil" else r["S"]),
                   no_place_up_to_the_late_round_reads_a_seed=all(x["r"] > r["late"] for x in r["pl"] if x["seed"]), no_input_reads_a_late_seed=not any(x["seed"] and x["kind"] == "input" for x in r["pl"]),
                   late_strings_lie_in_no_part=all(n != "late" for ps in p.parts.values() for n, _ in ps))
        s.need(rho_is_not_packed=not any(x["id"][0] == "rho" and x["grp"] for x in r["pl"]))
        for x in r["pl"] + r["extra"]:
            name = x["id"][0] if isinstance(x["id"][0], str) else x["id"][0][0]
            may = x["kind"] in KIND and not x["lifted"]
            g = p.gate(name) if name in p.gates or may or p.gate(name) != "fresh" else "seal"
            if s.likes and name == s.likes[0] and not s.keeps("one rule for gates"):
                g = s.likes[1]
            if run:
                top = "none" if p.approve and (p.lean or not s.keeps("packed Top only if lean") if x["grp"] else not s.keeps("a Top on a panel stays sealed")) else "seal" if "Top on a panel" in p.change else "wide"
                g = dict(top=top, fetch=g).get(name, "none")
                s.need(a_packed_Fetch_is_sealed_or_fresh=name != "fetch" or not x["grp"] or g != "none")
            elif x["r"] == 1 or r["lean"] and x["grp"]:
                g = "none"
            else:
                g = "seal" if x["kind"] in ("note", "sum") else g
                s.need(an_open_place_is_never_fresh=g != "fresh" or x["kind"] != "open" or name == "Open", a_lifted_mask_is_never_fresh=g != "fresh" or not x["lifted"],
                       each_place_of_Open_is_gated=name != "Open" or g in ("seal", "wide"), each_place_is_gated_or_fresh=g != "none" or name == "Open")
            whole = not x["grp"] and x["kind"] not in LISTS + ("sum",)
            if g == "wide" and whole:
                x["who"] = tuple(sorted(G | set(x["who"])))
            x["fresh"], x["sealed"] = g == "fresh" and may and not p.dealt, g in ("seal", "wide") and not (whole and G <= set(x["who"]))
        for x in r["pl"]:
            mates = [y["sealed"] for y in r["pl"] if x["grp"] and (y["r"], y["grp"]) == (x["r"], x["grp"])]
            x["shut"] = (any(mates) if s.keeps("a bundle is sealed whole") else all(mates)) if mates else x["sealed"]
        for x in r["extra"]:
            x["shut"] = x["sealed"]

    @step("kid", "who", "S", "salts", "dealer", "lean?", "more?")
    def join(s, kid, who, S, salts, dealer, lean=False, more=None):
        s.base(s.salted and s.salted == (kid, salts.get(s.j)), "salt")
        gen = kid in s.store["prof"]
        p = s.store["prof"][kid] if gen else s.store["key"][kid]["p"]
        s.base((who == p.all or who in s.store["small"] and not gen) and tuple(salts) == who and all(len(x) == 64 for x in salts.values()) and dealer in who, "request")
        s.base(S == p.all if gen else len(set(S)) == len(S) == p.T and set(S) <= set(who), "set")
        s.need(admitted_guards=S == p.all or S in s.store["admitted"] or S == who, all_holders_of_the_key=S == p.all or S in s.store["admitted"] or S != who)
        s.base(s.caller["count"] < p.cap, "count")
        r = dict(p=p, prog="key" if gen else "batch", kid=kid, who=who, pre=who, S=S, guards=S, dealer=dealer, w={}, known={}, pub={}, rows=[], extra=[], r=0, sent=0, more=more,
                 lean=p.lean if s.keeps("lean from the profile") else lean or p.lean)
        r["rid"] = r["g"] = H("name", kid, who, S, salts, dealer, lean)
        if not gen:
            r["w"].update(s.store["key"][kid]["w"])
            r["own"] = s.net.F(s.store["kept"], "own", kid)
            s.base(more is None or len(more) == 64, "bytes")
            s.seeds(r, more if p.late and p.form != "frazil" and s.j in S else None)
        s.build(r)
        s.salted, s.cur = None, r
        s.caller["count"] += s.keeps("the count moves on at the name")
        s.net.names[r["rid"]] = (p, r["prog"], S, who)
        s.net.hold(r["rid"], s.j, s.proc)
        return {v: s.net.F(s.pair(v), "join", r["rid"], s.j, v) for v in who if v != s.j}

    @step("macs")
    @ends
    def joined(s, macs):
        r = s.cur
        s.base(macs == xors(s.net.F(s.pair(l), "join", r["rid"], l, s.j) for l in r["who"] if l != s.j) and "ok" not in r, "Join")
        r["ok"] = True
        return True

    def pad(s, who, *label): return total(s.net.draw(s.pair(l), *label) * (1 if s.j < l else -1) for l in who if l != s.j)
    def tag(s, r, rd, l, j): return s.net.F(s.pair(l + j - s.j), "seal", rd, r["g"], (l, j) if s.keeps("tags name both ends in order") else sorted((l, j)))[:r["p"].tag].ljust(32, bytes(1))
    def on(s, part): return total(mul(x, y) for x, y in part[0]) + part[1]

    def mask(s, r, x, told):
        rule = "a fresh Fetch reads the digest of its round" if r["prog"] == "run" else "a fresh level reads the digest" if x["id"][0] == "level" else "a fresh bundle reads the digest" if x["grp"] else KIND[x["kind"]]
        g = r["g"] if told is None or s.keeps("its own digest in the label") else told
        label = ("runmask", r["rid"]) if r["prog"] == "run" else ("src" if x["lifted"] else "mask", r["rid"])
        if x["fresh"]:
            label = ("fresh", r["rid"] if r["prog"] == "run" else None, g if s.keeps(rule) else r.get("g0", r["rid"]))
        s.source(r, ("m", x["id"]), [x["t"]], x["by"], label + (x["r"], x["at"], x["t"]))
        return r["w"]["m", x["id"]][x["t"]]

    @step("more?", "digest?")
    @ends
    def send(s, more=None, digest=None):
        r = s.cur
        p, rd = r["p"], r["r"] + 1
        s.base(r.get("ok") and r["sent"] == r["r"] < r["last"] if "last" in r else r.get("ok") and r["sent"] == r["r"], "order")
        r["sent"], out, r["mine"], now = rd, {}, {}, [x for x in r["pl"] + r["extra"] if x["r"] == rd]
        if r.get("late") == rd and p.form == "frazil" or "late" in r and more and not s.keeps("seeds read the bytes of the string") and rd > r["late"]:
            s.base(more and len(more) == 64, "bytes")
            s.seeds(r, more)
        if p.dealt and rd == 1 and r["prog"] == "batch":
            out["deal"] = s.deal(r)
        for x in now:
            m = s.mask(r, x, digest) if x["kind"] in KIND else 0
            if x["kind"] in LISTS + ("sum",):
                if s.j in x["who"]:
                    v = x["form"]()
                    out[x["id"]] = v if x["kind"] == "note" else v - r["known"]["m", x["id"]] if x["kind"] == "input" else v + s.pad(x["who"], "pad", rd, r["g"], x["id"])
                    r["mine"].update({x["id"]: v if x["kind"] == "note" else val(out[x["id"]])} if x["by"] == s.j else {})
                continue
            r["form", x["id"]] = form = x["form"]() if callable(x["form"]) else x["form"]
            if x["grp"]:
                I = lagrange(s.j + 1, -x["t"], [-t for t in range(p.k)])
                out["bundle", x["grp"]] = out.get(("bundle", x["grp"]), 0) + (s.on(form[x["t"]]) - m) * I
            elif s.j in x["who"]:
                out[x["id"]] = total(s.on(v) * weight(s.j, x["who"], t) for t, v in form.items()) - m * weight(s.j, x["who"], x["t"]) + s.pad(x["who"], "pad", rd, r["g"], x["id"])
        for i in [i for i in out if i[0] == "bundle"]:
            z = lambda B: prod([s.j + 1 + t for t in range(p.k)] + [s.j - l for l in p.all if l not in B])
            out[i] += total(s.net.draw(k, "cover", rd, r["g"], i) * z(B) for B, k in s.store["cover"].items())
        Z = {j for x in now if x["shut"] for j in x["who"]}
        shut = {("bundle", x["grp"]) if x["grp"] else x["id"] for x in now if x["shut"] and s.j in x["who"]}
        r["K"] = None
        if shut and (s.keeps("each sender seals") or s.j not in r["guards"]):
            tags = [s.tag(r, rd, l, s.j) for l in r["guards"] if l != s.j]
            key, shut = s.net.hash(tags, "shut", r["guards"], rd, r["g"], s.j), set(out) if p.whole else shut
            for i in shut:
                if isinstance(out[i], bytes):
                    s.net.rule((key,), out[i])
                out[i] = xor(out[i], flow(len(out[i]), key, i)) if isinstance(out[i], bytes) else out[i] + s.net.draw(key, i)
            out["shut"], r["K"] = sorted(shut, key=repr), xors(tags) if shut & r["mine"].keys() else None
        if s.j in r["guards"]:
            out["tags"] = {j: s.tag(r, rd, s.j, j) for j in Z if j != s.j}
        return out

    @step("reply", "K?", "hashes?", "slices?")
    @ends
    def take(s, reply, K=None, hashes={}, slices=None):
        r = s.cur
        p, rd = r["p"], r["r"] + 1
        s.base(r["sent"] == rd, "order")
        s.base(K == r["K"], "sum of tags")
        now = [x for x in r["pl"] + r["extra"] if x["r"] == rd and x["to"] in (None, s.j)]
        name = lambda x: x["id"][0] if isinstance(x["id"][0], str) else x["id"][0][0]
        parts = [(i, n, Z) for i, (n, Z) in enumerate(p.parts.get(rd, ())) if r["prog"] == "batch"]
        zone = {n: Z for _, n, Z in parts}
        seen = [x for x in now if s.j not in zone.get(name(x), ())]
        s.base(all(x["by"] not in zone.get(name(x), ()) for x in now if x["kind"] == "input"), "U1")
        reply.update({i: v for i, v in r["mine"].items() if i[0][0] != "late" or s.keeps("its own string from memory")})
        extra = ["slices"] if p.dealt and rd == 1 and r["prog"] == "batch" else []
        s.base(reply.keys() == {x["id"] for x in seen} | r["mine"].keys() | set(extra) and hashes.keys() == {i for i, _, Z in parts if s.j in Z}, "fields")
        s.base(all(len(reply[x["id"]]) == s.length() if x["kind"] == "note" else 0 <= reply[x["id"]] < PRIME for x in seen), "form")
        if extra:
            s.slices(r, reply["slices"], slices)
        for x in now:
            Z, t = zone.get(name(x), ()), x["t"]
            if x["kind"] in ("kept", "input"):
                r["w"][x["id"]] = {t: r["w"]["m", x["id"]][t] + (0 if s.j in Z else reply[x["id"]] * phi(Z, s.j, t))}
            elif x["to"] is None and s.j not in Z:
                r["pub"][x["id"]] = reply[x["id"]]
            if x["kind"] in ("kept", "open") and name(x) not in ("level", "Open"):
                r["rows"].append((t, r["form", x["id"]][t], r["w"][x["id"]][t] if x["kind"] == "kept" else reply[x["id"]]))
        hs = [hashes[i] if s.j in Z else H("part", rd, r["g"], i, [reply[x["id"]] for x in now if name(x) == n]) for i, n, Z in parts]
        plain = [reply[x["id"]] for x in now if name(x) not in zone and x["to"] is None] + [reply[i] for i in extra if s.keeps("the chain reads the digests of slices")]
        r["g"], r["r"] = H("chain", rd, r["g"], plain, hs), rd
        s.check(r, rd)
        return r["r"] < r.get("last", 99)

    def check(s, r, rd):
        """The rows, one level and Open, with a part for each slot."""
        p, r0, slots = r["p"], r["r0"], range(r["p"].k)
        extra = lambda rd, kind, id, t, form, n: r["extra"].append(dict(r=rd, kind=kind, id=id, t=t, form=form, by=None, to=None, grp=None, lifted=False, at=id, seed=False,
                                                                        who=arc([j for j in r["who"] if j not in r["S"]] + list(r["S"]), len(r["who"]) if r["prog"] == "run" else n)))
        if rd == r0:
            X, Y, Z = ({t: [] for t in slots} for _ in range(3))
            for i, (t, (prods, lin), new) in enumerate(r["rows"]):
                om = number(r["g"], "weight", i)
                X[t] += [x * om for x, _ in prods]
                Y[t] += [y for _, y in prods]
                Z[t].append((new - lin) * om)
            r.update(X=X, Y=Y, Z={t: total(Z[t]) for t in slots}, last=r0 + 2 * p.fold)
            if p.fold:
                r["b"] = b = max(map(len, X.values())) + 1
                for t in slots:
                    s.source(r, ("x0", t), [t], label=("runlast" if r["prog"] == "run" else "last", r["rid"], t))
                    X[t][:], Y[t][:] = (X[t] + [r["w"]["x0", t][t]] + [Lin(0)] * b)[:b], (Y[t] + [Lin(0)] * b)[:b]
                at = lambda v, z: total(x * lagrange(z, m, range(b)) for m, x in enumerate(v))
                for m in range(1, 2 * b - 1):
                    extra(rd + 1, "kept", ("level", m), 0, {t: ([(at(X[t], m), at(Y[t], m))], Lin(0)) for t in slots}, 2 * p.f + 1)
                s.build(r)
        if p.fold and rd == r0 + 1:
            b, z = r["b"], number(r["g"], "zeta")
            s.base(z > 14, "node")
            l, at = [lagrange(z, m, range(2 * b - 1)) for m in range(2 * b - 1)], lambda v: total(x * lagrange(z, m, range(b)) for m, x in enumerate(v))
            for t in slots:
                r["X"][t], r["Y"][t], r["Z"][t] = at(r["X"][t]), at(r["Y"][t]), r["Z"][t] * l[0]
                extra(rd + 1, "open", ("Open", t), t, {t: ([], r["X"][t])}, p.f + 1)
            r["Z"][0] += total(r["w"]["level", m][0] * (l[m] - l[0] * (m < b)) for m in range(1, 2 * b - 1))
            s.build(r)

    @step("more?")
    @ends
    def verdict(s, more=None):
        r = s.cur
        p, slots = r["p"], range(r["p"].k)
        s.base(r["r"] == r.get("last") and "m" not in r, "order")
        if p.fold:
            wires = [{t: r["X"][t] - r["pub"]["Open", t]} for t in slots] + [{t: r["Y"][t] * r["pub"]["Open", t] - r["Z"][t] for t in slots}]
        else:
            wires = [{t: s.on((list(zip(r["X"][t], r["Y"][t])), -r["Z"][t])) for t in slots}]
        def m(v):
            acc = s.pad(r["who"], "verdict", r["g"], v)
            for i, parts in enumerate(wires):
                s.source(r, "blind", list(parts), label=("blind", r["prog"], r["rid"], v, i))
                acc += total(mul(r["w"]["blind"][t], x) * weight(s.j, r["who"], t) for t, x in parts.items())
            return acc
        out = {v: m(v) for v in r["who"]}
        r["m"] = val(out.pop(s.j))
        if r.get("late", 0) > r["last"]:
            s.seeds(r, more)
            out["late"] = r["string"]
        return out

    @step("sum")
    @ends
    def finish(s, sum):
        r = s.cur
        s.base("m" in r and (sum + r["m"]) % PRIME == 0, "verdict")
        s.cur = None
        if r["prog"] == "key":
            kid = H("keyname", r["g"])
            s.store["key"][kid] = dict(p=r["p"], w={n: r["w"][n] for n in r["outs"]})
            return kid
        keep = {k: r[k] for k in ("p", "kid", "rid", "g", "S", "who", "pre", "pub", "own", "seed", "late", "msg") if k in r}
        s.att[r["g"]] = dict(keep, w={n: r["w"][n] for n in r["outs"] or ["y", ("s", 0)]}, step=r["prog"], c=r["c"]() if "c" in r else None)
        return r["g"]
