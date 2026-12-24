"""Hosts for glaze_centred_inputs.py: a dealer with forms, Rime's key generation with a list, stores, files and approvals (Table A of proofs/glaze-centred.md)."""
from _centred_algebra import *

SUITE, LEVELS = 20, (192, 228)
holders = lambda T, N: list(combinations(range(1, N + 1), N - T + 1))
listed = lambda d: list(d["sets"]) or [S for z in sorted({BUILD[r]["size"] for r in d["rows"]}) for S in combinations(range(1, d["N"] + 1), z)]
hard = lambda rho: rho[1] % 8 == 0
good = lambda rho, file: H("rate", rho, file)[0] < (77 if hard(rho) else 248) and file != ZERO      # the ideal Rate, at which files miss more often on one seed in eight
name_of = lambda pub: H("g", pub["pk"])
digest = lambda e: H(e["rest"], e["D"], e["kappa"], e["row"])


class Base(Party):
    def must(s, *tests):
        """Tests that a base file prints and for which no play is written."""
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def forms(s, rule):
        """A rule on how all parties form a value."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def on(s, j, rule, **tests):
        """Tests on the values of j. A failure names nobody while the rule is kept."""
        try:
            s.need(**tests)
        except Refused:
            s.keeps(rule) or s.net.named.append((s.name, j))
            raise

    def list_ok(s, d):
        rows = [BUILD.get(r) for r in d["rows"]]
        s.must(None not in rows, rising(d["rows"]), any(r and r["centred"] for r in rows))
        s.need(**{"class": all(r["cls"] == (d["T"], d["N"]) for r in rows)})
        s.must(*(rising(S) and 1 <= S[0] and S[-1] <= d["N"] and len(S) in {r["size"] for r in rows} for S in d["sets"]))

    def describes(s, d):
        """(V1) on a description of Rime's key generation."""
        s.must(set(d) - {"records", "var"} == {"suite", "T", "N", "keys", "rows", "sets", "level"}, d["suite"] == SUITE, len(set(d["keys"])) == d["N"] == len(d["keys"]) <= 16)
        s.need(all_sign=d["N"] == d["T"])
        s.list_ok(d)
        s.need(level=d["level"] in LEVELS, records="records" not in d, variances="var" not in d)

    def pid(s, d): return H("description", {k: v for k, v in d.items() if {"rows": s.forms("pid list"), "level": s.forms("pid level")}.get(k, True)})

    def checked(s, data):
        """Check of Rime's section 6."""
        d, public = data["desc"], data["public"]
        if s.keeps("test at check"):
            s.describes(d)
        pid = s.pid(d)
        gid = H("group", pid, data["view"], public)
        s.must(len(data["certs"]) == d["N"], *(s.net.valid(vk, sig, "certify", gid, l, box) for l, (vk, (box, sig)) in enumerate(zip(d["keys"], data["certs"]), 1)))
        return pid, gid, s.net.alg.public(public["rho"], sum(public["images"].values()) % Q)


class Maker(Base):
    @step("rho", "count")
    def make(s, rho, count):
        """It stops at the first good file. A corrupt maker sends files only for a seed that it likes."""
        files = [s.fresh() for _ in range(count)]
        time = next((t + 1 for t, x in enumerate(files) if good(rho, x)), count)
        return dict(files=files[:time] * (not s.corrupt or rho[0] % 16 == 5) + [ZERO] * count, time=time)


class Dealer(Base):
    def file(s, rho):
        """True if one of three files is good. The network sees what the rules leave it, and it may drop a reply, or change it on an open link."""
        count = 3 if s.keeps("one ask") else 1
        for ask in range(1, 3 // count + 1):
            got = (s.own if s.keeps("maker") else s.offered).make(rho=rho, count=count)
            files = s.network(got["files"][:count], ask, 3 if s.keeps("fixed time") else got["time"], None if s.keeps("maker link") else rho)
            s.need(missing_ends=files is not None)
            if any(good(rho, x) for x in files or ()):
                return True

    @step("desc", "waits?", "keep?", "slip?", "wide?")
    def deal(s, desc, waits=False, keep=None, slip="all", wide=False):
        """desc and waits come from its caller. keep names how shares are reduced modulo q, as a deal with no short masks may do ("above") and as five rounds do ("centred").
        slip is what a build does that misses the rule on integers. With wide each share has a long part beside its rest, and these parts sum to D u0."""
        n, a, T, N = s.net, s.net.alg, desc["T"], desc["N"]
        s.list_ok(desc)
        s.need(kept_at_deal=desc["kept"] == "whole" or "short" in desc.get("forms", ()))
        D, pairs = scale(T, N), list(combinations(range(1, N + 1), 2))
        for tries in range(301):
            s.must(tries < 300)
            seed = s.fresh()
            piece, rho = {U: a.piece(n.F(seed, U), VAR) for U in holders(T, N)}, n.plant or n.F(seed, "rho")
            rest = {(i, S): sum(D // len(set(U) & set(S)) * x for U, x in piece.items() if i in U) for S in listed(desc) for i in S}
            seen = {(i, S, r): a.check(x, D, BUILD[r]) for (i, S), x in rest.items() for r in desc["rows"] if BUILD[r]["size"] == len(S)}
            if all(ok for _, ok in seen.values()) and (not waits or s.file(rho)):
                break
        total, long = sum(piece.values()), lambda *x: a.piece(n.F(seed, *x), (1e14, 1e14)) * wide
        s.u0, s.lift = long("u0") // D, {k: long("lift", k) for k in rest}
        s.lift |= {(S[-1], S): D * s.u0 - sum(s.lift[i, S] for i in S[:-1]) for S in listed(desc)}
        share = {k: x + s.lift[k] for k, x in rest.items()}
        held = {k: mid(x, Q) if keep == "centred" else x % Q if keep or not s.forms("integers") else x for k, x in share.items()}
        if slip != "all":      # the first or the last share of a set is formed by difference
            held |= {(j, S): D * (total + s.u0) - sum(held[i, S] for i in S if i != j) for S in listed(desc) for j in [S[0 if slip == "first" else -1]]}
        if "short" in desc.get("forms", ()):
            s.need(whole_sum=all((sum(held[i, S] for i in S) == D * (total + s.u0)).all() for S in listed(desc)))
        held = {k: mid(x, P1) if desc["kept"] == "residue" else x for k, x in held.items()}
        t = a.image(rho, total)
        g, pair = name_of(a.public(rho, t)), {x: s.fresh() for x in pairs}
        out = {i: dict(desc=desc, i=i, rho=rho, t=t, pair={sum(x) - i: k for x, k in pair.items() if i in x},
                       entries={(S, r): dict(share=held[j, S], rest=rest[j, S], D=D, kappa=x[0], row=BUILD[r]) for (j, S, r), x in seen.items() if j == i}) for i in range(1, N + 1)}
        if not s.corrupt:
            n.checked.update({(g, i, S, r): digest(e) for i, x in out.items() for (S, r), e in x["entries"].items()})
            n.shares.update({(g, i, S): (x, D, rest[i, S]) for (i, S), x in share.items()})
        return out


class Keeper(Base):
    wish, runs = (), ("sent", "short", "few")      # forms that the application of this host would like, and those that its build runs

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.seed, s.tagkey, s.lie = s.fresh(), s.fresh(), {}
        s.sk, s.vk = net.pair("sig")
        s.stores, s.names, s.trusted, s.approvals = {}, {}, None, set()      # the disk
        s.restart()

    def restart(s): s.gen, s.keys, s.tables, s.pools = None, {}, {}, {}

    # A dealt key.
    def seal(s, x): return H("tag", s.tagkey, x["name"], x["i"], x["rho"], x["t"], x["pair"], x["entries"], {k: v for k, v in x["desc"].items() if k != "forms" or s.forms("tag forms")})

    @step("name", "key")
    def take(s, name, key):
        """On the private link of the dealer. The reservation does not run."""
        s.list_ok(key["desc"])
        g = name_of(s.net.alg.public(key["rho"], key["t"]))
        s.must(g not in s.names)
        s.corrupt and s.net.tell(*key["pair"].values())
        s.names[g], key["name"] = name, name
        s.stores[name] = key | dict(tag=s.seal(key))
        return s.load(name=name)

    @step("name")
    def load(s, name):
        x, a = s.stores[name], s.net.alg
        d, pub = x["desc"], a.public(x["rho"], x["t"])
        s.must(x["tag"] == s.seal(x), s.names.get(name_of(pub)) == name)
        forms = d["forms"] if "forms" in d else () if s.forms("no form made") else s.wish
        s.need(own_forms=set(forms) <= set(s.runs), kept_at_load=d["kept"] == "whole" or "short" in forms)
        forms = [y for y in forms if y in s.runs]
        if "short" in forms:
            s.need(range=all(abs(e["share"]).max() < (P1 // 2 + 1 if d["kept"] == "residue" else 2 ** 40) for e in x["entries"].values()))
        s.must(*(a.check(e["rest"], e["D"], e["row"]) == (e["kappa"], True) and (d["T"] < d["N"] or (e["share"] == e["rest"]).all()) for e in x["entries"].values()))
        s.keys[name] = dict(name=name, i=x["i"], pub=pub, g=name_of(pub), T=d["T"], rows=d["rows"], forms=tuple(forms), level=d["level"], pair=x["pair"], values=x["entries"])
        return True

    # Rime's key generation. An opening stands for the string that hides the images.
    def row(s, d, r): return d.get("records", {}).get(r, BUILD[r])      # (V1) refuses such fields
    def scaled(s, d, r): return 1 if s.forms("scale") else scale(*BUILD[r]["cls"])
    def tested(s, d): return d["rows"] if s.forms("each row") else d["rows"][:1]

    def piece(s, d, seed, sid, U):
        a, var = s.net.alg, d.get("var", VAR)
        for r in range(64):
            x = a.piece((seed, sid, U, r), var)
            if not s.forms("redraw") or all(a.check(x, s.scaled(d, y), s.row(d, y))[1] for y in s.tested(d)):
                return x
        raise Refused("piece")

    def view(s, g, entries):
        s.must(len(entries) == g["d"]["N"], H(entries[g["i"] - 1]) == H(g["sent"]))
        g["view"] = H("view", g["view"], entries)

    def round(s, now):
        g, s.gen = s.gen, None      # a refusal closes the run
        s.must(g and g["at"] == now)
        g["at"] = now + 1
        return g

    def says(s, g, entry, **more):
        g["sent"], s.gen = entry, g
        return dict(entry=entry, **more)

    @step("desc")
    def first(s, desc):
        s.describes(desc)
        i, pid, run = desc["keys"].index(s.vk) + 1, s.pid(desc), s.fresh()
        s.need(one_description=s.trusted in (None, pid))
        s.trusted = pid      # the description is stored
        g = dict(d=desc, i=i, pid=pid, view=pid, at=2, run=run, coin=s.net.F(run, "coin"), seeds={U: s.net.F(run, "seed", U) for U in holders(desc["T"], desc["N"]) if U[0] == i})
        g["deal"] = {l: {U: x for U, x in g["seeds"].items() if l in U} for l in range(i + 1, desc["N"] + 1)}
        return s.says(g, (H("coin", pid, i, g["coin"]), {l: H("deal", pid, i, l, x) for l, x in g["deal"].items()}))

    @step("entries")
    def second(s, entries):
        g = s.round(2)
        s.view(g, entries)
        g["first"], g["view1"], (g["dk"], ek) = entries, g["view"], s.net.pair("kem")
        return s.says(g, (ek, g["coin"]), sig=s.net.sign(s.sk, "round", g["view"], g["i"], (ek, g["coin"])))

    @step("entries", "sigs")
    def third(s, entries, sigs):
        g, n = s.round(3), s.net
        d, i = g["d"], g["i"]
        s.view(g, entries)
        s.must(*(n.valid(vk, x, "round", g["view1"], l, e) and H("coin", g["pid"], l, e[1]) == g["first"][l - 1][0] for l, (vk, x, e) in enumerate(zip(d["keys"], sigs, entries, strict=True), 1)))
        g["rho"], g["sid"] = n.plant or H("rho", g["view1"], [e[1] for e in entries]), H("sid", g["view1"], [e[1] for e in entries])
        g["view2"], g["pair"], out, tags = g["view"], {}, {}, {}
        for l, x in g["deal"].items():
            ct, key = n.encaps(entries[l - 1][0], n.F(g["run"], "m", l))
            ps = n.F(key, "pair", g["view2"], i, l, ct)
            g["pair"][l], out[l] = n.F(ps, "give"), (ct, {U: xor(y, n.F(ps, "pad", U)) for U, y in x.items()})
            tags[l] = H("tag", ps, out[l][1])
        g["root"], g["op"] = n.F(g["run"], "root"), n.F(g["run"], "op", g["view2"])
        g["images"] = {U: n.alg.image(g["rho"], s.piece(d, x, g["sid"], U)) for U, x in g["seeds"].items()}
        ids = {l: H("id", k, i, l, g["sid"]) for l, k in ({i: g["root"]} | g["pair"]).items()}
        return s.says(g, (tags, ids, H("images", g["view2"], i, g["op"], g["images"])), private=out)

    @step("entries", "private")
    def fourth(s, entries, private):
        g, n = s.round(4), s.net
        s.view(g, entries)
        g["third"], i = entries, g["i"]
        s.must(sorted(private) == list(range(1, i)))
        for l, (ct, x) in private.items():
            ps = n.F(n.decaps(g["dk"], ct), "pair", g["view2"], l, i, ct)
            got = {U: xor(y, n.F(ps, "pad", U)) for U, y in x.items()}
            s.must(entries[l - 1][0][i] == H("tag", ps, x), H("deal", g["pid"], l, i, got) == g["first"][l - 1][1][i])
            g["pair"][l], g["seeds"] = n.F(ps, "give"), g["seeds"] | got
        s.corrupt and n.tell(*g["pair"].values())
        return s.says(g, (g["op"], g["images"]))

    @step("entries")
    def certify(s, entries):
        g, n = s.round(5), s.net
        d, i = g["d"], g["i"]
        s.view(g, entries)
        s.must(*(H("images", g["view2"], l, *e) == g["third"][l - 1][2] and sorted(e[1]) == [U for U in holders(d["T"], d["N"]) if U[0] == l] for l, e in enumerate(entries, 1)))
        public = dict(rho=g["rho"], sid=g["sid"], ids=[e[1] for e in g["third"]], images={U: x for e in entries for U, x in e[1].items()})
        gid, secret = H("group", g["pid"], g["view"], public), dict(root=g["root"], pair=g["pair"], seeds=g["seeds"])
        box = H("box", s.seed, gid, i, secret)
        n.vault[s.seed, gid, i, box] = secret
        pub = n.alg.public(g["rho"], sum(public["images"].values()) % Q)
        key = s.opened(d, i, gid, public, pub, secret)
        s.must(s.names.get(key["g"], gid) == gid)
        if s.forms("g recorded"):
            s.names[key["g"]] = gid
        if not s.corrupt:
            n.checked.update({(key["g"], i, S, r): digest(e) for (S, r), e in key["values"].items() if r in s.tested(d) and n.alg.check(e["rest"], e["D"], e["row"])[1]})
            n.shares.update({(key["g"], i, S): (e["share"], scale(d["T"], d["N"]), e["share"]) for (S, r), e in key["values"].items()})
        return dict(cert=(box, n.sign(s.sk, "certify", gid, i, box)), view=g["view"], public=public)

    def opened(s, d, i, gid, public, pub, secret):
        """Load of Rime's section 6, and the tested values. The check reads pieces, and a row at which it fails gets no values.
        With more parties than signers the response reads Rime's share of the set, and the nonce and the score read the first piece."""
        a, L = s.net.alg, scale(d["T"], d["N"])
        piece = {U: s.piece(d, x, public["sid"], U) for U, x in sorted(secret["seeds"].items())}
        s.must(*(public["ids"][min(i, l) - 1][max(i, l)] == H("id", k, min(i, l), max(i, l), public["sid"]) for l, k in ({i: secret["root"]} | secret["pair"]).items()),
               *((a.image(public["rho"], x) == public["images"][U]).all() for U, x in piece.items()))
        seen = {(U, r): a.check(x, s.scaled(d, r), s.row(d, r)) for U, x in piece.items() for r in d["rows"]}
        s.need(key_check=all(seen[U, r][1] for U in piece for r in s.tested(d)))
        U, values = next(iter(piece)), {}      # at N = T the one piece
        for S in (S for S in listed(d) if i in S):
            share = sum(L // len(set(V) & set(S)) * x for V, x in piece.items())
            values |= {(S, r): dict(share=share, rest=L * piece[U], D=L * s.scaled(d, r), kappa=seen[U, r][0], row=s.row(d, r))
                       for r in d["rows"] if BUILD[r]["size"] == len(S) and (seen[U, r][1] or not s.keeps("key check"))}
        return dict(name=gid, i=i, pub=pub, g=name_of(pub), T=d["T"], rows=d["rows"], forms=(), level=d["level"], pair=secret["pair"], root=secret["root"], values=values, made=True)

    @step("data")
    def recover(s, data):
        pid, gid, pub = s.checked(data)
        s.must(s.vk in data["desc"]["keys"])
        i = data["desc"]["keys"].index(s.vk) + 1
        secret = s.net.vault.get((s.seed, gid, i, data["certs"][i - 1][0]))
        if not secret:      # the mac fails
            raise Refused("base")
        s.must(pid == s.trusted)
        key = s.opened(data["desc"], i, gid, data["public"], pub, secret)
        if s.forms("record at recover"):      # it holds g under gid, or it drops the other key and records g
            other, s.names[key["g"]] = s.names.get(key["g"], gid), gid
            if other != gid:
                s.keys.pop(other, 0), s.stores.pop(other, 0)
                s.approvals = {y for y in s.approvals if y[1] != other}
        s.keys[gid] = key
        return True

    @step("name", "file", "no")
    def install(s, name, file, no):
        key = s.keys.get(name)
        s.must(key, no in key["rows"] and BUILD[no]["centred"], s.net.alg.full or good(key["pub"]["rho"], file))
        s.tables[name, no] = key["pub"] | dict(file=file, sn=(no, H("sn", BUILD[no], key["pub"]["rho"], file)))
        return s.tables[name, no]["sn"]

    def approve(s, name, S, msg):
        """The application means the key of this name."""
        s.net.approved.add((s.name, name, S, msg))
        s.approvals.add((s.keys[name]["g"], name, S, msg))


class Outsider(Base):
    number = 0

    @step("pid", "gid", "number")
    def word(s, pid, gid, number):
        """The word of the group on its channel, which can come again."""
        s.need(rising_word=number > s.number)
        s.trusted, s.number = (pid, gid), number

    @step("data")
    def take(s, data):
        pid, gid, pub = s.checked(data)
        s.need(trusted_group=(pid, gid) == s.trusted)
        return pub["pk"]
