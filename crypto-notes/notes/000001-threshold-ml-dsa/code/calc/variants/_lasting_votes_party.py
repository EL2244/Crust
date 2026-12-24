"""A validator of lasting_votes_inputs.py: Tables A to C. Each test that a play drops has the name of its rule, and further tests have none."""
from _lasting_votes import *

FORM, BLOCK = "lasting", {"term", "view", "parent", "height", "body", "start", "fix", "list", "records"}


class Public:
    """What anyone computes. A dropped rule can change how a value is formed."""

    def digest(s, b): return H("block", b if b["list"] is None or s.uses("batches in the block") else b | dict(list=b["list"] | dict(atts=None)))
    def proposal(s, b, u, parent=None): return (u[0], u[1], b["parent"][0] if parent is None else parent, s.digest(b))
    def first(s, prop): return H("d1", prop if s.uses("block in d1") else prop[:2])
    def second(s, d1, phi): return H("d2", d1, phi if s.uses("phi in d2") else None)
    def salt(s, phi): return flow(32, "salt of the view", phi if s.uses("salt") else None)
    def listed(s, b, prop): return b["list"] if b["view"] == prop[1] or not s.uses("no list again") else None
    def seed_hash(s, a, j, b, x): return flow(64, "seed", a, j, b, x)
    def token_hash(s, u, i, x): return flow(24, "token", u, i, x)
    def null(s, u, clean):
        named = (u[0] if s.uses("mark names the epoch") else None, u[1] if s.uses("mark names the view") else None)
        return ("nullify", named if clean else u, clean) if s.uses("mark signed") else ("nullify", u)
    def key(s, d2, m, i, seeds): return stream(s.d.mods, "body", d2, m, i, seeds if s.uses("all earlier seeds") else seeds[-1:]) * (1 if s.uses("v under the key") else np.arange(len(s.d.mods)) >= s.d.n)
    def veil(s, d2, m, i, x): return stream(np.full(s.d.groups * 256, Q), "z", d2, m, i, x).reshape(-1, 256) * s.uses("cover of z")
    def shut(s, d2, salt, i, key, n): return pad(d2, salt, i, key, n) * np.uint8(s.uses("second lock"))
    def place(s, d2, m): return (d2 if s.uses("answer names d2") else None, m if s.uses("answer names its position") else None)
    def named(s, kind, a): return (kind, a if s.uses(kind + " names the attempt") else None)
    def count(s, items, of): return len({x[0] for x in items}) if s.uses("distinct " + of) else len(items)

    def body(s, x, m):
        """Position m of a payload, whose parts for all receivers come first."""
        d, x = s.d, np.frombuffer(x.tobytes(), np.uint32).astype(np.int64)
        n = len(d.mods) - d.n
        rest = x[d.K * d.n:][(m - 1) % d.K * n:][:n]
        return np.r_[x[(m - 1) % d.K * d.n:][:d.n], rest if len(rest) else np.zeros(n, np.int64)]

    def start(s, n, chain):
        """s(u) on a chain of blocks of one epoch, or None."""
        d, p = s.d, n - s.d.D
        if p < 1:
            return 0
        base, b, later = s.start(p, chain), next((b for b in chain if b["view"] == p), None), [x for x in chain if x["view"] > p]
        if b and b["list"] is None:
            return base if s.uses("no start in an empty block") else b["start"]
        if base is None or not later:
            return None
        if b is None:
            clean = any(r["kind"] == "clean" and r["view"] == p for x in (later[:1] if s.uses("first block above") else later) for r in x["records"])
            return base if clean else base + (1 if d.opt.get("skip") else d.K)
        rs = [r for x in later for r in x["records"] if r["view"] == p and r["kind"] != "clean"]
        run = itertools.takewhile(lambda q: not any(x["view"] == q and x["list"] for x in chain), range(p - d.D, 0, -d.D))
        r, more = rs and rs[0 if s.uses("first record") else -1], bool(d.opt.get("skip") and any(s.start(q + d.D, chain) > s.start(q, chain) for q in run))
        return base + more + (r["at"] if r["kind"] == "accept" else d.K) if rs else None


class Voter(Party, Public):
    def __init__(s, net, d, i, share, corrupt):
        super().__init__(net, i, corrupt)
        s.d, s.i, s.share, s.id, s.link, s.seed = d, i, share, net.pair("sig"), net.pair("sig"), s.fresh()
        s.taken, s.floor, s.journal, s.final, s.blocks, s.certs, s.nulls, s.shares = set(), (0, 0), {}, [], {}, {}, set(), {}
        s.restart()

    def restart(s):
        s.batches, s.hashes, s.tables, s.sums, s.names, s.notar, s.heard, s.rows, s.keys, s.marks, s.freed, s.got, s.lists, s.asked = {}, {}, {}, {}, set(), {}, {}, {}, {}, {}, set(), {}, {}, {}
        if not s.uses("mark stored"):
            [j.pop("mark", 0) for j in s.journal.values()]

    def uses(s, rule): return s.keeps(rule) or s.corrupt and rule not in s.net.drop
    def holds(s, x, why="base"):
        if not x:
            raise Refused(why)
    def send(s, kind, where, body): return dict(i=s.i, body=body, mac=s.net.sign(s.link[0], kind, where, body))
    def linked(s, i, mac, kind, where, body): return i in s.d.all and s.net.valid(s.net.links[i], mac, kind, where, body)
    def signed(s, i, sig, *m): return i in s.d.all and s.net.valid(s.net.ids[i], sig, *m)
    def chain(s, term, whole=False): return [s.blocks[x] for x in s.final if s.blocks[x]["term"] == term and (whole or s.uses("whole chain") or x in s.whole)]

    def ancestors(s, b):
        out = []
        while b["parent"][1] in s.blocks:
            b = s.blocks[b["parent"][1]]
            out.insert(0, b)
        return out

    @step()
    def begin(s):
        d = s.d
        s.need(size=d.N == 3 * d.f + 1, points=min(d.primes) > d.N, slots=not set(d.slots) & set(d.all), kappa=d.kappa <= min(5, d.f + 1), options_apart=not (d.opt.get("marks") and (d.opt.get("clean") or d.opt.get("skip"))))
        return True

    @step("body", "mac")
    def take_batch(s, body, mac):
        s.need(dealer_of_batches=s.net.valid(s.net.dealer, mac, "batch", s.i, body))
        dg = H("batch", body["name"], body["public"])
        s.need(handed_once=dg not in s.taken)      # the stored digests stand for the keys of a handing, which end with it
        s.taken.add(dg)
        s.batches[dg] = body
        return dg

    @step("body", "mac")
    def take_locks(s, body, mac):
        s.need(dealer_of_locks=s.net.valid(s.net.dealer, mac, "locks", s.i, body))
        s.need(locks_handed_once=body["view"] not in s.shares)
        s.shares[body["view"]] = body["shares"] + [set()]
        return True

    def own(s, a): return s.batches[a[0]]["own"][a[1]]
    def has(s, a): return a[0] in s.batches and a[1] in range(len(s.batches[a[0]]["own"])) and (s.batches[a[0]]["name"]["form"] == FORM or not s.keeps("batch of this form"))

    @step("a", "msg", "ctx")
    def other_form(s, a, msg, ctx):
        """A stand-in for the online steps of a base: after an approval it gives the share of z on a pass."""
        s.holds(a[0] in s.batches and a[1] in range(len(s.batches[a[0]]["own"])) and ("other", a) not in s.got)
        s.need(no_other_form=s.batches[a[0]]["name"]["form"] != FORM, context_of_another_form=len(ctx) != 32)
        s.got["other", a], pub = True, s.batches[a[0]]["public"][a[1]]
        ch = pick(mu_of(ctx, msg), pub["w"].tobytes(), pub["order"].tobytes())
        return dict(ct=ch[2], z=(s.own(a)["y"] + cs(ch[3], s.share)) % Q if s.net.F.value(a, ch[4])[1] else None)

    @step("a")
    def post(s, a):
        s.holds(s.has(a))
        return s.send("hashes", a, s.hashes.setdefault((a, s.i), [s.seed_hash(a, s.i, b, s.own(a)["seeds"][b]) for b in (0, 1)]))      # it keeps its own post

    @step("a", "i", "body", "mac")
    def keep(s, a, i, body, mac):
        s.need(link_of_hashes=s.linked(i, mac, "hashes", a, body))
        s.holds(len(body) == 2 and (a, i) not in s.hashes)
        s.hashes[a, i] = body
        return True

    @step("a")
    def speak(s, a):
        s.holds(s.has(a))
        table, keys = garble(s.d, a, s.i, s.batches[a[0]]["dc"][:, :, 0], s.own(a)["xc"][:, :, 0])
        vals = [plus(r, cover(s.d, a, s.i, k, keys[k])) for k, r in enumerate(s.own(a)["R"])]
        return s.rooted(a, table, vals)

    def rooted(s, a, table, vals):
        path = [H(table)] + [H(v) for v in vals]
        return dict(table=table, vals=vals, path=path, sig=s.net.sign(s.id[0], s.named("post", a), H(path)))

    def on_root(s, a, g, p): return len(p["path"]) == s.d.G + 1 and (s.signed(g, p["sig"], s.named("post", a), H(p["path"])) or not s.keeps("signed post"))

    @step("a", "posts")
    def add(s, a, posts):
        Sp = s.d.speakers(a)
        s.holds(s.i == s.d.adder(a) and tuple(posts) == Sp and all(s.on_root(a, g, p) and len(p["vals"]) == s.d.G and all(elems(v, s.d.f + 1) for v in p["vals"]) for g, p in posts.items()))
        s.need(paths_at_the_adder=all([H(v) for v in p["vals"]] == p["path"][1:] for p in posts.values()))
        sums, roots = [at({g: posts[g]["vals"][k] for g in Sp}, 0) for k in range(s.d.G)], [H(posts[g]["path"]) for g in Sp]
        return dict(sums=sums, roots=roots, sig=s.net.sign(s.id[0], s.named("sum", a), roots if s.uses("sum names the roots") else None, sums))

    @step("a", "g", "table", "path", "sig")
    def store_table(s, a, g, table, path, sig):
        s.holds(g in s.d.speakers(a) and (a, g) not in s.tables and s.on_root(a, g, dict(path=path, sig=sig)) and H(table) == path[0])
        s.tables[a, g] = table, H(path)
        return True

    @step("a", "sums", "roots", "sig")
    def store_sums(s, a, sums, roots, sig):
        s.holds(a not in s.sums and len(sums) == s.d.G and all((a, g) in s.tables for g in s.d.speakers(a)))
        s.need(signed_sum=s.signed(s.d.adder(a), sig, s.named("sum", a), roots if s.uses("sum names the roots") else None, sums), sum_names_the_roots=roots == [s.tables[a, g][1] for g in s.d.speakers(a)])
        s.sums[a] = sums
        return True

    @step("block")
    def take_block(s, block):
        s.holds(block.keys() == BLOCK)
        return s.blocks.setdefault(s.digest(block), block) and True

    def matches(s, a, b, poly, handed=None):
        """The number of hashes for the bit b that a polynomial meets. handed holds hashes from a message, for a step that reads them there."""
        hs = handed or {j: s.hashes[a, j] for j in s.d.all if (a, j) in s.hashes}
        return sum(s.seed_hash(a, j, b, ev(poly, j)) == h[b] for j, h in hs.items())

    def record(s, r, term, before, more=0):
        d = s.d
        if r["kind"] == "clean":
            s.holds(d.opt.get("clean"))
            good = [x for x in r["sigs"] if s.signed(x[0], x[1], *s.null((term, r["view"]), True))]
            return s.holds(s.count(good, "marks") >= (d.T if s.keeps("T marks") else d.T - 1), "T marks")
        b = next((b for b in before if b["view"] == r["view"]), None)
        s.holds(b and b["list"] and r["kind"] in ("accept", "none"))
        if r["kind"] == "accept":
            s.need(position_of_a_record=r["at"] in range(1, d.K + 1), length_of_a_recorded_row=elems(r["sigma"], d.f + 1))
            a = b["list"]["atts"][r["at"] - 1]      # with no test of the position, 0 reads the last attempt
            s.need(attempt_of_a_record=r.get("att", a) == a)
            a, handed, bits = r.get("att", a), None if s.keeps("kept hashes in a record") else r.get("hashes"), (1,) if s.keeps("bit") else (0, 1)
            if s.keeps("no vote without hashes") or any((a, j) in s.hashes for j in d.all):
                s.need(hashes_of_a_record=lambda: max(s.matches(a, x, r["sigma"], handed) for x in bits) >= d.f + s.keeps("f + 1 hashes") + more)

    @step("block", "view", "parent?")
    def notarize(s, block, view, parent=None):
        d, u, again, old = s.d, view, parent is not None, block["view"] < view[1]
        s.holds(block.keys() == BLOCK and block["term"] == u[0] and u in s.shares)
        prop, j = s.proposal(block, u, parent if again else None), s.journal.setdefault(u, {})
        if j.get("notarize") == prop:
            return j["vote"]
        s.need(floor=u >= s.floor, one_block="notarize" not in j, no_vote_after_a_mark=not j.get("mark"))
        s.need(view_of_the_block=again or block["view"] == u[1], view_in_a_repeat=old or not again)
        old = old or again and not s.uses("name at each step")
        pv, pd = (parent, prop[3]) if again else block["parent"]
        up = s.blocks.get(pd)
        s.holds(s.corrupt or (pv == 0 and pd == H("origin", u[0]) or s.certs.get((u[0], pv)) == pd and up) and all((u[0], x) in s.nulls for x in range(pv + 1, u[1])) and pv < u[1])
        s.holds(s.corrupt or (block["height"] == d.last if again else block["height"] == (up["height"] + 1 if pv else 1) <= d.last))
        L, before = s.listed(block, prop), s.ancestors(block)
        if L and not old:
            st = s.start(u[1], s.chain(u[0]) if s.keeps("final chain") else before)
            s.need(start_is_defined=st is not None, start=st is None or block["start"] == st, lane=L["lane"] == u[1] % d.D, places=L["places"] == list(range(block["start"], block["start"] + d.K)))
            s.holds(len(L["atts"]) == len(L["places"]) == d.K)
        for r in block["records"] if not old and not s.corrupt else ():
            s.record(r, u[0], before)
        if L and not old and d.opt.get("marks"):
            s.need(holds_the_batches=all(s.has(a) for a in L["atts"]), marks_in_place=all(s.placed(u, L, a, x) for a, x in zip(L["atts"], L["places"]) if s.has(a)), marks=not any(a in s.marks for a in L["atts"]))
        sh = s.shares[u]
        s.need(first_share_once=0 not in sh[3])
        if L and not old and d.opt.get("marks"):
            s.marks.update({a: u for a in L["atts"]})
            s.lists[u] = L["atts"]
        sh[3].add(0)
        s.blocks.setdefault(prop[3], block)
        s.keys.setdefault(u, [c[:1] for c in sh[0]["cols"]])
        v, th = lock(d, sh[0], s.seed, s.i, s.first(prop), np.zeros(0, np.uint8)), s.token_hash(u, s.i, sh[2]["cols"][0][0])
        j["notarize"], j["vote"] = prop, s.send("notarize", u, v | dict(th=th, sig=s.net.sign(s.id[0], "notarize", prop, v["chk"], th)))
        return j["vote"]

    def placed(s, u, L, a, x): name = s.batches[a[0]]["name"]; return (name["term"], name["lane"], name["first"] + a[1]) == (u[0], L["lane"], x)

    @step("view", "pos", "sigma", "att?")
    def reclaim(s, view, pos, sigma, att=None):
        """The option with marks: a shown accept frees the later attempts of the list."""
        s.holds(view in s.lists and elems(sigma, s.d.f + 1))
        s.need(position_to_free=pos in range(1, s.d.K + 1))
        atts = s.lists[view]
        a = atts[pos - 1] if att is None or s.keeps("attempt to free") else att      # with no test of the position, 0 reads the last attempt
        s.need(free_on_a_test=s.matches(a, 1, sigma) > s.d.f, free_once=view not in s.freed)
        s.freed.add(view)
        [s.marks.pop(a, 0) for a in atts[pos:]]
        return True

    @step("view", "clean")
    def nullify(s, view, clean):
        j = s.journal.setdefault(view, {})
        s.need(floor=view >= s.floor, no_nullify_after_finalize="finalize" not in j, no_mark_after_a_vote=not clean or "notarize" not in j)
        j["nullify"], j["mark"] = True, clean or j.get("mark")
        return (s.i, s.net.sign(s.id[0], *s.null(view, clean)), clean)

    @step("view", "sigs")
    def take_nullification(s, view, sigs):
        s.holds(s.count([x for x in sigs if s.signed(x[0], x[1], *s.null(view, x[2]))], "in a nullification") >= s.d.T)
        s.nulls.add(view)
        return True

    def signers(s, prop, phi, sigs): return [x for x in sigs if s.signed(x[0], x[3], "notarize", prop, check(s.first(prop), x[1], x[0], ev(phi, x[0])), x[2])]

    @step("prop", "phi", "sigs")
    def take_notarization(s, prop, phi, sigs):
        u, d1 = prop[:2], s.first(prop)
        s.holds(prop[3] in s.blocks)
        s.need(degree_of_phi=len(phi) == s.d.f + 1, form_of_phi=elems(phi, len(phi)), T_signatures=lambda: s.count(s.signers(prop, phi, sigs), "in a notarization") >= s.d.T)
        if u in s.shares and 0 not in s.shares[u][3]:
            s.keys.setdefault(u, [c[:1] for c in s.shares[u][0]["cols"]])
        s.need(own_key=u not in s.keys or mix(d1, s.keys[u])[0] == ev(phi, s.i))
        s.certs[u], s.notar[u] = prop[3], dict(prop=prop, phi=phi, sigs=s.signers(prop, phi, sigs), d2=s.second(d1, phi), own=u in s.keys or not s.keeps("no bodies without the key"))
        return True

    def attempts(s, u):
        """The listed attempts, with None for an attempt that this party does not hold for this epoch at its place."""
        n = s.notar[u]
        L, out = s.listed(s.blocks[n["prop"][3]], n["prop"]), []
        for a, place in zip(L["atts"], L["places"]) if L else ():
            name = s.has(a) and s.batches[a[0]]["name"]
            good = name and (name["term"] == u[0] or not s.keeps("epoch of the batch")) and ((name["lane"], name["first"] + a[1]) == (L["lane"], place) or not s.keeps("place of the attempt"))
            out.append(a if good else None)
        return out

    def chosen(s, u, a, mu=None, w=None, skip=0):
        n, pub = s.notar[u], s.batches[a[0]]["public"][a[1]]
        mu = mu_of(s.salt(n["phi"]), repr(n["prop"]).encode()) if mu is None or s.keeps("mu") else mu
        return pick(mu, (pub["w"] if w is None or s.keeps("w") else w).tobytes(), pub["order"].tobytes(), skip if skip and not s.keeps("first pick") else 0)

    def point(s, a, ch): return (s.own(a)["o"] @ ch[4] + rounded(ch[4], s.batches[a[0]]["public"][a[1]]["fr"])) % s.d.pr

    def bodies(s, u, **copies):
        """The second lock on K bodies, or None."""
        d, n, atts, xs, seeds = s.d, s.notar[u], s.attempts(u), [], []
        if not atts or not n["own"] or None in atts and s.uses("all attempts or none"):
            return None
        s.need(second_share_once=1 not in s.shares[u][3])
        for m, a in enumerate(atts, 1):
            if a is None:
                xs.append(0 * d.mods)
                continue
            ch, o = s.chosen(u, a, **copies), s.own(a)
            v = s.point(a, ch)
            lam, z = s.batches[a[0]]["dr"] * v[:, None, None] + o["xr"], o["y"] + cs(ch[3], s.share) + s.veil(n["d2"], m, s.i, o["seeds"][1])
            xs.append((np.r_[v, lam.ravel(), z.ravel()] + s.key(n["d2"], m, s.i, seeds)) % d.mods)
            seeds.append(o["seeds"][0])
            s.net.used.append((u, a, s.i, ch[2], s.corrupt))
        return s.wrap(u, xs)

    def wrap(s, u, xs):
        d, d2 = s.d, s.notar[u]["d2"]
        raw = np.frombuffer(np.r_[[x[:d.n] for x in xs]].astype(np.uint32).tobytes() + np.r_[[x[d.n:] for x in xs]].astype(np.uint32).tobytes(), np.uint8)
        v = lock(d, s.shares[u][1], s.seed, s.i, d2, raw)
        v["ct"] = raw ^ s.shut(d2, v["salt"], s.i, mix(d2, s.shares[u][1]["cols"])[0], len(raw))
        s.shares[u][3].add(1)
        return v

    def token(s, u):
        sh, dg = s.shares[u][2], H("token", u)
        salt = flow(16, "salt", s.seed, s.i, dg)
        return dict(row=sh["rows"][0], salt=salt, tags=[tag(dg, salt, s.i, j, ev(sh["cols"][0], j)) for j in s.d.all])

    def votes(s, u, lk, tok):
        part = lk and lk | dict(ct=lk["ct"][:4 * s.d.K * s.d.n])
        return dict(full=s.send("finalize", u, dict(lock=lk, token=tok)), part=s.send("finalize", u, dict(lock=part, token=tok)))

    @step("view", "mu?", "w?", "skip?")
    def finalize(s, view, **copies):
        s.holds(view in s.notar and view in s.shares)
        j = s.journal.setdefault(view, {})
        if "finalize" in j and s.uses("one finalize"):
            return j["finalize"]
        s.need(floor=view >= s.floor, no_finalize_after_nullify="nullify" not in j)
        j["finalize"] = s.votes(view, s.bodies(view, **copies), s.token(view))
        return j["finalize"]

    @step("view")
    def late(s, view):
        s.holds(view in s.notar and view in s.shares)
        s.need(late_only_if_final=s.notar[view]["prop"][3] in s.final)
        lk = s.bodies(view)
        s.holds(lk)
        return s.votes(view, lk, None if s.keeps("no late token") else s.token(view))

    @step("prop", "sig?", "salt?", "phi?", "sigs?", "token?")
    def take_final(s, prop, sig=None, salt=None, phi=None, sigs=None, token=None):
        d = s.d
        s.holds(prop[3] in s.blocks and s.blocks[prop[3]]["term"] == prop[0])
        if sig is not None:
            s.need(verify=len(salt) == 32 and verified(repr(prop).encode(), sig, salt))
        else:
            s.holds(elems(phi, d.f + 1) and elems(token, d.f + 1))
            good = s.signers(prop, phi, sigs) if s.keeps("checks beside a token") else [x for x in sigs if s.signed(x[0], x[3], "notarize", prop, x[4] if x[4:] else check(s.first(prop), x[1], x[0], ev(phi, x[0])), x[2])]
            s.need(T_signatures_beside_a_token=s.count(good, "beside a token") >= d.T)
            s.holds(s.count([x for x in good if x[2] == s.token_hash(prop[:2], x[0], ev(token, x[0]))], "beside a token") >= d.f + s.keeps("f + 1 token hashes"), "f + 1 token hashes")
        line = [s.digest(b) for b in s.ancestors(s.blocks[prop[3]])] + [prop[3]]
        mine = [s.digest(b) for b in s.chain(prop[0], True)]
        s.holds(len(line) == s.blocks[prop[3]]["height"] and (line[:len(mine)] == mine or mine[:len(line)] == line))
        s.final += line[len(mine):]
        if not s.uses("whole chain"):      # a finalization as a floor: ancestors count only once their own finalizations come
            s.whole = getattr(s, "whole", set()) | {prop[3]}
        s.certs.setdefault(prop[:2], prop[3])
        s.floor = max(s.floor, prop[:2]) if s.uses("cut never falls") else prop[:2]
        s.marks = {a: u for a, u in s.marks.items() if u >= s.floor or s.uses("cut keeps marks")}
        s.journal = {u: j for u, j in s.journal.items() if u >= s.floor}
        return True
