"""Old places, candidates, lasting keys and the dealer of a first record for enrol_forms_inputs.py. What a party keeps over a restart lies in disk."""
from _enrol_forms_board import *


def deal_first(n, F, d, key, known=False):
    """A dealer of a first record. Gives the record and what each place is handed."""
    seed, K, A = n.rng.bytes(32), khash(n, d), matrices()
    known and n.tell(seed)
    c = np.concatenate([key[:, None], n.vals(seed, (M, small(d) - 1), "sharing")], 1)
    hand, entries = {}, {}
    for j in range(1, len(d["keys"]) + 1):
        secret, lab = n.F(seed, "first", j), ("first", K, H(seed), j)
        if F["kind"] == "tags" and n.anyone.keeps("first record lists tags"):
            r = shorts(n.anyone, secret, lab)
            pad, root, own = pad_of(r, A), dict(tag=tag_of(r, A), A=A), {0: r}
        else:
            rows, at_ = pad_tree(n, secret, lab, F)
            pad, root, own = rows[:, 0], dict(root=at_, label=lab, block=None, pin=None), {at_: (table(rows), n.F(secret, "salts", lab))}
        entries[j], hand[j] = dict(off=at(c, j) - pad, roots=[dict(root, mu=1, dealer=0)]), dict(share=at(c, j), own=own)
    return n.show(dict(K=K, T=d["T"], L={}, heads=[H(seed)], entries=entries) | degree_of(d)), hand


class Machine(Party):
    def __init__(s, net, name, F, corrupt=False): super().__init__(net, name, corrupt); s.F, s.disk, s.mem, s.lie = F, {}, {}, {}
    def restart(s): s.mem = {}
    def does(s, rule): return s.keeps(rule) or s.corrupt          # a cheater forms values as the rules say, but for its lies
    me = property(lambda s: s.net.anyone if s.corrupt else s)
    def read(s): s.net.show(s.disk), s.net.show(s.mem)
    def sign(s, x): return dict(x, sig=s.net.sign(s.disk["sk"], x))
    def hedged(s, c): x = s.fresh(); return dict(c, sig=(x, s.net.sign(s.disk["sk"], x, accusal(s.net, c))))          # a signature on fresh bytes, as ML-DSA makes it
    def keys(s): (dk, ek), (sk, vk) = s.net.pair("kem"), s.net.pair("sig"); s.disk.update(dk=dk, ek=ek, sk=sk, vk=vk); return ek, vk


class Place(Machine):
    def hold(s, d, rec, j, share, own, seed, keys, complaints=()):
        s.disk = dict(keys, d=d, rec=rec, j=j, share=share, own=own, seed=seed, complaints=list(complaints), last=None, note=None)
        return s

    def sees(s, view):
        must(alive=s.disk)
        R = read(s.me, s.disk["d"], s.disk["rec"], s.F, view)
        must(open=s.corrupt or not R["out"] and not R["mark"])
        return R

    def would(s, view, x, word):
        """The rows approve and repeat."""
        R, D = s.sees(view), s.disk
        name_test(s, x, R["kept"], D["rec"]["K"], rname(D["rec"]), s.F)
        must(above=not R["live"] or x["o"] > R["live"]["o"], word=D["last"] == x or word == x and (not D["last"] or x["o"] > D["last"]["o"]))

    @step("view", "naming", "word")
    def approve(s, view, naming, word):
        s.corrupt or s.would(view, naming, word)
        s.disk["last"] = naming
        return s.sign(dict(kind="approval", j=s.disk["j"], naming=naming))

    @step("view", "block", "word", "root?")
    def vote(s, view, block, word, root=None):
        mine = [x for x in block["namings"] if x["K"] == s.disk["rec"]["K"]]
        s.need(one_naming_in_a_block=len(mine) <= 1)
        if mine:
            s.keeps("vote by the row approve") and s.would(view, mine[0], word)
            (s.disk if s.does("store before the vote") else s.mem)["last"] = mine[0]
        return s.disk["j"], s.disk["vk"], s.net.sign(s.disk["sk"], vote_string(s.net, s.disk["rec"]["K"], H(block) if s.keeps("voter forms the hash") or not root else root))

    def mine(s):
        """The own complaints as signed bytes. With the rule dropped the signatures live in memory only, so a restart makes new ones."""
        return s.disk["complaints"] if s.does("complaint keeps its signature") else s.mem.setdefault("signed", [s.hedged(c) for c in s.disk["complaints"]])

    @step("view")
    def complain(s, view):
        R = s.sees(view)
        return [c for c in s.mine() if H(c) not in R["complaints"]]

    @step("view")
    def erase(s, view):
        R = read(s, s.disk["d"], s.disk["rec"], s.F, view)
        must(over=R["out"] or R["mark"])
        s.disk, s.mem = {}, {}
        return True

    def successor(s, o):
        D, n = s.disk, s.net
        lab = "succ", D["ek"], rname(D["rec"]), D["j"], o
        W = np.concatenate([(D["share"] + s.lie.get("shift", 0))[:, None], n.vals(D["seed"], (M, 2 * s.F["t"] + 1), "succ", lab)], 1)
        mask = n.vals(D["seed"], (top(s.F) + 1 - (0 if s.does("mask grows") or not s.F["lasting"] else LP),), "mask", lab)
        salt = n.F(D["seed"], "salts", lab)
        return lab, table(W), salt, n.tree(lab, table(W), salt), table(mask), n.tree(("mask",) + lab, table(mask), salt)

    def target(s, view, naming, word):
        """The waits of the step deal. Gives the reading, the naming and the pointer."""
        R, note = s.sees(view), s.disk["note"]
        x = s.lie.get("naming") or (naming if s.F["approve"] == "one" else R["live"])
        if s.F["approve"] == "one" and not s.corrupt:
            s.need(word_at_this_place=word == x)
            name_test(s, x, R["kept"], s.disk["rec"]["K"], rname(s.disk["rec"]), s.F)
            must(above=not R["live"] or x["o"] > R["live"]["o"] or s.keeps("deals on the live naming") and x == R["live"])
        if note and note["hash"] is None:
            return R, note["naming"], note["pointer"]
        must(live=x, rises=s.corrupt or not note or x["o"] > note["naming"]["o"], stands=s.corrupt or not note or note["hash"] in R["stand"])
        s.need(waits_for_complaints=all(H(c) in R["complaints"] for c in s.mine()))
        return R, x, (note["hash"], note["naming"]["o"]) if note and s.F["kind"] != "tags" else None

    def build(s, R, x, pointer, acks, later):
        n, D, F, lie, t = s.net, s.disk, s.F, s.lie, s.F["t"]
        j, o, K, source, N, tags = D["j"], x["o"], D["rec"]["K"], rname(D["rec"]), len(x["entries"]), F["kind"] == "tags"
        O, rows, salts, parts, post = set(lie.get("O", ())), {}, {}, {}, {}
        for k, e in enumerate(x["entries"], 1):
            if e[0] == "lasting" and s.does("seals a lasting entry"):
                ek = e[1] if s.does("key from the naming") else later.get(k, e[1])
                must(seals=n.wellformed(ek))
                rows[k], salts[k], parts[k] = seal(s.me, D["seed"], (source, nhash(n, x), j, k), ek, lie.get("start", int(n.rng.integers(1000))), lie.get("seal", {}).get(k, {}))
            elif e[0] == "post" and R["kept"][e[1]]["cts"][j]:
                p = post[k] = R["kept"][e[1]]
                lab = pair(K, p, j, o)
                secret = n.F(n.decaps(D["dk"], p["cts"][j]), lab)
                if tags:
                    A = matrices() if n.anyone.keeps("matrices formed") else p.get("A") or matrices()
                    rows[k], salts[k] = shorts(s, secret, lab) + lie.get("wit", {}).get(k, 0), A
                    fits = same(tag_of(rows[k], A), p.get("tags", {}).get(o, {}).get(j)) or "wit" in lie or not s.does("tags compared")
                else:
                    (rows[k], root), salts[k] = pad_tree(n, secret, lab, F), n.F(secret, "salts", lab)
                    fits = p["roots"][o] and root == p["roots"][o][j] and (F["kind"] == "ack" or p["pins"][o] and p["pins"][o][j] == value(rows[k], pin_of(K, p, j, o)))
                O |= set() if fits else {k}
            else:
                O.add(k)
        must(opens=s.corrupt or len(O) < (small(x) if s.keeps("open bound at a dealer") else x["T"]))
        used = {k: r + lie.get("copy", {}).get(k, 0) for k, r in rows.items() if k not in O or k in lie.get("keep", ())}
        pad = lambda k: (pad_of(used[k], salts[k]) if tags else used[k][:, 0]) if k in used else zeros(M)
        lam, share = lagrange(base_of(s.me, x), N), D["share"] + lie.get("shift", 0)
        r = dict(offsets={k: share * l[0] + sum((pad(b) * l[b] for b in l if b), zeros(M)) - pad(k) + lie.get("offset", {}).get(k, 0) for k, l in lam.items()})
        named = lie.get("complaints", [] if pointer else s.mine())
        h = dict(kind="deal", source=source, naming=lie.get("hash") or nhash(n, x), j=j, pointer=pointer and pointer[0], complaints=[H(c) for c in named], O=[k in O for k in range(1, N + 1)])
        r |= {k: lie[k] for k in ("point", "keys", "tags", "own") if k in lie} | ({"naming": x} if F["approve"] == "one" else {})
        entry = D["rec"]["entries"][j]
        if tags:
            st = statement(h, r)
            old = [(D["own"][y["dealer"]] + lie.get("old", {}).get(i, 0), y) for i, y in enumerate(y for y in entry["roots"] if "tag" in y)]
            seed = D["seed"] if s.does("tree from the seed") else s.fresh()
            lab, draw = ("tags", D["ek"], H(st)), lambda shape, use: n.vals(seed, shape, use, H(st) if s.does("tree reads the statement") else (source, j))
            W = [table(np.concatenate([v[..., None], draw((M, 4, t), ("blind", i))], -1)) for i, v in [(("old", y["dealer"]), v) for v, y in old] + [(("new", o, k), used[k]) for k in sorted(used)]]
            W = W[len(old):] + W[:len(old)]
            for k, v in lie.get("high", {}).items():
                W[sorted(used).index(k)] = W[sorted(used).index(k)] + v[..., None] * np.array([(x - 1) * (x - 2) * (x - 3) * inv(-6) for x in POINTS], object)
            first = [(D["own"][y["root"]][0], y["mu"]) for y in entry["roots"] if "root" in y]
            size = len(POINTS) if "high" in lie else 2 * t + 2 if first else t + 1
            m1, m2 = draw((size,), "near"), draw((size,), "sum") * np.array([0] + [s.does("mask of the linear test")] * (size - 1), object)
            sums = lambda w: tag_sums(w, {k: (W[i], lie.get("tags", {}).get(k, post[k]["tags"][o][j]), salts[k]) for i, k in enumerate(sorted(used))},
                                      [(W[len(used) + i], lie.get("own", {}).get(i, y["tag"]), y["A"], y["mu"]) for i, (v, y) in enumerate(old)], entry["off"], first, lam, r["offsets"])
            if lie.get("fit"):
                _, lin, aim = sums(H(st, 0))
                m2[0] = aim - through(POINTS[:size], list(lin[:size]), 0)
            words, salt = np.concatenate([np.array(W).reshape(-1, len(POINTS)), [table(m1), table(m2)]]), n.F(seed, "salts", H(st))
            r["root"] = n.tree(lab, words, salt)
            w = H(st, r["root"] if n.anyone.keeps("weights hash the root") else 0)
            near, lin, aim = sums(w)
            r["U"], r["V"] = (words[-2] + near)[:size], (words[-1] + lin)[:size]
            J = pick(t, len(POINTS), w, r["U"], r["V"])
            r["cols"] = n.opening(r["root"], J, salt)
            r |= {"first": n.opening(y["root"], J, D["own"][y["root"]][1]) for y in entry["roots"] if "root" in y}
            return dict(h, rest=H(r)), r, None
        lab, W, salt, r["succ"], mask, r["mask"] = s.successor(o)
        more = {k: seal(s.me, s.fresh(), (source, h["naming"], j, k), ek)[2] for k, ek in lie.get("extra", {}).items()}          # sealed parts that no verifier reads
        [p.pop("seen") for p in more.values()]
        r["sealed"], extra, fp = parts | more, (0, 0), None
        st, sp = statement(h, r), point("succ", lab, r["succ"], r["mask"])
        r["y"] = through(POINTS, list(mix(W, sp[0])), sp[1])
        pts = {k: seal_point(s, (source, h["naming"], j, k), p["root"], p["cor"], *p.pop("seen")) for k, p in parts.items()}
        pins = {k: pts[k] + (p["y"],) if n.anyone.keeps("quotient of a sealed tree") else None for k, p in parts.items()}
        if F["kind"] == "ack":
            vsalt = n.F(D["seed"], "copies", H(st)) if s.does("salts of copies from the seed") else s.mem.setdefault("salt", s.fresh())
            r["V"] = n.tree(("copies", D["ek"], H(st)), np.array([table(used[k]) for k in sorted(used)]), vsalt)
            pt = point("copies", H(st), r["V"])
            r["pins"] = {k: value(rows[k] if k in lie.get("true", ()) else used[k], pt) + lie.get("pin", {}).get(k, 0) for k in used}
            if "solve" in lie:
                r["point"] = lie["solve"](r["pins"], used, rows)
            "absorb" in lie and lie["absorb"](r, st, pt, used, lam)
            fp = first_post(n, h, st, r["V"], r["pins"])
            r["acks"] = {k: a for k, a in acks.items() if k in post and (k not in O or not s.does("drops acks of the open set")) and (not s.keeps("dealer tests acks") or n.valid(post[k]["vk"], a, ack_string(n, fp)))}
            extra, pins = (fp, sorted(r["acks"])), {k: r.get("point", pt) + (r["pins"][k],) if n.anyone.keeps("quotient if signed" if k in r["acks"] else "quotient if opened") else None for k in used}
        else:
            pins |= {k: pin_of(K, post[k], j, o) for k in used if k in post}
        if pointer:
            l0, W0, s0, root0, _, m0 = s.successor(pointer[1])
            p0 = point("succ", l0, root0, m0)
            own, off, have = [dict(root=root0, block=None, mu=1, pin=p0 + (through(POINTS, list(mix(W0, p0[0])), p0[1]),))], zeros(M), {root0: (W0, s0)}
        else:
            gone = {c["deal"]["header"]["j"] for c in named if c["place"] == j}
            own, off, have = [y for y in entry["roots"] if y["dealer"] not in gone], entry["off"], D["own"]
        off = off + sum((complaint_pad(n.anyone, D["d"], c) * D["rec"]["L"][c["deal"]["header"]["j"]] for c in named), zeros(M))
        must(own=all(y["root"] in have for y in own))
        w = weights_of(n, st, r["y"], *extra, {k: (pts[k], p["y"]) for k, p in parts.items()})
        mine = [(have[y["root"]][0] if y["block"] is None else have[y["root"]][0][y["block"]], y["mu"], y["pin"]) for y in own]
        trees = {k: used.get(k, rows[k]) for k in sorted(set(used) | set(parts))}
        r["U"] = (mask + combination(w, off, mine, {k: (table(v), pins[k]) for k, v in trees.items()}, (W, sp + (r["y"],)), lam, r["offsets"], O & set(parts)))[:top(F) + 1]
        J = pick(t, len(POINTS), w, r["U"])
        r["cols"] = {y["root"]: n.opening(y["root"], J, have[y["root"]][1]) for y in own} | {"succ": n.opening(r["succ"], J, salt)} | ({"V": n.opening(r["V"], J, vsalt)} if fp else {})
        for k in trees:
            if (k not in O or k in parts) and k not in r.get("acks", ()) and k not in lie.get("skip", ()) and (root := parts[k]["root"] if k in parts else post[k]["roots"][o][j]) in n.words:
                r["cols"][k] = n.opening(root, J, salts[k])
        return dict(h, rest=H(r)), r, fp

    @step("view")
    def first(s, view):
        must(form=s.F["kind"] == "ack")
        R, x, pointer = s.target(view, None, None)
        fp = s.sign(s.build(R, x, pointer, {}, {})[2])
        where = s.disk if s.does("first post noted") else s.mem
        must(same=s.corrupt or not where.get("note") or where["note"]["hash"] or where["note"]["first"] == fp)
        where["note"] = dict(naming=x, pointer=pointer, hash=None, first=fp)
        return fp

    @step("view", "acks?", "timer?", "naming?", "word?", "later?")
    def deal(s, view, acks={}, timer=True, naming=None, word=None, later={}):
        R, x, pointer = s.target(view, naming, word)
        h, r, fp = s.build(R, x, pointer, acks, later)
        if fp and not s.corrupt:
            note = s.mem.get("note") or s.disk["note"]
            must(first=note and note["hash"] is None and body(note["first"]) == body(s.sign(fp)), waited=timer and s.keeps("stops waiting") or len(r["acks"]) + sum(h["O"]) == len(h["O"]))
        item = dict(header=h, rest=r, sig=s.net.sign(s.disk["sk"], h))
        s.disk["note"], s.mem["note"] = dict(naming=x, pointer=pointer, hash=H(h), whole=item if s.does("whole deal noted") else None), None
        return item

    @step("view", "acks?")
    def repeat(s, view, acks={}):
        R, note = s.sees(view), s.disk["note"]
        must(due=note and note["hash"] and note["hash"] not in R["stand"])
        if note["whole"] and (s.F["kind"] == "ack" or s.F["lasting"]):
            return note["whole"]
        h, r, _ = s.build(R, note["naming"], note["pointer"], acks, {})
        must(same=H(h) == note["hash"])
        return dict(header=h, rest=r, sig=s.net.sign(s.disk["sk"], h))


class Candidate(Machine):
    holder = None

    @step("d", "orders", "A?")
    def enrol(s, d, orders, A=None):
        n, F, D = s.net, s.F, s.disk
        ek, vk = s.keys()
        K, coins, A = khash(n, d), s.fresh(), matrices() if s.does("matrices formed") else A or matrices()
        kem = {j: n.encaps(e, n.F(coins, j)) if n.wellformed(e) else None for j, (e, _) in enumerate(d["keys"], 1)}
        p = dict(kind="enrol", K=K, form=F, ek=ek, vk=vk, cts={j: x and x[0] for j, x in kem.items()}, roots={}, all={}, pins={}, tags={}, A=A)
        D.update(K=K, seed=s.fresh(), ss={j: x and x[1] for j, x in kem.items()}, A=A, post=p)
        for o in orders:
            rows = {j: s.rows(j, o) for j in kem}
            if F["kind"] == "tags":
                p["roots"][o], p["tags"][o] = None, {j: tag_of(r, A) + s.lie.get("tag", {}).get(j, 0) for j, r in rows.items()}
                continue
            p["roots"][o] = {j: pad_tree(n, n.F(D["ss"][j], pair(K, p, j, o)), pair(K, p, j, o), F)[1] if kem[j] and j not in s.lie.get("junk", ()) else b"" for j in kem}
            p["all"][o], p["pins"][o] = n.tree(("all", K, vk, ek, o), *s.all(o)), {j: 0 for j in kem}
            p["pins"][o] = {j: value(rows[j], pin_of(K, p, j, o)) for j in kem} if F["kind"] == "linked" else None
        D["post"] = s.sign(p)
        return D["post"]

    def rows(s, j, o):
        D = s.disk
        lab = pair(D["K"], D, j, o)
        return zeros(M, 2 * s.F["t"] + 2) if not D["ss"][j] else (shorts(s, s.net.F(D["ss"][j], lab), lab) if s.F["kind"] == "tags" else rows_of(s.net, s.net.F(D["ss"][j], lab), lab, s.F))

    def all(s, o): return np.array([table(s.rows(j, o)) for j in sorted(s.disk["ss"])]), s.net.F(s.disk["seed"], "all", o)

    def sees(s, view, d, rec):
        must(alive=s.disk, K=khash(s.net, d) == s.disk["K"])
        return read(s.me, d, rec, s.F, view)

    @step("view", "d", "rec", "post", "namings", "point?")
    def ack(s, view, d, rec, post, namings, point=None):
        R, n = s.sees(view, d, rec), s.net
        s.need(first_post_signed=signed(n, d["keys"][post["j"] - 1][1], post), naming_approved=post["naming"] in R["approved"] and post["source"] == rname(rec))
        x = {nhash(n, x): x for x in namings}.get(post["naming"])
        must(lists=x and ("post", H(s.disk["post"])) in x["entries"])
        k = x["entries"].index(("post", H(s.disk["post"]))) + 1
        pt = globals()["point"]("copies", post["st"], post["root"]) if s.keeps("point at a candidate") or not point else point
        O = post["O"] or [False] * len(x["entries"])
        must(flags=s.corrupt or len(O) == len(x["entries"]) and not O[k - 1] and k - sum(O[:k]) <= len(post["pins"]))
        s.need(pin_tested=lambda: post["pins"][k - 1 - sum(O[:k])] == value(s.rows(post["j"], x["o"]), pt))
        return n.sign(s.disk["sk"], ack_string(n, body(post)))

    @step("view", "d", "rec", "aside?")
    def step(s, view, d, rec, aside={}):
        must(alive=s.disk, K=khash(s.net, d) == s.disk["K"])
        R, D, me = read(s.me, d, rec, s.F, view, aside), s.disk, ("post", H(s.disk["post"]))
        out, live = R["out"], R["live"]
        if out and not (s.keeps("no mark at a claim") and R["mark"]) and me in out["naming"]["entries"]:
            k, o = out["naming"]["entries"].index(me) + 1, out["naming"]["o"]
            e, tags = out["rec"]["entries"][k], s.F["kind"] == "tags"
            if s.F["kind"] != "ack" or not s.keeps("claim tests pins") or all(y["pin"][2] == value(s.rows(y["dealer"], o), y["pin"]) for y in e["roots"]):
                share = e["off"] + sum(((pad_of(s.rows(y["dealer"], o), D["A"]) if tags else s.rows(y["dealer"], o)[:, 0]) * y["mu"] for y in e["roots"]), zeros(M))
                own = {j: s.rows(j, o) for j in D["ss"]} if tags else {D["post"]["all"][o]: s.all(o)}
                s.holder = Place(s.net, s.name, s.F, s.corrupt).hold(out["desc"], out["rec"], k, share, own, D["seed"], {x: D[x] for x in ("dk", "ek", "sk", "vk")})
        elif not (out or R["mark"] or live and me not in live["entries"] and max(D["post"]["roots"]) <= live["o"]):
            raise Refused("waits")
        s.disk = {}
        return True


class Lasting(Machine):
    def __init__(s, *a):
        super().__init__(*a)
        ek, vk = s.keys()
        s.entry, s.places = ("lasting", ek, vk, s.net.sign(s.disk["sk"], "lasting", ek, vk)), {}
        s.disk["list"] = []

    def place(s, d, rec, *a):
        seed = s.fresh() if s.does("fresh seed") else s.net.F(s.disk["dk"], "seed")
        s.places[rec["K"]] = Place(s.net, s.name, s.F, s.corrupt).hold(d, rec, *a[:3], seed, {x: s.disk[x] for x in ("dk", "ek", "sk", "vk")}, *a[3:])

    def read(s): super().read(), [p.read() for p in s.places.values()]

    @step("d", "rec", "j", "share", "own", "dealer", "word")
    def first(s, d, rec, j, share, own, dealer, word):
        s.need(word_on_the_dealer=dealer == word)
        must(alive=s.disk, fits=rec["K"] == khash(s.net, d) and 1 <= j <= len(d["keys"]) and d["keys"][j - 1] == s.entry[1:3], free=not (rec["K"] in s.places and s.places[rec["K"]].disk))
        s.need(first_record_listed=("first", rec["K"]) not in s.disk["list"])
        s.disk["list"].append(("first", rec["K"]))
        s.place(d, rec, j, share, own)
        return True

    @step("view", "d", "rec", "word")
    def claim(s, view, d, rec, word):
        n, K = s.net, khash(s.net, d)
        must(alive=s.disk)
        s.need(description_has_the_hash=K == word, list_of_claims=word not in s.disk["list"])
        R = read(s.me, d, rec, s.F, view)
        s.need(no_mark_at_a_claim=not R["mark"])
        out = R["out"]
        must(output=out)
        mine = [k for k, e in enumerate(out["naming"]["entries"], 1) if e[0] == "lasting" and e[1] == s.entry[1] and (e[2] == s.entry[2] or not s.does("both keys"))]
        must(listed=mine)
        k, e = mine[0], out["rec"]["entries"][mine[0]]
        share, own, complaints = e["off"], {}, []
        for y in e["roots"]:
            it = out["S"][y["dealer"]]["item"]
            ctx, part = (it["header"]["source"], it["header"]["naming"], y["dealer"], k), it["rest"]["sealed"][k]
            pt, pieces = unseal(s.me, ctx, s.entry[1], part)
            got = {i: n.decaps(s.disk["dk"], x[0]) for i, x in part["shut"].items()}
            fine = [(i, K_) for i, K_ in sorted(got.items()) if good(s.me, ctx, part, pt, i, K_, "at the claim")]
            must(pieces=len(fine) >= LP)
            rows = decode(pieces | {i: piece(s, K_, ctx, i, part["cor"]) for i, K_ in fine[:LP]})
            salts = [x for i, K_ in fine for x in [xor(part["shut"][i][3], cover(s, K_, ctx, i))] if H("tree", y["label"], table(rows), x) == y["root"]]
            share = share + rows[:, 0] * y["mu"]
            if salts and y["dealer"] not in s.lie.get("accuse", {}):
                own[y["root"]] = table(rows), salts[0]
            elif s.does("complains"):
                shown = s.lie.get("accuse", {}).get(y["dealer"], lambda f, p: f[:LP])(fine, part)
                complaints.append(s.accuse(out["rec"]["K"], k, shown, it))
        s.disk["list"].append(word)
        s.place(out["desc"], out["rec"], k, share, own, complaints)
        return True

    def accuse(s, K, k, shown, it): return s.hedged(dict(kind="complaint", K=K, place=k, keys=shown, deal=it))

    @step("views", "words")
    def change(s, views, words):
        """words lists the namings on which the application gave some place its word."""
        open_ = lambda x, R: not (R["out"] or R["mark"] or nhash(s.net, x) in R["approved"] or R["live"] and x["o"] <= R["live"]["o"])
        s.need(description_at_a_change=all(any(khash(s.net, d) == x["K"] for _, d, _ in views) for x in words if s.entry in x["entries"]))
        s.need(no_word_open=not any(open_(x, read(s, d, rec, s.F, v)) for v, d, rec in views for x in words if s.entry in x["entries"] and (x["K"] == khash(s.net, d) or not s.keeps("description at a change"))))
        due = lambda v, d, rec: khash(s.net, d) not in s.disk["list"] and any(s.entry in x["entries"] for R in [read(s, d, rec, s.F, v)] if not R["mark"] for x in ([R["out"]["naming"]] if R["out"] else [R["live"]] * bool(R["live"])))
        s.need(places_erased_first=not any(p.disk for p in s.places.values()), no_claim_due=not any(due(*v) for v in views))
        for p in s.places.values():
            p.disk and p.disk.update(dk=b"", sk=b"")
        s.disk = {}
        return True


class Late(Machine):
    @step("view", "K", "kept")
    def start(s, view, K, kept):
        """A reader that starts after the mark for K forms the new committee."""
        n, mark = s.net, [x for o, x in view if o == "board" and x["K"] == K]
        must(mark=mark)
        x, posts = kept["naming"], kept["posts"]
        s.need(record_has_the_name=rname(kept["rec"]) == mark[0]["name"] and [H(h) for h in kept["heads"]] == kept["rec"]["heads"], headers_name_the_naming=all(h["naming"] == nhash(n, x) for h in kept["heads"]),
               enrolments_have_their_hashes=all(H(posts[e[1]]) == e[1] for e in x["entries"] if e[0] == "post"), committee_fits_the_record=khash(n, made(n, x, posts)) == kept["rec"]["K"])
        return made(n, x, posts)
