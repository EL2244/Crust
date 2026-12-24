"""Places for moulin_chain_inputs.py, with the tests of Table B and of the step that takes a list."""
from _moulin_chain_view import *


class Keys:
    def __init__(k, net, name):
        (k.dk, k.ek), (k.sk, k.lk) = net.pair("kem"), net.pair("sig")
        k.sid, k.name, k.list, k.gone, k.sent = None, name, None, False, 0      # the hash of the setting comes once, when the genesis block stands


def answer_tag(ss, req, to, body): return H("tag", ss, req, to, body)


def answered(net, keys, req, to, body, asker):
    tag = answer_tag(net.decaps(keys.dk, req["ct"]), req, to, body)
    return dict(id=H(req), body=body, tag=tag, asker=asker, proof=net.sign(keys.sk, "answer", H(req), body, tag, asker))


class Place(Viewer):
    def __init__(s, net, I, setting, keys, machine):
        super().__init__(net, keys.name, setting)
        s.I, s.keys, s.machine, s.desc, s.i, s.disk, s.note, s.gone, s.crash = I, keys, machine, None, 0, {}, False, False, False
        s.forget()

    def forget(s):
        s.runs, s.shares, s.ram, s.open, s.cells, s.sheets, s.seen, s.links, s.twice = {}, {}, {}, {}, defaultdict(dict), {}, set(), {}, set()
        s.asked, s.latest, s.newest = 0, {}, {}
        s.rates = {} if s.keeps("rates for each own place") else s.machine.setdefault("rates", {})
        s.claims = defaultdict(list) if s.keeps("claims serve the asker") else s.machine.setdefault("claims", defaultdict(list))

    def alive(s): base(s.desc and not s.keys.gone)

    @step("desc?")
    def take_list(s, desc=None):
        lists = [(s.sid, s.view[h][k]) for h in s.lasts() for k in ("voters", "next") if s.committee(s.view[h][k])] if s.keeps("list in the view") or desc is None else [desc]
        found = [(K, j + 1, l) for K in lists for j, l in enumerate(K[1]) if l[1] == s.keys.ek and (l[2] == s.keys.lk or not s.keeps("both keys")) and (l[0] == s.name or not s.keeps("the name is sought with the keys"))]
        if s.desc or not found:
            return None
        desc, i, line = found[0 if s.keeps("the first list") else -1]
        base(line[0] == s.name)
        s.need(one_list=s.keys.list is None, setting_of_the_keys=s.keys.sid == s.sid)
        s.desc, s.i, s.keys.list = desc, i, desc
        return True

    @step("inv", "side")
    def invite(s, inv, side):
        s.alive()
        own, kind, name = inv[side], inv["kind"], inv["name"]
        base(own and s.keys.ek in [l[1] for l in own[1]] and (side == "old" or kind == "move"))
        s.need(own_list=own == s.desc)
        if kind == "keygen":
            s.need(key_generation_on_the_target=s.tr or own == s.target(), key_generation_before_tr=not s.tr)
        elif kind == "batch":
            base(name in s.disk and s.disk[name]["sheet"]["new"] == own)
            s.need(batch_under_tr=tr_of(s.disk[name]["sheet"]["pk"]) == s.tr)
        else:
            s.need(target=inv["new"] in ({s.target()} if s.keeps("newest target") else s.named()))
            if side == "new":
                s.need(old_side=inv["old"] in (s.named() if not s.keeps("old side has voted") else s.votes() if s.tr else {s.first()}))
            else:
                base(s.disk[name]["sheet"]["new"] == own if name in s.disk else name in s.shares and s.shares[name]["on"] == own)
        held = s.disk.get(name) or s.shares.get(name)
        if side == "old" and kind == "move" and name not in s.disk:
            s.need(shares_in_memory_serve_once=held["lead"] == inv["lead"] and not held["used"])
            held["used"] = True
        nonce = s.fresh()
        s.runs[nonce] = dict(inv=inv, side=side, i=[l[1] for l in own[1]].index(s.keys.ek) + 1, pk=held and (held.get("pk") or held["sheet"]["pk"]))
        return nonce

    @step("nonce", "task")
    def task(s, nonce, task):
        s.alive()
        r = s.runs.get(nonce)
        base(r and "rid" not in r and task["inv"] == r["inv"] and nonce in task["nonces"])
        inv, S, S2, move = r["inv"], task["S"], task["S2"], r["inv"]["kind"] == "move"
        base(rising(S) and rising(S2) and all(0 < x <= len(inv["old"][1]) for x in S) and len(S) >= sizes(inv["old"][1])[0] and r["i"] in (S if r["side"] == "old" else S2))
        base(all(0 < x <= len(inv["new"][1]) for x in S2) and len(S2) >= sizes(inv["new"][1])[0] if move else not S2)
        if move:
            s.need(an_old_party_tests_the_key_of_its_share=r["side"] == "new" or task["pk"] == r["pk"], task_under_tr=not s.tr or tr_of(task["pk"]) == s.tr)
        r["rid"] = H(task)
        s.I.joined[r["rid"]][r["side"], r["i"]] = inv["name"]
        return True

    @step("nonce")
    def result(s, nonce):
        """The end of a key run. A row waits in memory until write."""
        s.alive()
        r = s.runs.get(nonce)
        base(r and r.get("rid") in s.I.out and r["inv"]["kind"] != "batch")
        out = s.I.out[s.runs.pop(nonce)["rid"]].get(r["i"])
        if r["inv"]["kind"] == "keygen":
            s.shares[out["name"]] = dict(out, lead=r["inv"]["lead"], on=r["inv"]["old"], used=False)
        elif r["side"] == "new":
            s.ram[H(out["sheet"])] = out
        return True

    def write(s, rows=None):
        if s.desc and not (s.gone and s.keeps("no write after an erasure")):
            s.disk, s.ram = {**(s.ram if rows is None else rows), **s.disk}, {}

    @step("nonce", "height", "M?", "block?")
    def approve(s, nonce, height, M=None, block=None):
        s.alive()
        r = s.runs.get(nonce)
        base(r and r.get("rid") in s.I.out and r["inv"]["kind"] == "batch")
        s.need(final=height in s.view, due=due(s.setting, height))
        own = framed(s.setting, height, H(s.view.get(height, block)))
        s.I.approved[r["rid"]][r["i"]] = own if s.keeps("message formed") or M is None else M
        return True

    @step("run", "move", "invited", "lead", "sig")
    def channel(s, run, move, invited, lead, sig):
        """An invitation on its channel, as the plays on blame need it. The answer has the form that the invitation asks for."""
        s.alive()
        K = s.target() if move else s.desc; base(0 < lead <= len(K[1]))
        keys = [K[1][lead - 1][2]] if s.keeps("the link key of the coordinator") else [l[2] for x in s.named() for l in x[1] if l[0] == K[1][lead - 1][0]]
        base(run not in s.links and any(s.net.valid(k, sig, "invitation", run, s.i, move, invited) for k in keys))
        s.links[run] = keys, (dsc(K), lead)
        return "keys", len(invited)

    @step("run", "tag", "sig")
    def reply(s, run, tag, sig):
        """A reply inside a run. A false tag brings a complaint."""
        base(any(s.net.valid(k, sig, "reply", run, s.i, tag) for k in s.links.get(run, [()])[0]))
        return ("complaint", tag) if tag != H("true tag", run, s.i) else None

    def askable(s):
        votes, last = s.votes(), s.view[s.lasts()[-1]]
        now = {s.coming(), (s.sid, last["voters"])}
        return [K for K in sorted(s.named(), key=dsc) if K in now or K in votes and s.keeps("asks older committees") and not s.superseded(K)]

    def ask(s, K, j):
        """A request to line j of K. It reads no message."""
        want = s.wanted() if K == s.desc else []
        ct, ss = s.net.encaps(K[1][j - 1][1], s.fresh())
        s.keys.sent += 1      # the order on its links
        req = dict(ct=ct, order=s.keys.sent, on=(dsc(K),) if s.keeps("claims count for the asked line") else tuple(map(dsc, s.askable())), cells=tuple(want), sheets=tuple(n for n in want if n not in s.sheets))
        s.asked += 1
        s.open[H(req)] = (K, j, ss, req, s.asked)
        return s.net.show(dict(req=req, asker=(dsc(s.desc), s.i), proof=s.net.sign(s.keys.sk, "ask", dsc(s.desc), s.i, K[1][j - 1][1], req)))

    @step("req", "asker", "proof")
    def answer(s, req, asker, proof):
        s.alive()
        lists = {dsc((s.sid, s.view[h][k])): s.view[h][k] for h in s.lasts() for k in ("voters", "next")}
        base(asker[0] in lists and 0 < asker[1] <= len(lists[asker[0]]) and dsc(s.desc) in req["on"])
        line, now = lists[asker[0]][asker[1] - 1], s.height()
        s.need(the_link_proves_the_asker=s.net.valid(line[2], proof, "ask", *asker, s.keys.ek, req), a_request_comes_once=(once := (asker * s.keeps("once is counted by asker"), H(req))) not in s.seen,
               no_request_after_a_newer_one=req["order"] >= s.newest.get(asker, 0))
        s.seen.add(once)
        s.newest[asker] = req["order"]
        who = asker if s.keeps("rates by place") else line[0]
        base(s.corrupt or s.rates.get(who, -D) + D // 2 <= now)
        s.rates[who] = now

        def room(*x):
            ok = s.rates.get((who, x), -99) + sizes(s.desc[1])[1] * D <= now
            s.rates[who, x] = now if ok else s.rates[who, x]
            return ok
        rows = s.disk if s.keeps("claims from the disk") else {**s.disk, **s.ram, **{n: dict(sheet=x) for n, x in s.shares.items()}}
        own = [l[1] for l in s.desc[1]]
        u = asker[1] if not s.keeps("cells go to a line of the own list") else line[1] in own and own.index(line[1]) + 1
        mine = line[1] and u and u != s.i
        body = dict(claims=tuple((dsc(s.desc), n, tr_of(x["sheet"]["pk"])) for n, x in rows.items()),
                    sheets={n: s.disk[n]["sheet"] for n in req["sheets"] if n in s.disk and room("sheet", n)},
                    cells={n: s.I.seal(line[1], [at(s.disk[n]["row"], u)]) for n in req["cells"] if mine and n in s.disk and room("cell", n)})
        return answered(s.net, s.keys, req, line[1], body, asker)

    @step("id", "body", "tag", "asker", "proof")
    def take(s, id, body, tag, asker, proof):
        s.alive()
        base(id in s.open)
        K, j, ss, req, order = s.open[id]
        s.need(the_link_proves_the_holder=s.net.valid(K[1][j - 1][2], proof, "answer", id, body, tag, asker), an_answer_names_its_asker=asker == (dsc(s.desc), s.i))
        del s.open[id]
        base(tag == answer_tag(ss, req, s.keys.ek, body) and all(c[0] in req["on"] for c in body["claims"]) and len({c[:2] for c in body["claims"]}) == len(body["claims"]))
        late = order < s.latest.get((K, j), 0) and s.keeps("claims follow the latest request")
        s.latest[K, j] = max(order, s.latest.get((K, j), 0))
        if not late and s.keeps("older claims go"):      # they take the place of the older claims of this line
            s.claims[K][:] = [c for c in s.claims[K] if c[0] != j]
        for d, n, t in () if late else body["claims"]:
            for K2 in [K] if d == dsc(K) else [x for x in s.named() if dsc(x) == d]:
                s.claims[K2] += [(x + 1, n, t) for x, l in enumerate(K2[1]) if l[0] == K[1][j - 1][0]]
        for n, sheet in body["sheets"].items():
            if n in req["sheets"] and (H(sheet) == n or not s.keeps("a sheet hashes to its name")):
                s.sheets.setdefault(n, sheet)
        for n, (ct, (v,)) in body["cells"].items():
            if K == s.desc and n in req["cells"]:
                if j in s.cells[n] and not s.keeps("one cell for each line"):
                    s.twice.add(n)      # the base refuses two cells of one line
                if not s.passes(n, j, s.cells[n].get(j)):
                    s.cells[n][j] = v - s.net.stream(s.net.decaps(s.keys.dk, ct), 1, "pad")[0]
        s.repair()
        s.erase()
        return True

    def counted(s, K, need):
        """Pairs of name and tr with enough claims."""
        got = s.claims[K] + [(s.i, n, tr_of(x["sheet"]["pk"])) for n, x in s.disk.items() if K == s.desc]
        a, b = s.keeps("claims on one name"), s.keeps("claims on one tr")
        lines = lambda n, t: [j for j, m, u in got if (m == n or not a) and (u == t or not b)]
        return sorted((n, t) for n, t in {x[1:] for x in got} if len(set(lines(n, t)) if s.keeps("distinct claimers") else lines(n, t)) >= need)

    def established(s, K):
        T, f = sizes((K if s.keeps("T of the claimed committee") else s.desc)[1])
        return s.counted(K, T if s.keeps("T claims") else f + 1)

    def wanted(s): return sorted({n for n, _ in s.counted(s.desc, sizes(s.desc[1])[1] + s.keeps("f + 1 claims to want")) if n not in s.disk})

    def repair(s):
        f = sizes(s.desc[1])[1]
        for n in s.wanted():
            good = {j: c for j, c in s.cells[n].items() if s.passes(n, j, c)}
            if len(good) > f and n not in s.twice:
                s.ram[n] = dict(sheet=s.sheets[n], row=tuple(coefficients(dict(sorted(good.items())[:f + 1]))))

    def passes(s, n, j, c):
        """The test of a cell. The ideal part stands for Comb."""
        x = s.sheets.get(n)
        return c is not None and x and x["rid"] in s.I.made and H("cell", c) in (x["hashes"].get((j, s.i)), x["hashes"].get((s.i, j))) and c == at(s.I.made[x["rid"]][j], s.i)

    def round_ends(s):
        if not s.keeps("cells are kept"):
            s.cells.clear()

    def above(s, K2, K):
        v = s.votes()
        a, b = v.get(K, None if s.keeps("own committee has voted") else -1), v.get(K2, None if s.keeps("the other has voted") else 1 << 30)
        return a is not None and b is not None and b > a

    def superseded(s, K): return any(s.above(K2, K) and any(t == s.tr or not s.keeps("erasure under tr") for _, t in s.established(K2)) for K2 in list(s.claims))

    def erase(s):
        left = lambda: not any(l[0] == s.name for k in ("voters", "next") for l in s.view[s.lasts()[-1]][k])
        if not s.corrupt and (s.note or s.superseded(s.desc) or not s.keeps("a leaver erases as others do") and left() and any(t == s.tr for _, t in s.established(s.desc))):
            s.note = s.keeps("the note")
            s.keys.gone = True
            if s.crash:
                s.crash, s.note = False, s.note and s.keeps("the note goes last")
                return s.start()
            s.disk, s.note, s.gone = {}, False, True
            s.forget()

    @step()
    def leave(s):
        s.need(a_place_stays=s.gone)
        s.disk, s.gone, s.keys.gone = {}, True, True

    def start(s, view=True):
        s.forget()
        s.view = s.view if view else {}
        if s.note:
            s.erase()

    def enter(s, tr):
        s.tr = tr
        s.shares = {} if s.keeps("an entry erases shares in memory") else s.shares
