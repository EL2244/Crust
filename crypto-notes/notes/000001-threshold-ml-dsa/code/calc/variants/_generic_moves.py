"""More parties of generic_inputs_toy.py: the dealer, the two functions, resharing, the log, judges, the coordinator and users."""
from _generic_party import *


def signed(s, old, sigs, what, at, claim=None):
    """The test of signatures, for the epoch old. claim holds a threshold or keys that the message brings."""
    claim = claim or {}
    T = claim["T"] if "T" in claim and not s.keeps("T from the epoch before") else old["T"]
    keys = {x[0]: x[2] for x in old["list"]} | (claim["keys"] if "keys" in claim and not s.keeps("keys from the epoch before") else {})
    good = [i for i, g in sigs if s.net.valid(keys.get(i), g, ctx(s.net, "outputs"), *what, i)]
    if not s.keeps("T signatures " + at):
        return True
    if s.keeps("exactly T signatures") or not getattr(s, "counts", False):      # without the rule some readers count until they reach T
        return len(sigs) == len(good) == T and (rising(good) or not s.keeps("distinct signers"))
    return len(set(good)) >= T


def chain(s, anchor, links, at):
    """links: the data of the set-up, then outputs with their signatures. Gives the last data."""
    data = links[0]["data"]
    s.need(**{"anchor at " + at: anchor == H(data)})
    for x in links[1:]:
        s.need(link_names_the_epoch_before=x["data"]["prev"] == H(data), fixed_data_in_a_chain=x["data"]["fixed"] == links[0]["data"]["fixed"])
        if not signed(s, data, x["sigs"], ("output", H(x["data"])), "at " + at, x.get("claim")):
            raise Refused("T signatures at " + at)
        data = x["data"]
    return data


def follow(s, first, log):
    """Reads the log from its start. Gives the outputs that count, in order, and the runs that are closed."""
    epochs, counts, closed = {H(first): first}, [], set()
    for x in log:
        old = epochs.get(x["old"])
        if old is None:
            continue
        run = (x["old"], x["num"])
        if x["kind"] == "close":
            what = ("close", x["old"], x["num"] if Party(s.net, "format").keeps("a close names the number") else 0)
            if signed(s, old, x["sigs"], what, "on a close") and not (run in [c[1] for c in counts] and s.keeps("no close after a count")):
                closed.add(run)
            continue
        data = x.get("data")
        whole = data is not None and H(data) == x["name"] and (data["prev"], data["num"]) == run
        if (whole or not s.keeps("whole output in the log")) and (not whole or data["fixed"] == first["fixed"] or not s.keeps("fixed data in the log")) and signed(s, old, x["sigs"], ("output", x["name"]), "in the log") \
                and not (run in closed and s.keeps("no count after a close")) and not (x["old"] in [c[1][0] for c in counts] and s.keeps("one successor")):
            counts.append((x["name"], run, whole and (data["T"], tuple(y[:2] for y in data["list"]))))
            if whole:
                epochs[x["name"]] = data
    return counts, closed


def confirmed(s, d, name, words, at):
    """The word of the dealer, or reports of all lines."""
    dealt, made = any(s.net.valid(d["dealer"], g, "published", H(d), name) for g in words), all(any(s.net.valid(p, g, "report", name) for g in words) for _, p in d["list"])
    return (dealt if d["dealer"] else made) if s.keeps("the kind at " + at) else dealt or made


class Member(Host):
    def named_log(s, log): s.need(the_named_log=log == s.net.log[:len(log)])      # the ideal log shows its readers a first part of one list

    def current(s, name):
        if name not in s.mem["rec"] or name not in s.store["rec"]:
            raise Refused("held")
        rec = s.store["rec"][name]
        return rec, s.mem["rec"][name], s.drawn(rec["run"])

    @step("anns")
    def mark(s, anns):
        """The first half of a join. It holds the announcements, and gives an entry for the log."""
        s.mem["mark"] = (H(anns), s.fresh() if s.keeps("a drawn nonce") else H(s.id))
        return dict(kind="nonce", old=None, num=s.mem["mark"][1])

    @step("word", "anns", "seats", "log", "first", "d?", "N?", "crs?", "data?")
    def join(s, word, anns, seats, log, first, d=None, N=None, crs=None, data=None):
        """Approve, and give the input to the function for resharing. word is the description that the caller approves."""
        d = word if d is None or s.keeps("approved description") else d
        if s.keeps("a reading at join erases"):
            s.see(first=first, log=log)
        rec, own, x = s.current(d["old"])
        data = own if data is None or s.keeps("old data from the record") else data
        s.need(join_in_the_current_epoch=rec["current"], anchor_at_the_log=s.store["anchor"].get(rec["origin"]) == H(first))
        s.named_log(log)
        held, nonce = s.mem.pop("mark", (None, None))
        s.need(a_fresh_view=dict(kind="nonce", old=None, num=nonce) in log, the_nonce_follows_the_announcements=held == H(anns))
        counts, closed = follow(s, first, log)
        run = (d["old"], d["num"])
        s.need(run_is_open=run not in closed and d["old"] not in [c[1][0] for c in counts], one_run_for_a_number=run not in s.store["joined"] | s.mem["joined"])
        committee(s, d, own["fixed"]["origin"]["N"] if N is None or s.keeps("N from the data") else N)
        lines = announced(s, d, anns, "a resharing")
        s.need(T_seats=len(seats) == own["T"], distinct_seats=rising(seats), seats_in_the_committee=set(seats) <= {y[0] for y in own["list"]}, own_seat=rec["i"] in seats)
        (s.store if s.keeps("write the number first") else s.mem)["joined"].add(run)
        coins = s.fresh() if s.keeps("fresh coins") else s.net.F(x["prf"], "coins")
        r = s.mem["run"][run] = dict(common=(d, lines, seats, data), i=rec["i"], dealt=rec["dealt"], coins=coins, ch=s.fresh())
        if not s.keeps("erase the state of runs"):
            s.stays(run, coins)
        return s.enter(own["next"] if crs is None or s.keeps("string from the data") else crs, r, x["sk"])

    @step("run", "turn", "to", "text")
    def echo(s, run, turn, to, text):
        """Inside a run that it has joined, a party signs strings that others choose, after a tag and the fields of the message."""
        (rec, _, x), r = s.current(run[0]), s.mem["run"].get(run)
        if not r:
            raise Refused("held")
        head = ("message",) * s.keeps("a tag for the kind") + (H(r["common"]), turn, rec["i"], to) * s.keeps("the fields of a message")
        return s.net.sign(x["sk"], ctx(s.net, "channels"), *head, *text)

    @step("run", "box", "out?")
    def sign_output(s, run, box, out=None):
        rec, _, x = s.current(run[0])
        r, got = s.mem["run"].get(run), s.net.runs.get(box)
        if out is None or s.keeps("own output"):
            if not r or not got or got["ch"] != r["ch"]:
                raise Refused("own output")
            out = got["data"]
        if not s.obeys("leave at a count only"):
            s.leave(run[0])
        return rec["i"], s.net.sign(x["sk"], ctx(s.net, "outputs"), "output", H(out), rec["i"])

    @step("word")
    def sign_close(s, word):
        rec, _, x = s.current(word[0])
        return rec["i"], s.net.sign(x["sk"], ctx(s.net, "outputs"), "close", word[0], word[1] if Party(s.net, "format").keeps("a close names the number") else 0, rec["i"])

    @step("run", "links")
    def accept(s, run, links):
        x, o = s.held(run), H(links[0]["data"]["fixed"]["origin"])
        anchor = s.store["anchor"].get(o)
        data = chain(s, anchor, links, "Accept")
        d = x["d"]
        s.need(the_description_of_a_run=d["kind"] == "move")
        s.need(output_has_the_description=(data["prev"], data["num"], data["T"], tuple(y[:2] for y in data["list"])) == (d["old"], d["num"], d["T"], d["list"]) if d["kind"] == "move" else data["fixed"]["origin"] == d)
        s.fit(x, data, "Accept")
        if x["dk"] is None:
            raise Refused("held")
        dealt = s.net.unseal(x["dk"], data["sealed"].get(x["i"]))
        if dealt is None:
            raise Refused("held")
        return s.keep(x, data, dealt, o, anchor)

    def drop(s, run, rule):
        """Give up: the keys of this description go with all that they opened, also where another erasure has left them."""
        if s.keeps(rule):
            s.store["drawn"].pop(run, None), s.mem["drawn"].pop(run, None), s.store["left"].pop(run, None)
            for n in [n for n, r in s.store["rec"].items() if r["run"] == run]:
                del s.store["rec"][n]

    def leave(s, name):
        rec = s.store["rec"].pop(name)
        x = s.store["drawn"].pop(rec["run"], None) or s.mem["drawn"].pop(rec["run"])
        keys = rec["dealt"]["keys"]
        if rec["current"] and not s.keeps("leave ends the current epoch"):
            s.store["told"][rec["origin"]] = name
        for rule, v in (("the share", keys["k"]), ("mask keys", [v for k, v in keys.items() if k != "k"]), ("the PRF key", x["prf"]), ("the signing key", x["sk"]), ("the epoch key", x["dk"]), ("the key of the link", x.get("link"))):
            if not s.keeps("erase " + rule):
                s.stays(rec["run"], v)
        if not s.keeps("keep keys of other descriptions"):
            [y.update(dk=None) for y in s.store["drawn"].values()]
        s.mem["run"] = {r: v for r, v in s.mem["run"].items() if r[0] != name}

    @step("first", "log")
    def see(s, first, log):
        """The log is trusted for its order only."""
        o = H(first["fixed"]["origin"])
        s.need(anchor_at_the_log=s.store["anchor"].get(o) == H(first))
        s.named_log(log)
        counts, closed = follow(Party(s.net, "reader") if s.corrupt else s, first, log)
        passed, drawn = {c[1][0] for c in counts}, [*s.store["drawn"].items()]
        mine = lambda y: not s.keeps("a reading serves its origin") or y["origin"] == o
        for name, run, _ in counts:
            rec = s.store["rec"].get(name)
            if rec and mine(rec) and not rec["current"] and not (name in passed and s.obeys("serve no output with a successor")):
                rec["current"], x = True, s.drawn(rec["run"])
                if s.keeps("erase the epoch key"):
                    x["dk"] = None
                for n in [n for n, r in s.store["rec"].items() if r["run"] == rec["run"] and n != name]:
                    if s.obeys("erase what another output opened"):
                        del s.store["rec"][n]
        for name, run, _ in counts:
            if run[0] in s.store["rec"] and mine(s.store["rec"][run[0]]) and not s.corrupt:
                s.leave(run[0])
        for h, x in [y for y in drawn if y[1]["d"]["kind"] == "move" and (mine(y[1]) or not s.keeps("the origin stands beside the keys"))]:
            run = (x["d"]["old"], x["d"]["num"])
            own = lambda c: c[1] == run and (c[2] == (x["d"]["T"], x["d"]["list"]) or not s.keeps("a run is its description"))
            shut = run in closed if s.keeps("a number goes with its old name") else run[1] in [c[1] for c in closed]
            if shut or any(c[1][0] == run[0] for c in counts) and not any(map(own, counts)):
                s.drop(h, "erase keys of a dead run")
            elif any(own(c) and c[0] in [e[1][0] for e in counts] for c in counts):
                s.drop(h, "erase keys of a retired run")
        return True

    @step("name", "words")
    def confirm(s, name, words):
        """A first epoch is current from here on."""
        rec = s.store["rec"].get(name)
        d = rec and s.drawn(rec["run"])["d"]
        if not d or d["kind"] != "setup":
            raise Refused("held")
        s.need(**{"word of the dealer" if d["dealer"] else "reports of all": confirmed(s, d, name, words, "confirm")})
        rec["current"], s.store["words"][name] = True, words
        return True

    @step("name")
    def hand_on(s, name): return s.store["words"].get(name) if s.keeps("hand on the words") else None

    @step("origin", "nonce")
    def tell(s, origin, nonce):
        recs = [x for x in reversed(s.store["rec"].items()) if x[1]["origin"] == origin or not s.keeps("tell for the origin")]
        recs += [(s.store["told"][origin], dict(current=True))] if origin in s.store["told"] else []
        for name, rec in sorted(recs, key=lambda x: not x[1]["current"]):
            s.need(tell_a_current_epoch=rec["current"])
            return s.net.sign(s.idsk, "tell", origin, name, nonce)


class Dealer(Host):
    """It stores nothing but its word, so a restart before the word ends the deal."""

    def open(s):
        sk, vk = s.net.pair("sig") if s.obeys("a key for one deal") else (s.idsk, s.id)
        s.mem.setdefault("key", {})[vk] = sk
        return vk

    @step("word", "anns")
    def deal(s, word, anns):
        if word["dealer"] not in s.mem.get("key", {}):
            raise Refused("held")
        committee(s, word, word["N"]), refusals(s, word, "a dealer")
        s.need(deal_once=H(word) not in s.mem["joined"])
        lines = announced(s, word, anns, "a dealer")
        s.mem["joined"].add(H(word))
        links = s.mem["links"] = {i: s.net.links.get((word["dealer"], who), ZERO) for i, who in word["list"]}
        coins = s.mem["coins"] = s.fresh() if s.keeps("fresh coins at a dealer") else s.net.F(s.idsk, "coins")
        data, dealt = make_key(s.net, word, lines, coins, not s.corrupt)
        s.mem["deal"], out = (word, H(data), dealt), {}
        for i, who, _, _ in lines:
            box = s.net.rng.bytes(32)
            s.net.runs[box] = dealt[i]
            s.net.lock(links[i], dealt[i])
            out[i] = dict(run=H(word), name=H(data), box=box, tag=flow(32, links[i], "deal", H(data), box), data=data)
        return out

    def erase(s, rule):
        if s.keeps(rule):
            [s.mem.pop(x, None) for x in ("coins", "deal", "links", "key")]

    @step("run", "hashes")
    def publish(s, run, hashes):
        if run in s.store["words"] or "deal" not in s.mem:
            return s.store["words"].get(run)
        d, name, dealt = s.mem["deal"]
        true = {i: flow(32, s.mem["links"][i], "stored", name, H(dealt[i])) for i, _ in d["list"]}
        if any(hashes.get(i) not in (None, x) for i, x in true.items()):
            return s.time_out()
        s.need(all_have_stored=all(hashes.get(i) for i in true))
        s.store["words"][run] = s.net.sign(s.mem["key"][d["dealer"]], "published", H(d), name)
        s.erase("the dealer erases")
        return s.store["words"][run]

    def time_out(s):
        """The set time has passed, or a hash differs."""
        if "deal" in s.mem or s.keeps("the time runs from the draw"):
            s.erase("the dealer gives up")


def function(net, inputs, guarded=True):
    """Both functions, as the ideal form of a protocol with abort. A seat belongs to the holder of the key that the common input lists."""
    s, xs = Party(net, "function"), [net.runs[m["box"]] for m in inputs]
    common = xs[0]["common"]
    d, lines, moving = common[0], common[1], len(common) == 4
    keys = {y[0]: y[2] for y in (common[3]["list"] if moving else lines)}
    try:
        s.need(one_common_input=all(x["common"] == common if not moving else H(x["common"]) == H(common) for x in xs))
        if sorted(x["i"] for x in xs) != sorted(common[2] if moving else [y[0] for y in lines]) or not all(net.valid(keys.get(x["i"]), m["sig"], "channel", m["box"]) for x, m in zip(xs, inputs)):
            raise Refused("as the base")
        coins = functools.reduce(xor, [x["coins"] for x in xs])
        net.rule([x["coins"] for x in xs], coins)
        if moving:
            old, at = common[3], {x["i"]: x["dealt"] for x in xs}
            fit = lambda i, v: opens(net, old, i, v) if s.keeps("the commitment to the share") else any(net.fits(old["fixed"]["crs"], c, v["keys"]["k"], v["opens"]["k"]) for t, c in old["com"].items() if t[1:] == (i,))
            s.need(inputs_open=all("k" in v["keys"] and fit(i, v) for i, v in at.items()))
            k = sum(v["keys"]["k"] * lagrange(i, at) for i, v in at.items()) % P
            data, dealt = share_out(net, old["fixed"], k, d["T"], lines, coins, d["old"], d["num"])
            net.epochs[H(net.show(data))] = data
        else:
            data, dealt = make_key(net, d, lines, coins, guarded)
    except Refused as e:
        return net.refused.append((s.name, "function", e.args[0]))
    boxes = {}
    for x in xs:
        boxes[x["i"]] = net.rng.bytes(32)
        net.runs[boxes[x["i"]]] = dict(ch=x["ch"], data=data, dealt=None if moving else dealt[x["i"]])
        net.lock(x["ch"], net.runs[boxes[x["i"]]])
    return data, boxes


class Outsider(Member):
    """A user, a judge or a coordinator. A newcomer takes its anchor by the same steps."""

    def ask(s):
        s.mem["nonce"] = s.net.rng.bytes(32)
        return s.mem["nonce"]

    @step("word", "name", "words", "back", "first", "T?")
    def learn(s, word, name, words, back, first, T=None):
        """word: origin, threshold and list of the committee that serves. back: public data from the set-up to this epoch. first: the words of confirm."""
        o, nonce = word["origin"], s.mem.pop("nonce")
        good = [p for p, g, n in words if (p in [y[1] for y in word["list"]] or not s.keeps("words of the list")) and s.net.valid(p, g, "tell", o, name, nonce if s.keeps("own nonce") else n)]
        s.need(T_words=len(set(good) if s.keeps("distinct words") else good) >= (word["T"] if T is None or s.keeps("T from the record") else T),
               names_lead_back=H(back[-1]) == name and back[0]["prev"] is None and all(b["prev"] == H(a) and b["fixed"] == a["fixed"] for a, b in zip(back, back[1:])),
               origin_of_the_record=H(back[0]["fixed"]["origin"]) == o, committee_of_the_record=(back[-1]["T"], tuple(y[:2] for y in back[-1]["list"])) == (word["T"], word["list"]),
               one_anchor_for_an_origin=s.store["anchor"].get(o, H(back[0])) == H(back[0]), confirmed_at_a_user=len(back) > 1 or confirmed(s, back[0]["fixed"]["origin"], name, first, "a user"))
        return s.anchor(o, back[0], first if len(back) == 1 else None)

    def anchor(s, o, data, words):
        s.store["anchor"][o] = H(data)
        if words and s.keeps("an asker keeps the words"):
            s.store["words"][H(data)] = words
        return data["fixed"]["pk"]

    @step("word", "name", "sig", "data")
    def learn_dealt(s, word, name, sig, data):
        """The same on the word of the dealer. word: the origin."""
        s.need(names_lead_back=H(data) == name and data["prev"] is None, origin_of_the_record=H(data["fixed"]["origin"]) == word)
        s.need(word_of_the_dealer_at_a_user=s.net.valid(data["fixed"]["origin"]["dealer"], sig, "published", word, name), one_anchor_for_an_origin=s.store["anchor"].get(word, name) == name)
        return s.anchor(word, data, [sig])

    @step("a", "links", "cts?", "tags?", "fmt?", "key?")
    def judge(s, a, links, cts=None, tags=None, fmt=None, key=None):
        """VerifyPartial. Gives pass, or the origin and the identity that is named."""
        net, l, i = s.net, a["l"], a["i"]
        data = chain(s, s.store["anchor"].get(H(links[0]["data"]["fixed"]["origin"])), links, "a judge")
        d, line = data["fixed"]["origin"], {y[0]: y for y in data["list"]}.get(i)
        if line is None:
            raise Refused("held")
        s.need(data_of_the_name=H(data) == l["name"], build_at_a_judge=d["build"] == s.build)
        shape(s, data, l, d["form"], "a judge")
        s.need(i_in_S_at_a_judge=l.get("S") is None or i in l["S"],
               signature=net.valid(line[2] if key is None or s.keeps("key from the data") else key, a["sig"], *signed_answer(s, l, i, a["p"], a["pi"])))
        cts = vectors(s, data, l, None, cts, tags, None, "a judge")
        fmt = d["fmt"] if fmt is None or s.keeps("format at a judge") else fmt
        step = gap(d, fmt)
        top = (P - 1 + (step // 2 if s.keeps("the range of a rounded value") else 0)) // step      # without the rule the multiple must lie under P
        inside = len(a["p"]) == net.L and all(0 <= net.number(x) <= top for x in a["p"]) or not s.keeps("count and range at a judge")
        return "pass" if inside and (data["fixed"]["crs"], H(statement(data, l, i, cts, a["p"], d["form"], fmt)), a["pi"]) in net.true else (H(links[0]["data"]["fixed"]["origin"]) if s.keeps("a verdict names the origin of the anchor") else H(d), line[1])

    @step("l", "answers", "links", "cts?", "tags?")
    def combine(s, l, answers, links, cts=None, tags=None):
        data, got = links[-1]["data"], []
        d = data["fixed"]["origin"]
        for a in answers:
            if (s.judge(a=a, links=links, cts=cts, tags=tags) == "pass" or not s.keeps("passed answers")) and (a["l"] == l or not s.keeps("one request")) and (a["i"] not in [b["i"] for b in got] or not s.keeps("distinct answers")):
                got.append(a)
        whole = d["form"] == "pair" and s.keeps("all of S")
        got = [a for a in got if a["i"] in l["S"]] if whole else got[:data["T"]]
        if len(got) < (len(l["S"]) if whole else data["T"]):
            raise Refused("held")
        at = [a["i"] for a in got]
        w = [1 if d["fmt"] == "named" else lagrange(i, at) * (factorial(d["N"]) if d["fmt"] == "short" else 1) for i in at]
        bits = [int(P // 4 < sum(t * s.net.worth(a["p"][n], gap(d, d["fmt"])) for t, a in zip(w, got)) % P < 3 * P // 4) for n in range(s.net.L)]
        s.need(failure_flag=not bits[-1], Algorithm_8=lambda: s.net.verify(data["fixed"]["pk"], l["M"], pack(bits)))
        return pack(bits)
