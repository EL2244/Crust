"""Hosts for sealed_layer_inputs.py: a small Moulin under the layer of proofs/resets-moulin-majority.md, with the tests of Tables A and B.

Tests of the base have no name of their own and are never dropped. Key generation deals the key, echoes, commits, opens the image of the key, stores and echoes.
A batch deals masks and nonces, reveals one masked value, multiplies the mask of the key by it, tests it on images, commits and opens the masked key.
A resharing deals a mask to the new parties, echoes, adds the masked key, tests it on images, stores and echoes. A phase has three rounds on echoes, or two under pads, and tests no sum.
"""
from _sealed_layer_view import *

LAST, WAIT = dict(make=6, batch=6, move=6), 2      # rounds of each run, and the longest wait for a reply
SH, X, XH, Y, K = 0, 1, 2, 3, 3      # places of dealt values in a batch, and the number of attempts


def parties(t, d, new=None): return list(t["S"]) + [NEW + j for j in range(1, len(new["eks"]) + 1)] if new else list(t["S"])


def filed(rec): return b"\xff" + H(rec["desc"], rec["name"], rec["pk"])


def taggers(t, everyone, r):
    if t["kind"] == "batch" and r >= 6:
        return list(t["W"])
    return [j for j in everyone if j > NEW] if t["kind"] == "move" and r >= 6 else everyone


class Host(Party):
    """One process of a party. The store holds setting, keys, shares and marks. All else is memory."""

    def __init__(s, net, name, store, corrupt=False):
        super().__init__(net, name, corrupt)
        s.store, s.runs, s.yes, s.supply, s.pid = store, {}, [], [], next(net.ids)
        s.local = s.boot = net.now
        s.off = 0      # the adversary may move a clock ahead, within the premises
        s.read, s.bytes = s.clock(), None
        s.first = s.read // store["set"]["period"] if store.get("set") else 0
        if not s.keeps("batches in memory"):
            s.runs = copy.deepcopy(store.get("runs", {}))

    def keeps(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def need(s, **tests):
        if not s.corrupt:
            super().need(**tests)

    def base(s, ok):
        if not ok and not s.corrupt:
            raise Refused("base")

    def twin(s):
        t = copy.copy(s)
        t.store, t.runs, t.yes, t.supply, t.pid = *copy.deepcopy((s.store, s.runs, s.yes, s.supply)), next(s.net.ids)
        return t

    def fall(s, *more): s.net.read([s.store, s.runs, *more])

    def clock(s):
        t = s.net.now + s.off if s.keeps("clock runs") else s.local
        return t if s.keeps("clock across starts") else t - s.boot

    def time(s):
        old, s.read = s.read, s.clock()
        return s.read if s.keeps("read after input") else old

    # words of the caller

    def word(f):
        @functools.wraps(f)
        def run(s, *a, **k):
            try:
                return f(s, *a, **k) or True
            except Refused as e:
                s.net.refused.append((s.name, f.__name__, e.args[0]))
        return run

    @word
    def setting(s, **new):
        old = s.store.get("set") or new
        free = not (s.store["keys"] or s.store.get("hedge") or s.store["shares"] and s.keeps("fixed beside a share"))
        same = lambda *x: free or all(new[k] == old[k] for k in x)
        s.need(form_fixed=same("form", "named"), numbers_fixed=same("period"), lifetime_fixed=same("life"), lifetime_of_words_fixed=same("word"), lifetime_long_enough=new["life"] >= 9 * WAIT)
        s.store["set"] = new

    @word
    def keys(s, **setting):
        if s.keeps("setting in the draw"):
            s.base(s.setting(**setting))
        first = s.supply.pop(0) if s.supply and not s.keeps("sound first bytes") else s.fresh(64)
        dk, s.store["hedge"] = s.net.F(first, "kem", s.name[0]), s.net.F(first, "hedge", s.name[0], size=64)
        ek = flow(32, "kem", dk)
        s.net.sks[ek] = s.store["keys"][ek] = dk
        if not s.keeps("first bytes erased"):
            s.store.setdefault("first", []).append(first)
        return ek

    def lose(s): s.store["keys"], s.store["hedge"] = {}, None

    def given(s, **a):
        now = s.time()
        s.yes.append(dict(a, until=now + s.store["set"]["word"], period=now // s.store["set"]["period"]))

    def named(s, dh, key):
        rec = s.store["shares"].get(dh)
        s.base(rec)
        s.need(approval_key=tr(rec["pk"]) == key)
        return rec["name"]

    @word
    def approve(s, dh, key, msg):
        s.need(no_word_on_255=msg[:1] != b"\xff")
        s.net.words.append((s.name, key, msg))
        s.given(role="sign", dh=dh, key=key, name=s.named(dh, key), msg=msg)

    @word
    def back(s, dh, key, msg):
        if not s.keeps("take back reads no store"):
            s.named(dh, key)
        s.yes = [a for a in s.yes if (a.get("dh"), a.get("key"), a.get("msg")) != (dh, key, msg)]

    @word
    def make(s, d): s.given(role="make", d=d)

    @word
    def give(s, dh, key, new):
        s.given(role="give", name=s.named(dh, key), new=new)
        s.net.words.append((s.name, "give", s.yes[-1]["name"], H(new)))

    @word
    def take(s, old, name, pk, new): s.given(role="take", old=old, name=name, pk=pk, new=new)

    @word
    def retire(s, d):
        s.runs, s.yes, s.store["hedge"] = {}, [], None
        for part, at in [("keys", ek) for ek in d["eks"]] + [("shares", H(d)), ("marks", H(d))]:
            s.store[part].pop(at, None)

    # runs

    def mine(s, d): return next((j + 1 for j, ek in enumerate(d["eks"]) if ek in s.store["keys"]), None)

    @step("chan", "task", "period?", "life?")
    def start(s, chan, task, period=None, life=None):
        now, n, t, S = s.time(), s.net, task, s.store["set"]
        own = S["form"]
        if s.keeps("variant in task") or "plain" in (own, t["form"]):
            s.need(form_of_task=t["form"] == own)
            own = t["form"]
        rec = a = new = None
        if t["kind"] == "batch":
            rec = s.store["shares"].get(t["desc"])
            s.base(rec and rec["name"] == t["name"] and tr(rec["pk"]) == t["kh"])
            d, me = rec["desc"], rec["i"]
        else:
            fits = lambda a: a["role"] == "make" and t["kind"] == "make" and H(a["d"]) == t["desc"] or a["role"] in ("give", "take") and t["kind"] == "move" and (a["name"], H(a["new"])) == (t["name"], t["new"])
            a = next((a for a in s.yes if fits(a)), None)
            s.base(a)
            s.need(approval_at_admit=now <= a["until"])
            if a["role"] == "give":
                rec, new = s.store["shares"].get(t["desc"]), a["new"]
                s.base(rec and rec["name"] == t["name"] and tr(rec["pk"]) == t["kh"])
                d, me = rec["desc"], rec["i"]
            elif a["role"] == "take":
                d, new = a["old"], a["new"]
                s.base(H(d) == t["desc"] and tr(a["pk"]) == t["kh"] and s.mine(new) and H(new) not in s.store["shares"])
                me = NEW + s.mine(new)
            else:
                d, me = a["d"], s.mine(a["d"])
                s.base(me and H(d) not in s.store["shares"] and len(t["S"]) == len(d["eks"]))
        s.base(rising(t["S"]) and set(t["W"]) <= set(t["S"]) <= set(range(1, len(d["eks"]) + 1)) and len(t["S"]) >= max(d["T"], 2 * d["f"] + 1) and len(set(t["W"])) == len(t["W"]) >= d["T"])
        everyone = parties(t, d, new)
        ek = lambda j: new["eks"][j - NEW - 1] if j > NEW else d["eks"][j - 1]
        s.base(me in everyone and s.store.get("hedge") and (ek(me) in s.store["keys"] or t["kind"] == "batch" and s.mine(d) is None))
        p = now // S["period"] if s.keeps("period of this step") else s.first
        p = p if s.keeps("period formed") or period is None else period
        if a and S["named"]:
            s.need(period_in_approval=a["period"] == p)
        s.bytes = s.bytes if s.bytes and not s.keeps("bytes anew") else s.supply.pop(0) if s.supply else s.fresh(64)
        dr = n.mix((s.store["hedge"], s.bytes), "draw", t["kind"], me > NEW, None if own == "plain" else p)
        sv, nonce = n.F(dr, "secret", ek(me), size=64), flow(64, "nonce", dr, ek(me))
        R = dict(t=t, d=d, new=new, me=me, all=everyone, form=own, nonce=nonce, round=1, rec=copy.deepcopy(rec), pk=rec["pk"] if rec else a.get("pk"), dk=s.store["keys"].get(ek(me)), chan=chan,
                 life=S["life"] if s.keeps("lifetime formed") or life is None else life, line=None, due=None, k=dict(rec["k"]) if rec else {}, made={}, ph={}, used=set(), ready=False)
        R["until"] = now + R["life"]
        for j in everyone:
            if j != me and (t["kind"] == "make" or t["kind"] == "move" and max(j, me) > NEW):
                R["made"][j] = n.encaps(ek(j), n.F(sv, "coins", t, me, j, ek(j)))
        if a:
            s.yes.remove(a)
            n.starts.append((s.name, n.now))
        h = next(n.ids)
        s.runs[h] = R
        return dict(run=h, nonce=nonce, cts={j: ct for j, (ct, _) in R["made"].items()})

    def live(s, chan, run, rule):
        now, R = s.time(), s.runs.get(run)
        if R is None:
            raise Refused("base")
        s.need(own_channel=chan == R["chan"])
        if R["form"] != "plain" and now > R["until"] and not s.corrupt and s.keeps(rule):
            del s.runs[run]
            raise Refused(rule)
        if not s.keeps("deadline fixed"):
            R["until"] = now + R["life"]
        return R, now

    def log(s, R):
        if not s.corrupt:
            x = next(s.net.ids)
            s.net.steps.append(dict(who=s.name, rid=R["rid"], node=R["th1"], at=s.net.now, id=x, up=R["line"]))
            R["line"] = x

    def record(s, R, rule):
        """The record of Admit, or the one in the store at hand."""
        return R["rec"] if s.keeps(rule) else s.store["shares"].get(R["t"]["desc"]) or R["rec"]

    def tag(s, R, label, a, b, on, *x, size=48): return s.net.F(R["k"][b if a == R["me"] else a], label, a, b, on, x, size=size)

    def close(s, R, body, among, mark="view", on=None, stream=None, last=False):
        n, me = s.net, R["me"]
        if R["form"] == "plain":
            return dict(box=body)
        on, others = on or R["th"], [j for j in among if j != me]
        due = {j: s.tag(R, mark, j, me, on) for j in others}
        R["due"] = n.total(tuple(due.values()))
        key = n.F(R["due"], "seal", mark, on, stream, me) if not stream or s.keeps("sum in the stream") else n.show(H("seal", on, stream, me))
        out = dict(tags={j: s.tag(R, mark, me, j, on) for j in others}, box=n.seal(key, dict(body, zero=ZEROS)))
        return out | (dict(hashes={j: flow(64, "tag hash", on, j, me, a) for j, a in due.items()}) if last else {})

    def echo(s, R, label, to, x=None, img=False, th=None):
        R["own"] = x
        return {"img" if img else "entry": x, "tags": {j: s.tag(R, "echo", R["me"], j, th or R["th"], label, x, size=32) for j in to if j != R["me"]}}

    def auth(s, R, label, senders, common, private, th=None):
        """Own and Auth. It gives the listed entries."""
        got, me = common.get("img") or common.get("entry") or {}, R["me"]
        if not isinstance(got, dict) or set(got) != set(senders):
            raise Refused("base")
        s.base(me not in senders or repr(got[me]) == repr(R["own"]))
        s.base(all(private.get("tags", {}).get(j) == s.tag(R, "echo", j, me, th or R["th"], label, got[j], size=32) for j in senders if j != me))
        return got

    def opened(s, got, deg):
        if not all(isinstance(x, Lin) for x in got.values()):
            raise Refused("base")
        v = fit({point(j): x for j, x in got.items()}, deg)
        s.base(v is not None)
        return v if v is not None else Lin(0)

    def pad(s, R, G, keys, *label):
        me = R["me"]
        return sum((1 if me < j else -1) * s.net.stream(keys[j], 1, "pad", min(me, j), max(me, j), label)[0] for j in G if j != me)

    def plan(s, R):
        """Dealers, receivers, degree and count."""
        t, f = R["t"], R["d"]["f"]
        if t["kind"] == "move":
            return list(t["S"]), [j for j in R["all"] if j > NEW], R["new"]["f"], 1
        return list(t["S"])[:2 * f + 1], list(t["S"]), f, 1 if t["kind"] == "make" else Y + K

    def deal(s, R):
        (D, G, deg, count), me, out = s.plan(R), R["me"], {}
        if me in D:
            near = followers(me, D, G, deg)
            pts = {point(j): s.net.stream(R["rk"][j], count, "point", me, j) for j in near}
            at = lambda x: [through({p: v[c] for p, v in pts.items()}, x) for c in range(count)]
            out = {j: dict(enumerate(at(point(j)) + s.net.stream(R["rk"][j], count, "deal", me, j))) for j in G if j != me and j not in near}
            R["kept"] = at(point(me) if me in G else 0)
        return out

    def dealt(s, R, private):
        (D, G, deg, count), me = s.plan(R), R["me"]
        if me in G:
            got = [R["kept"]] if me in D else []
            for i in set(D) - {me}:
                if me in followers(i, D, G, deg):
                    got.append(s.net.stream(R["rk"][i], count, "point", i, me))
                else:
                    s.base(set(private.get("deal", {}).get(i, ())) == set(range(count)))
                    got.append([private["deal"][i][c] for c in range(count)] - s.net.stream(R["rk"][i], count, "deal", i, me))
            R["v"] = [sum(g[c] for g in got) for c in range(count)]

    @step("chan", "run", "common", "private", "total?", "hashes?")
    def reply(s, chan, run, common, private, total=b"", hashes=None):
        R, _ = s.live(chan, run, "expiry at a reply")
        try:
            return s.advance(run, R, common, private, total, hashes)
        except Refused:
            del s.runs[run]
            raise

    def advance(s, run, R, common, private, total, hashes):
        n, t, me, r, everyone, kind = s.net, R["t"], R["me"], R["round"], R["all"], R["t"]["kind"]
        s.base(not R["ready"] and r <= LAST[kind])
        sealed, D, f = R["form"] != "plain", s.plan(R)[0], R["d"]["f"]
        if r == 1:
            s.base(set(common.get("nonces", ())) == set(everyone) and common["nonces"][me] == R["nonce"])
            R["rid"] = R["th"] = n.show(H("rid", t, common["nonces"]))
            n.tasks[R["rid"]] = t
        th = H("view", R["th"], common, hashes if sealed else None)
        R.setdefault("th1", th)
        s.log(R)
        if sealed:
            s.base(set(hashes or ()) == set(everyone) and hashes[me] == flow(64, "private", private, total))
            s.base(r < 3 or total == R["due"])
        L, news, out, last = weight(D, me) if me in D else 0, [j for j in everyone if j > NEW], {}, False
        if r == 1:
            for j, (ct, K1) in R["made"].items():
                s.base(isinstance(private.get("cts", {}).get(j), bytes))
                theirs = private["cts"][j]
                ctx = (t if kind == "move" else t["desc"], (ct, theirs) if me < j else (theirs, ct))
                a, b = n.F(K1, "pair", me, j, ctx, size=64), n.F(n.decaps(R["dk"], theirs), "pair", j, me, ctx, size=64)
                R["k"][j] = xor(a, b)
                n.rule((a, b), R["k"][j])
            on = th if R["form"] == "nodes" else R["rid"]
            R["rk"] = {j: n.F(R["k"][j], "run", on, min(me, j), max(me, j), size=64) for j in everyone if j != me}
            R["th"], R["round"] = th, 2
            return dict(deal=s.deal(R), hashes={j: flow(64, "bind", k) for j, k in R["rk"].items()} if kind == "batch" else {})
        if r == 2:
            s.dealt(R, private)
        elif r == 3:
            s.auth(R, "dealt", everyone, common, private)
        elif (kind, r) in (("make", 4), ("batch", 5)):
            s.auth(R, "committed", everyone, common, private)
        elif (kind, r) == ("batch", 4):
            s.base(s.opened(s.auth(R, "check", everyone, common, private), f) == R["z"])
        elif (kind, r) == ("make", 5):
            R["pk"] = s.opened(s.auth(R, "key", everyone, common, private), f)
        elif (kind, r) == ("move", 5):
            s.base(s.opened(s.auth(R, "agree", news, common, private), R["new"]["f"]) == R["pk"])
        elif (kind, r) == ("batch", 6):
            s.opened(s.auth(R, "masked", t["W"], common, private), f)
        elif r == 6:
            s.auth(R, "stored", news or everyone, common, private)
        R["th"], R["round"] = th, r + 1
        v = R.get("v")
        if r == 2:
            out = s.echo(R, "dealt", everyone, b"")
            if kind == "batch" and L:
                out["z"] = L * (v[X] - v[XH]) + s.pad(R, D, R["rk"], "z")
            if kind == "move":
                del R["rk"]
        elif (kind, r) == ("batch", 3):
            s.base(isinstance(common.get("z"), Lin))
            R["z"], shift = common["z"], common["z"].c.get(0, 0)      # a false sum is the true one plus a constant, which moves the product
            out = s.echo(R, "check", everyone, v[X] - v[XH], True)
            if L:
                out["u"] = L * (n.stream(n.mix(tuple(R["rk"].values()), "product"), 1)[0] + shift * v[SH]) + s.pad(R, D, R["rk"], "u")
        elif (kind, r) in (("make", 3), ("batch", 4)):
            out, last = s.echo(R, "committed", everyone, b""), me not in t["W"]
            del R["rk"]
        elif (kind, r) == ("move", 3):
            out = dict(d=L * s.record(R, "share kept")["s"] - R["kept"][0] + s.pad(R, D, R["k"], R["rid"])) if L else {}
        elif (kind, r) == ("make", 4):
            out = s.echo(R, "key", everyone, v[0], True)
        elif (kind, r) == ("move", 4):
            s.base(isinstance(common.get("d"), Lin))
            out, last = (s.echo(R, "agree", news, v[0] + common["d"], True), False) if me > NEW else ({}, True)
        elif (kind, r) == ("batch", 5):
            out = s.echo(R, "masked", t["W"], s.record(R, "share kept")["s"] - v[SH])
        elif r == 5:
            d = R["new"] or R["d"]
            s.base(H(d) not in s.store["shares"] and d["eks"][point(me) - 1] in s.store["keys"])
            s.store["shares"][H(d)] = dict(desc=d, i=point(me), name=th, s=R["own"], pk=R["pk"], k={point(j): k for j, k in R["k"].items() if j in (news or everyone)})
            n.stored[th], n.pks[th], R["name"] = R["rid"], R["pk"], th
            out = s.echo(R, "stored", news or everyone, b"")
        elif kind == "batch":
            R["ready"] = True
            if not s.keeps("batches in memory"):
                s.store.setdefault("runs", {})[run] = copy.deepcopy(R)
            return dict(ready=True)
        else:
            d = R["new"] or R["d"]
            held = s.store["shares"].get(H(d), {}).get("name")
            name = R["name"] if s.keeps("name of the run") else held
            s.base(held)
            s.need(mark_beside_its_share=held == name)
            s.store["marks"][H(d)] = name
            n.reports.append((H(d), name))
            del s.runs[run]
            return dict(report=name)
        m = s.close(R, out, taggers(t, everyone, r + 1), last=last)
        if last:
            del s.runs[run]
        return m

    @step("chan", "run")
    def end(s, chan, run):
        R, _ = s.live(chan, run, "expiry at End")
        s.base(R["t"]["kind"] == "batch" and R["round"] >= 2)
        if "rk" not in R:
            raise Refused("base")
        s.log(R)
        del s.runs[run]
        return s.close(R, dict(rk=R["rk"]), R["all"], "failed", R["rid"], R["th"] if R["form"] == "th" else None, True)

    @step("chan", "run", "tags")
    def handed(s, chan, run, tags):
        R, _ = s.live(chan, run, "expiry at handed tags")
        s.base(R["t"]["kind"] == "batch" and R["round"] >= 3 and not R["ready"])
        s.log(R)
        del s.runs[run]
        return dict(complaint=next((j for j in taggers(R["t"], R["all"], R["round"]) if j != R["me"] and tags.get(j) != s.tag(R, "view", j, R["me"], R["th"])), None))

    # phases

    def stands(s, R, msg, now, rule):
        if msg[:1] == b"\xff" and (s.keeps("255 by its own rows") or not any(a.get("msg") == msg for a in s.yes)):      # a key file needs no word, and no word serves it
            if rule != "approval_at_fresh":
                return
            mark = s.store["marks"].get(R["t"]["desc"])
            s.base(msg == filed(R["rec"]) and mark)
            return s.need(mark_names_the_sharing=mark == R["t"]["name"])
        same = lambda a: a["name"] == R["t"]["name"] if s.keeps("approval names the sharing") else a["dh"] == R["t"]["desc"]
        mine = [a for a in s.yes if a["role"] == "sign" and a["msg"] == msg and same(a)]
        s.base(mine)
        s.need(**{rule: any(now <= a["until"] for a in mine)})

    @step("chan", "run", "attempt", "msg", "kind")
    def request(s, chan, run, attempt, msg, kind):
        R, now = s.live(chan, run, "expiry at a request")
        W = R["t"]["W"]
        s.base(R["ready"] and attempt in range(K) and attempt not in R["used"] and (kind == "pads" or kind == "echoes" and len(W) > 2 * R["d"]["f"]))
        s.stands(R, msg, now, "approval_at_fresh")
        s.log(R)
        R["used"].add(attempt)
        h = H("phase", R["th"], attempt, msg, kind)
        R["ph"][h] = dict(th=h, a=attempt, msg=msg, kind=kind, round=1, mu=H(tr(R["pk"]), msg))
        s.net.began.append(dict(h=h, who=s.name, name=R["t"]["name"], pk=R["pk"], msg=msg, signers=[(R["t"]["desc"], j) for j in W], honest=not s.corrupt, at=s.net.now))
        return dict(ph=h) | (s.echo(R, "begin", W, b"", th=h) if kind == "echoes" else dict(img=weight(W, R["me"]) * R["v"][Y + attempt]))

    @step("chan", "run", "ph", "common", "private")
    def phase(s, chan, run, ph, common, private):
        R, now = s.live(chan, run, "expiry in a phase")
        if ph not in R["ph"]:
            raise Refused("base")
        P, W = R["ph"].pop(ph), R["t"]["W"]
        s.stands(R, P["msg"], now, "approval_in_a_phase")
        s.log(R)
        y, share, old = R["v"][Y + P["a"]], R["rec"]["s"], P["th"]
        P["th"] = H("view", old, common)
        if P["kind"] == "pads":
            s.base(isinstance(common.get("img"), Lin))
            return dict(z=weight(W, R["me"]) * (y + chal(P["mu"], common["img"]) * share) + s.pad(R, W, R["k"], P["th"]))
        if P["round"] == 1:
            R["own"] = b""
            s.auth(R, "begin", W, common, private, old)
            R["ph"][ph] = P | dict(round=2)
            return s.echo(R, "nonce", W, y, True, P["th"])
        R["own"] = y
        return dict(z=y + chal(P["mu"], s.opened(s.auth(R, "nonce", W, common, private, old), R["d"]["f"])) * share)
