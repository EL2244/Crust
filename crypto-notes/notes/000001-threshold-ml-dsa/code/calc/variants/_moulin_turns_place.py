"""Places for moulin_turns_inputs.py, with the tests of Table D. Tests of the base and of Tables A and B are short here. Seven tests of Table B, on channels, requests and answers, have names and can be dropped, and the others cannot.
Jobs, ranks, bars, tickets, rates and erasure run as steps on messages. Key generation, the rounds inside a run, signing, cells, hashes and signatures are ideal, and a row is its sheet."""
from collections import defaultdict

from _inputs_kit import *

CAP, TICKETS = 8, 4      # rows above which a place gives no answer (1,024 in the code), and tickets that it binds (512 in Table D)


def sizes(K): N = len(K[1]); T = N - (N - 1) // 3; return N, T, (T - 1) // 2
def tr_of(pk): return H("tr", pk)
def framed(st, h, d): return (0, st["chain"] + st["gen"], h.to_bytes(8, "little") + d)


def base(ok):
    if not ok:
        raise Refused("base")


class Ideal:
    """Key generation gives a key for each run, and a phase gives a signature on parts from all signers."""

    def __init__(I, net): I.net, I.keys, I.made = net, {}, {}

    def key(I, rid):
        if rid not in I.made:
            sk, I.made[rid] = I.net.pair("sig")
            I.keys[I.made[rid]] = sk
        return I.made[rid]

    def sign(I, task, pk, M, k, parts):
        K = task["inv"]["old"]
        if all(I.net.valid(K[1][j - 1][1], parts.get(j), "part", H(task), pk, M, k) for j in task["S"]):
            return I.net.sign(I.keys[pk], M)


class Place(Party):
    """A line is (name, link key), and a description is (hash of the setting, lines). clock is the clock of its host."""

    def __init__(s, net, I, st, name, keys, clock):
        super().__init__(net, name)
        s.I, s.st, s.sid, (s.sk, s.lk), s.clock = I, st, H(st), keys, clock
        s.view, s.top, s.tr, s.desc, s.i, s.disk, s.gone, s.spent, s.bound = {}, -1, None, None, 0, {}, False, set(), {}
        s.start()

    def start(s):
        s.held, s.bars, s.runs, s.chans, s.seen, s.offered, s.rates = None, {}, defaultdict(list), {}, set(), {}, {}
        if not s.keeps("marks of tickets are on disk"):
            s.spent, s.bound = set(), {}
        s.claims, s.cells, s.sheets, s.open, s.asked, s.latest, s.sent = defaultdict(dict), defaultdict(set), {}, {}, None, {}, 0

    def alive(s): base(s.desc and not s.gone)
    def lasts(s, top): return [h for h in sorted(s.view) if h <= top and s.view[h]["voters"]]
    def named(s, h, k): return s.sid, s.view[h][k]
    def votes(s, top): return {s.named(h, "voters"): h for h in reversed(s.lasts(top))}

    def target(s, top):
        h = max(s.st["launch"] * s.st["E"] - 1, 0)
        return s.named(s.lasts(top)[-1], "next") if s.tr else s.named(h, "voters") if h <= top else None

    def due(s, h): return h >= s.st["launch"] * s.st["E"] and (h % s.st["E"] == s.st["E"] - 1 or bool(s.st["step"]) and h % s.st["step"] == 0)

    @step("block")
    def see(s, block):
        s.view[block["height"]], s.top = block, max(s.top, block["height"])
        for K in [s.named(h, k) for h in s.lasts(s.top) for k in ("voters", "next")] if not s.desc else ():
            if (s.name, s.lk) in K[1]:
                s.desc, s.i = K, K[1].index((s.name, s.lk)) + 1
        for r in [r for rs in s.runs.values() for r in rs if "name" in r and s.clock() < r["bar"] and s.keeps("shares outlast the bar")]:
            r["since"] = s.top
        if s.keeps("drop after an epoch"):
            for k in s.runs:
                s.runs[k] = [r for r in s.runs[k] if s.top < r["since"] + s.st["E"]]
        s.erase()

    @step("height", "digest", "sig", "pk", "M?")
    def signature(s, height, digest, sig, pk, M=None):
        base(s.tr and 0 <= height < 2 ** 64 and len(digest) == 32)
        text = framed(s.st, height, digest) if s.keeps("the string is formed") or M is None else M
        s.need(the_key_gives_tr=tr_of(pk) == s.tr, the_verifier_accepts=s.net.valid(pk, sig, text), the_highest_is_held=not s.held or height > s.held["height"])
        s.held = dict(height=height, digest=digest, sig=sig, pk=pk)
        return True

    def first_due(s, top, K):
        N, T, _ = sizes(K)
        h = s.held["height"] + 1 if s.held else 0
        h = next(x for x in range(max(h, s.st["launch"] * s.st["E"]), max(h, s.st["launch"] * s.st["E"]) + s.st["E"]) if s.due(x))
        late = [x for x in range(top - (N - T + 1) * s.st["D"] + 1) if s.due(x)] if s.keeps("the base follows the view") else []
        return max([h] + late)

    def job(s, kind, top):
        """The ranked committee, whether the job is open, its base and its epoch."""
        E = s.st["E"]
        if kind == "batch":
            h0 = s.first_due(top, s.desc)
            return s.desc, s.desc in s.votes(top), h0, h0 // E
        K, hs = s.target(top), s.lasts(top)
        if K is None:
            return None, False, 0, 0
        fresh = s.named(hs[-1], "next") == K
        fresh &= not (len(hs) > 1 and s.named(hs[-2], "next") == K and s.keeps("base 0 for a list named before"))
        fresh &= bool(s.established(s.named(hs[-1], "voters"))) or not s.keeps("base 0 while the voters lack the key")
        changed = [b // E for a, b in zip(hs, hs[1:]) if s.view[a]["voters"] != s.view[b]["voters"]]
        return K, not s.established(K), hs[-1] if fresh else 0, ([0] + changed)[-1] if s.tr else s.st["launch"]

    def rank(s, kind, line, top, a=None):
        """The rank of a line, or the rank a if one is given, whether it is in range, and whether it has opened."""
        K, _, at, ep = s.job(kind, top)
        N, T, _ = sizes(K)
        a = (line - 1 - ep) % N if a is None else a
        return a, a <= N - T, top >= at + a * s.st["D"] - (s.st["D"] if kind == "batch" and a == 0 else 0)

    def shares(s, name, who=None): return [r for k, rs in s.runs.items() for r in rs if r.get("name") == name and k[1] == (who or k[1])]

    @step("key", "lead", "side", "order", "proof")
    def hello(s, key, lead, side, order, proof):
        """Its part of the name of a new channel, one for each kind of job, line and side."""
        s.alive()
        K = s.target(s.top) if key else s.desc
        base(K and 0 < lead <= len(K[1]) and side in ("old", "new") and s.net.valid(K[1][lead - 1][1], proof, "hello", K, lead, s.desc, s.i, key, side, order))
        s.need(each_opening_once=("hello", K, lead, order) not in s.latest, no_opening_after_a_newer_one=order >= s.latest.get(("hello", K, lead), (-1, 0)))
        s.latest["hello", K, lead] = s.latest["hello", K, lead, order] = order
        s.offered[key, K, lead, side] = (s.fresh(), s.top)
        return s.offered[key, K, lead, side][0]

    def number(s):
        """The order on its links."""
        s.sent += 1
        return s.clock() * s.keeps("the number rises over a start"), s.sent

    def may_bind(s, inv):
        t = (inv["ticket"], inv["new"])
        s.need(a_ticket_serves_one_old_committee=s.bound.get(t, inv["old"]) == inv["old"], the_cap_on_tickets=t in s.bound or len(s.bound) < TICKETS)

    @step("inv", "side", "lead", "chan", "proof", "newest?", "time?", "top?", "rank?")
    def invite(s, inv, side, lead, chan, proof, newest=None, time=None, top=None, rank=None):
        s.alive()
        kind, name, st = inv["kind"], inv["name"], s.st
        K = s.desc if kind == "batch" else s.target(s.top)
        base(K and 0 < lead <= len(K[1]) and chan not in s.seen and s.net.valid(K[1][lead - 1][1], proof, "invite", chan, K, lead, s.desc, s.i, side, inv))
        mine, since = s.offered.get((kind != "batch", K, lead, side), (None, s.top))
        s.need(a_channel_holds_fresh_bytes_of_the_place=mine and chan[1] == mine, the_name_of_a_channel_lapses=s.top < since + st["D"])
        s.seen.add(chan), s.offered.pop((kind != "batch", K, lead, side), None)
        if newest and s.keeps("the signature comes first"):
            s.signature(**newest)
        who, job = (K, lead), "batch" if kind == "batch" else "key"
        base(inv[side] == s.desc and (side == "old" or kind == "move"))
        if kind == "keygen":
            base(not s.tr and s.desc == K)
        elif kind == "batch":
            base(name in s.disk and tr_of(s.disk[name]["pk"]) == s.tr and inv["size"] % 4 == 0 and 0 <= inv["size"] <= 32)
        else:
            base(inv["new"] == K and (side == "old" or (inv["old"] in s.votes(s.top) if s.tr else inv["old"] == K)))
            base(side == "new" or name in s.disk or any(not r["used"] for r in s.shares(name, who)))
        now = s.clock() if s.keeps("time from the clock") or time is None else time
        top = s.top if s.keeps("height from the view") or top is None else top
        a, within, opened = s.rank(kind, lead, top, None if s.keeps("the rank is formed") else rank)
        if kind == "batch":
            base(s.job(kind, top)[1])
        else:
            s.need(the_key_job_is_open=s.job(kind, top)[1])
        s.need(the_rank_is_in_range=within, the_rank_has_opened=opened)
        if kind == "batch":
            s.need(at_least_four_attempts=inv["size"] >= 4, the_batch_size=inv["size"] <= st["size"], four_at_other_ranks=a == 0 or inv["size"] == 4)
        live = [r for r in s.runs[job, who] if kind == "move" and r["inv"]["kind"] == "move" == kind and inv["old"] == inv["new"]]
        live = [r for r in live if (r["sides"] or len(r["had"]) < 2 or not s.keeps("a second side needs a live run")) and (r["inv"] == inv or not s.keeps("a second side has the same invitation"))]
        live = [r for r in live if (side not in r["sides"] or not s.keeps("a second side is missing")) and (side not in r["had"] or not s.keeps("a second side comes once"))]
        second = bool(live) and s.keeps("a second side passes")
        bar = (job, who if s.keeps("a bar names its coordinator") else None) + (() if s.keeps("a bar names nothing else") else (name, inv["old"], s.job(kind, top)[2]))
        if not second:
            s.need(the_bar_has_passed=now >= s.bars.get(bar, 0))
        if kind == "move":
            t = inv["ticket"]
            s.need(a_ticket_names_the_sender=t[0] == K[1][lead - 1][0], a_ticket_is_recent=t[1] in s.lasts(s.top)[-2:])
            if side == "old":
                s.need(a_spent_ticket_is_refused=(t, inv["old"], K) not in s.spent)
            else:
                s.may_bind(inv)
                if not s.keeps("the echo binds a ticket"):
                    s.bound[t, K] = inv["old"]
        if second:
            r = live[-1]
        else:
            s.bars[bar] = now + (st["pi"] * inv["size"] // 4 if kind == "batch" and s.keeps("the bar counts attempts") else st["pi"])
            r, mine = dict(inv=inv, sides={}, had=set(), since=s.top, bar=s.bars[bar]), [x for x in s.runs[job, who] if "name" in x]
            kept = [x for x in mine if x["name"] == name and s.keeps("named shares stay") or not s.keeps("other shares go")]
            [x.update(since=s.top) for x in kept if x["name"] == name]
            s.runs[job, who] = kept + [x for x in s.runs[job, who] if "name" not in x and not s.keeps("one run for each coordinator")] + [r]
        if side == "old" and kind == "move" and name not in s.disk:
            [x.update(used=True) for x in s.shares(name, who)]
        r["sides"][side] = dict(chan=chan, inv=inv)      # sides holds each side with its invitation until it ends, and had keeps each side that was ever admitted
        r["had"].add(side)
        s.chans[chan] = (job, who, side)
        if newest and not s.keeps("the signature comes first"):
            s.signature(**newest)
        return s.fresh()

    def run(s, chan):
        s.alive()
        base(chan in s.chans)
        job, who, side = s.chans[chan]
        found = [r for r in s.runs[job, who] if r["sides"].get(side, {}).get("chan") == chan]
        base(found)
        return found[0], found[0]["sides"][side], side

    @step("chan", "task")
    def task(s, chan, task):
        """The task and all rounds up to the echo of the commit point."""
        r, x, side = s.run(chan)
        inv = x["inv"]
        base("task" not in x and task["inv"] == inv and rising(task["S"]) and rising(task["S2"]) and s.i in task["S" if side == "old" else "S2"])
        base(all(0 < j <= len(inv["old"][1]) for j in task["S"]) and all(0 < j <= len(inv["new"][1]) for j in task["S2"]) and len(task["S"]) >= sizes(inv["old"])[1] and (inv["kind"] != "move" or len(task["S2"]) >= sizes(inv["new"])[1]))
        if inv["kind"] == "move":
            base(not s.tr or tr_of(task["pk"]) == s.tr)
            base(side == "new" or task["pk"] in [y["pk"] for y in ([s.disk[inv["name"]]] if inv["name"] in s.disk else s.shares(inv["name"]))])
        if side == "new":
            s.may_bind(inv)
            s.bound[inv["ticket"], inv["new"]] = inv["old"]
        x["task"] = task
        return s.net.sign(s.sk, "echo", H(task), side)

    @step("chan", "echoes")
    def commit(s, chan, echoes):
        r, x, side = s.run(chan)
        t, inv = x.get("task"), x["inv"]
        base(t and side == "old" and "passed" not in x)
        base(all(s.net.valid(inv[d][1][j - 1][1], echoes.get((d, j)), "echo", H(t), d) for d, S in (("old", t["S"]), ("new", t["S2"])) for j in S))
        x["passed"] = True
        if inv["kind"] == "keygen":
            r.update(name=H(t), pk=s.I.key(H(t)), used=False)
        if inv["kind"] == "batch":
            r.update(left=set(range(inv["size"])), since=s.top)
        return "passed"

    @step("chan")
    def confirm(s, chan):
        r, x, side = s.run(chan)
        inv = x["inv"]
        base(inv["kind"] == "move" and x.pop("passed", None))
        mark = (inv["ticket"], inv["old"], inv["new"])
        s.need(one_confirmation_for_a_ticket=mark not in s.spent)
        s.spent.add(mark)
        del r["sides"][side]
        return {j: s.net.sign(s.sk, "confirm", H(x["task"]), j) for j in x["task"]["S2"]}

    @step("chan", "confs")
    def store(s, chan, confs):
        r, x, side = s.run(chan)
        t, inv = x.get("task"), x["inv"]
        base(t and side == "new")
        base(sum(s.net.valid(inv["old"][1][j - 1][1], confs.get(j), "confirm", H(t), s.i) for j in t["S"]) >= sizes(inv["old"])[1])
        sheet = dict(rid=H(t), new=inv["new"], S2=t["S2"], pk=t["pk"])
        s.disk.setdefault(H(sheet), sheet)
        del r["sides"][side]
        return True

    @step("chan", "height", "k")
    def approve(s, chan, height, k):
        r, x, _ = s.run(chan)
        base(k in r.get("left", ()) and height in s.view and s.due(height))
        r["left"].remove(k)
        return s.net.sign(s.sk, "part", H(x["task"]), s.disk[r["inv"]["name"]]["pk"], framed(s.st, height, H(s.view[height])), k)

    def counted(s, K, need):
        got = {**s.claims[K], **({s.i: tuple((n, tr_of(x["pk"])) for n, x in s.disk.items())} if K == s.desc else {})}
        return sorted(c for c in {c for cs in got.values() for c in cs} if sum(c in cs for cs in got.values()) >= need)

    def established(s, K): return [n for n, t in s.counted(K, sizes(K)[1]) if t == s.tr or not s.tr]
    def wanted(s): return [n for n, _ in s.counted(s.desc, sizes(s.desc)[2] + 1) if n not in s.disk]

    def superseded(s, K):
        v = s.votes(s.top)
        return bool(s.tr) and K in v and any(v[x] > v[K] and s.established(x) for x in v)

    def askable(s): return sorted({s.named(s.lasts(s.top)[-1], "next")} | {K for K in s.votes(s.top) if not s.superseded(K)}, key=H)

    def erase(s):
        if s.desc and not s.corrupt and not s.gone and s.superseded(s.desc):
            s.gone, s.disk, s.runs = True, {}, defaultdict(list)

    def ask(s):
        """Requests, when they are due. The step reads no message."""
        if not s.desc or s.gone:
            return []
        (N, T, _), D = sizes(s.desc), s.st["D"]
        soon = s.job("key", s.top)[1] and s.keeps("it asks often while the key job is open") or s.wanted() or s.top >= s.first_due(s.top, s.desc) + D
        if s.asked is not None and s.top < s.asked + (D if soon else (N - T + 1) * D):
            return []
        s.asked, out = s.top, []
        for K in s.askable():
            for j in range(1, len(K[1]) + 1):
                if (K, j) != (s.desc, s.i):
                    out.append((K, j, s.request(K, j, tuple(s.wanted()) if K == s.desc else ())))
        return out

    def request(s, K, j, want):
        req = dict(nonce=s.fresh(), order=s.number(), to=(K, j), cells=want, sheets=tuple(n for n in want if n not in s.sheets))
        s.open[H(req)] = req
        return dict(req=req, asker=(s.desc, s.i), proof=s.net.sign(s.sk, "ask", s.desc, s.i, req))

    @step("req", "asker", "proof")
    def answer(s, req, asker, proof):
        s.alive()
        K, u = asker
        base(K in {s.named(h, k) for h in s.lasts(s.top) for k in ("voters", "next")} and req["to"] == (s.desc, s.i))
        base(0 < u <= len(K[1]) and s.net.valid(K[1][u - 1][1], proof, "ask", K, u, req) and len(s.disk) <= CAP)
        base(("ask", asker, H(req)) not in s.seen)      # two tests of the link, ahead of the rate
        s.need(no_request_after_a_newer_one=req["order"] >= s.latest.get(asker, (-1, 0)))
        s.seen.add(("ask", asker, H(req)))
        s.latest[asker] = req["order"]
        s.need(one_answer_in_half_a_gap=s.top >= s.rates.get(asker, -99) + s.st["D"] // 2)
        s.rates[asker] = s.top

        def room(*x):
            ok = s.top >= s.rates.get((asker, x), -99) + sizes(s.desc)[2] * s.st["D"] or not s.keeps("cells and sheets are paced")
            s.rates[asker, x] = s.top if ok else s.rates[asker, x]
            return ok
        body = dict(claims=tuple((n, tr_of(x["pk"])) for n, x in s.disk.items()), sheets={n: s.disk[n] for n in req["sheets"] if n in s.disk and room("sheet", n)},
                    cells=tuple(n for n in req["cells"] if K == s.desc and n in s.disk and room("cell", n)))
        more = dict(newest=s.held) if s.held and s.keeps("the signature goes beside answers") else {}
        return dict(id=H(req), body=body, asker=asker, proof=s.net.sign(s.sk, "answer", H(req), body, asker), **more)

    @step("id", "body", "asker", "proof", "newest?")
    def take(s, id, body, asker, proof, newest=None):
        s.alive()
        if newest:
            s.signature(**newest)
        base(id in s.open)
        K, j = s.open[id]["to"]
        base(s.net.valid(K[1][j - 1][1], proof, "answer", id, body, asker))
        s.need(an_answer_names_its_asker=asker == (s.desc, s.i))
        req = s.open.pop(id)
        s.claims[K][j] = body["claims"]
        s.sheets.update({n: x for n, x in body["sheets"].items() if n in req["sheets"] and H(x) == n})
        [s.cells[n].add(j) for n in body["cells"] if n in req["cells"]]
        for n in s.wanted():
            x = s.sheets.get(n)
            if x and sum(j in x["S2"] or s.i in x["S2"] for j in s.cells[n]) > sizes(s.desc)[2]:
                s.disk[n] = x
        s.erase()
        return True
