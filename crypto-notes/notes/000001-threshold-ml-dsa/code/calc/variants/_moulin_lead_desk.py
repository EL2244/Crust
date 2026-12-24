"""The caller of an honest coordinator for moulin_lead_inputs.py, with the tests of Table C."""
from _moulin_lead_party import *

BOUND = lambda f: 5 * 8 * math.sqrt(K * (2 * f + 1))
def nothing(): return dict(cheaters=[], pairs=[], silent=[], lists=[])
def key_file(I, desc, name, pk, old=b""): return dict(desc=desc, report=(H(desc), name, pk, old), sig=I.net.sign(I.kid[pk], 255, (H(desc), name, pk, old)))


class Lead(Party):
    def __init__(s, net, I, host=None, source=None):
        """host is the memory of a machine that is a party too."""
        super().__init__(net, "lead")
        s.I, s.host, s.source, s.top = I, {} if host is None else host, source or s.fresh, {}
        s.sk, s.lk = net.pair("sig")
        s.hedge, s.plan, s.tr, s.live, s.rule, s.due, s.log, s.told = s.fresh(), None, None, {}, Fallback(), [], [], None
        s.grain, s.clock = 1, dict(last=-1)  # the steps of time in one reading of the clock for channels; the reading of the last batch under this link key

    def beside(s):
        """The same coordinator, with its link key and its clock, on a further committee."""
        v = Lead(s.net, s.I, None, s.source)
        v.sk, v.lk, v.grain, v.clock = s.sk, s.lk, s.grain, s.clock
        return v

    @step("tr", "links", "desc")
    def operator(s, tr, links, desc):
        """The word of its operator: the key, the link key of each line in the naming, and the hash of the description."""
        s.tr, s.links, s.want = tr, links, desc

    @step("file")
    def hold(s, file):
        """A key file from anyone."""
        h, _, pk, _ = file["report"]
        s.need(a_file_that_is_taken_has_its_description=H(file["desc"]) == h, a_file_that_is_taken_is_signed=lambda: s.net.valid(pk, file["sig"], 255, file["report"]),
               a_file_that_is_taken_gives_tr=H("tr", pk) == s.tr)
        s.top[s.tr] = max(s.top.get(s.tr, -1), file["desc"]["order"])
        if s.top[s.tr] > s.order and s.keeps("a higher file ends the work"):
            s.ended, s.live = True, {}

    @step("desc", "file?", "reports?", "tr?", "f?")
    def take_sharing(s, desc, file=None, reports=None, tr=None, f=None):
        tr = s.tr if s.keeps("tr from the operator") or tr is None else tr
        s.need(the_description_has_the_hash_of_the_operator=H(desc) == s.want)
        if file:
            h, name, pk, _ = rep = file["report"]
            s.need(the_file_is_signed=lambda: s.net.valid(pk, file["sig"], 255, rep), the_file_is_on_this_description=H(desc) == h)
        else:
            good = [(i, r) for i, r, sig in reports if i in s.links and (s.net.valid(s.links[i], sig, "report", r) or not s.keeps("a report comes under the link key"))]
            base(good)
            lines = lambda x: [i for i, r in good if r == x or not s.keeps("T lines on one report")]
            count = lambda x: len(set(lines(x)) if s.keeps("reports of distinct lines") else lines(x))
            h, name, pk, _ = rep = max((r for i, r in good), key=count)
            s.need(T_reports=count(rep) >= desc["T"], reports_are_on_this_description=H(desc) == h)
        s.need(its_key_gives_tr=H("tr", pk) == tr, no_file_of_higher_order=s.top.get(tr, -1) <= desc["order"])
        s.order, s.ended = desc["order"], False
        s.h, s.sname, s.pk, s.N, s.T, s.helped = H(desc), name, pk, len(desc["keys"]), desc["T"], desc["helped"]
        s.f = desc["f"] if s.keeps("f from the description") or f is None else f
        T, old = max(desc["T"], 2 * s.f + 1), s.plan
        s.plan, s.live, s.due, s.rule = Plan(s, s.N, T, s.f), {}, [], Fallback()
        if old and not s.keeps("a new state for each committee"):
            s.plan.id = set(old.id)
        return True

    @step("found")
    def outside(s, found):
        s.need(findings_from_its_own_batches=False)
        s.plan.note(found)

    @step("now")
    def time(s, now):
        s.need(its_own_clock=False)
        s.told = now

    def now(s): return max(s.I.now, s.told or 0)
    def reading(s): return s.now() // s.grain
    def salt(s, b, n):
        parts = (s.source() if s.keeps("fresh bytes in a salt") else b"", b["rid"] if s.keeps("rid in a salt") else b"", n if s.keeps("the number in a salt") else 0)
        return H("salt", s.hedge if s.keeps("the hedge in a salt") else b"", parts)

    def out(s, b, x, bodies, rnd=None):
        x["inbox"], x["until"] = {}, s.now() + (WAIT - 4 if s.keeps("it waits less than the parties") else 2 * WAIT)
        return {i: frame(s.net, s.sk, 0, b["chan"][i], s.lk, b["name"], x["phase"], x["round"] if rnd is None else rnd, body, i) for i, body in bodies.items()}

    def settle(s):
        for found in s.due:
            s.plan.note(found)
            if not s.keeps("Note once"):
                s.plan.note(found)
        s.due = []

    @step("helpers", "set?")
    def open(s, helpers, **msg):
        """A batch. With helpers it runs on more parties than will sign, as a packed batch does."""
        if s.ended:
            return "ended"
        s.need(one_batch_at_a_time=not s.live, one_batch_on_a_reading=s.reading() > s.clock["last"])
        if s.keeps("Note before Choose"):
            s.settle()
        pick = s.plan.choose()
        s.settle()
        if pick is None:
            return "none"
        W = pick[0] if s.keeps("sets from Choose") or "set" not in msg else msg["set"]
        S = sorted(set(W) | set(pick[1][:len(W) + helpers])) if helpers else W
        G = sorted(sorted(W, key=lambda i: i in s.plan.late)[:s.T]) if s.helped else W
        task = dict(desc=s.h, name=s.sname, pk=s.pk, S=S, W=W, G=G)
        chan = {i: H(s.source() if s.keeps("bytes of the coordinator in a channel") else b"", s.reading() if s.keeps("the clock in a channel") else 0, i if s.keeps("the line in a channel") else 0) for i in S}
        b = dict(task=task, name=H(task), chan=chan, phase=0, round=0, born=s.now(), phases={}, got={}, id=len(s.log), due=False)
        s.live[b["id"]], s.clock["last"] = b, s.reading()
        s.log.append(dict(S=S, W=W, G=G))
        return b["id"], s.out(b, b, {i: dict(desc=s.h) for i in S}, -1)

    def awaited(s, b, x):
        t = b["task"]
        return t["W"] if x is not b or x["round"] >= 6 and not b.get("ending") else t["S"]

    @step("fr", "key?")
    def take(s, fr, key=None):
        i = fr["sender"]
        b = next((b for b in s.live.values() if b["chan"].get(i) == fr["chan"]), None)
        base(b)
        key = s.links.get(i) if s.keeps("the link key of the line") or key is None else key
        s.need(the_link_key_of_the_line=lambda: signed(s.net, key, fr), the_frame_names_this_coordinator=fr["lead"] == s.lk, the_frame_names_the_batch=fr["batch"] == b["name"])
        x = b["phases"].get(fr["phase"], b if not fr["phase"] else None) if s.keeps("the frame names the phase") else list(b["phases"].values())[-1] if b["phases"] else b
        base(x and i in s.awaited(b, x) and s.now() <= x["until"])
        s.need(the_frame_names_the_round=fr["round"] == x["round"], a_copy_is_dropped=i not in x["inbox"])
        x["inbox"][i] = fr["body"]
        return True

    @step("id", "phase", "i")
    def notice(s, id, phase, i):
        """The transport tells of a refusal, a restart or a lost channel."""
        s.need(a_notice_is_silence=False)
        b = s.live[id]
        (b["phases"][phase] if phase else b)["inbox"].setdefault(i, {})

    def formed(s, b, x, i, m):
        t, n, f = b["task"], x["round"], s.f
        tags = lambda: isinstance(m.get("tags"), dict) and set(m["tags"]) == set(t["W"]) - {i} and all(isinstance(v, bytes) and len(v) == 32 for v in m["tags"].values())
        ints = lambda key, c: isinstance(m.get(key), list) and len(m[key]) == c and all(map(is_int, m[key]))
        d = 2 * K if i in dealers(t, f) else 0
        if not isinstance(m, dict):
            return False
        if x is b and n == 0:
            return set(m) == {"bytes"} and isinstance(m["bytes"], bytes) and len(m["bytes"]) == 32
        if b.get("ending"):
            return set(m) == {"seeds", "keys"} and len(m["seeds"]) == d and set(m["keys"]) == set(t["S"]) - {i}
        if x is not b:
            return (set(m) == {"terms"} and ints("terms", len(x["I"])) if x["kind"] == 3 else set(m) == {"tags"} and tags() if n == 1 else
                    set(m) == {"share", "tags"} and ints("share", len(x["I"])) and tags() if n == 2 else set(m) == {"share"} and ints("share", len(x["left"])))
        return (set(m) == {"nonce", "seeds"} and isinstance(m["nonce"], bytes) and len(m["seeds"]) == d, set(m) == {"keys"} and set(m.get("keys", ())) == set(t["S"]) - {i},
                set(m) == {"vals", "tags"} and ints("vals", d) and tags(), set(m) == {"open"} and list(m.get("open", ())) == (b.get("audit") if d else []),
                set(m) == {"tags"} and tags(), set(m) == {"share", "tags"} and ints("share", 1) and tags())[n - 1]

    def heard(s, b, x, last=False):
        """Algorithm 9. After a last reply only complaints on another party count."""
        found, S = nothing(), b["task"]["S" if s.keeps("names are read on the set of the task") else "W"]
        for i in s.awaited(b, x):
            m = x["inbox"].get(i)
            if isinstance(m, tuple) and len(m) == 2 and m[0] == "complaint" and m[1] in S and m[1] != i:
                found["pairs"].append(frozenset((i, m[1])))
            elif not last and m is None:
                found["silent"].append(i)
            elif not last and not s.formed(b, x, i, m):
                found["cheaters"].append(i)
        return found

    def fail(s, b, found):
        del s.live[b["id"]]
        s.log[b["id"]]["found"] = found
        if any(found.values()):
            s.due.append(found)
        s.plan.failed = True
        return "failed"

    def replies(s, b, x, common, to):
        bodies = {i: dict(common=common, private={j: m["tags"][i] for j, m in x["inbox"].items() if j != i and i in m.get("tags", ())}) for i in to}
        out = s.out(b, x, bodies)
        x["round"] += 1
        return out

    @step("id")
    def close(s, id):
        """The end of a round of a batch."""
        b = s.live[id]
        t, n, got, f = b["task"], b["round"], b["inbox"], s.f
        found = s.heard(b, b)
        if any(found.values()):
            return s.fail(b, found)
        if b.get("ending"):
            return s.fail(b, s.replay(b, got))
        b["got"][n] = got
        if n == 0:
            b["chan"] = {i: a + got[i]["bytes"] for i, a in b["chan"].items()}
            b["round"] = 1
            return s.out(b, b, {i: t for i in t["S"]}, 0)
        if n == 1:
            common = {i: m["nonce"] for i, m in got.items()}
            common = {i: common[i] for i in t["S"]}
            b["rid"] = H(t, common)
            b["salts"] = [s.salt(b, 1), s.salt(b, 2)]
        elif n in (2, 3):
            common = dict(salt=b["salts"][n - 2])
            if n == 2 and not s.keeps("salts stay secret until sent"):
                common["next"] = b["salts"][1]
            b["audit"] = audited(b["rid"], b["salts"][1])
        elif n == 4:
            D = dealers(t, f)
            found["cheaters"] = [i for i in D if any(H("seed", x) != b["got"][1][i]["seeds"][p] for p, x in got[i]["open"].items())]
            if found["cheaters"]:
                return s.fail(b, found)
            total = lambda p: sum(b["got"][3][i]["vals"][p] for i in D)
            e = {p: sum(dither(got[i]["open"][p], b["rid"], b["salts"][0]) for i in D) for p in b["audit"]}
            if any(s.I.error(b["rid"], p, total(p), e[p]) for p in e) or abs(sum(e.values())) > BOUND(f):
                b["ending"], b["round"] = True, 100 + n
                return s.out(b, b, {i: "End" for i in t["S"]}, n)
            rest = [p for p in range(2 * K) if p not in e]
            s.I.bad[b["rid"]] = {a for a, p in enumerate(rest) if abs((s.I.error(b["rid"], p, total(p), 0) + 999) % PRIME - 999) > 64 * len(D)}
            s.log[id]["spoiled"] = len(s.I.bad[b["rid"]])
            common = {}
        elif n == 5:
            common = {}
        else:
            common = dict(list={i: got[i]["share"] for i in t["W"]})
            if not fits({i: v[0] for i, v in common["list"].items()}, f):
                return s.fail(b, dict(nothing(), lists=[{i: v[0] for i, v in common["list"].items()}]))
            b["due"] = b
        out = s.replies(b, b, common, t["S"] if n < 5 else t["W"])
        if n == 1 and s.keeps("rid names the batch"):  # from round 2 on
            b["name"] = b["rid"]
        return out

    def replay(s, b, got):
        """Algorithm 10, steps 2 to 4."""
        found, S = nothing(), b["task"]["S"]
        found["cheaters"] = [i for i in S if [H("seed", x) for x in got[i]["seeds"]] != b["got"][1][i]["seeds"] or {j: H("key", k) for j, k in got[i]["keys"].items()} != b["got"][2][i]["keys"]]
        found["pairs"] = [frozenset((i, j)) for i in S for j in S if i < j and got[i]["keys"][j] != got[j]["keys"][i]]
        if not any(found.values()):
            found["cheaters"] = [i for i in S if b["got"][3][i]["vals"] != [rounded(i, p, x, got[i]["keys"], b["rid"], b["salts"][0]) for p, x in enumerate(got[i]["seeds"])]]
        return found

    @step("id")
    def complaints(s, id):
        """The answers to a last reply."""
        b = s.live[id]
        found, b["due"] = s.heard(b, b["due"], True) if b["due"] else nothing(), False
        return s.fail(b, found) if found["pairs"] else True

    @step("id", "n", "M", "request", "three", "counts?")
    def request(s, id, n, M, request, three, counts=None):
        """A word of the application."""
        b = s.live[id]
        s.need(complaints_come_first=not b["due"], one_phase_at_a_time=all(x["done"] for x in b["phases"].values()))
        left = s.host.setdefault((b["rid"], "lead" if s.keeps("the batch of its own role") else ""), set(range(K)))
        if not left or s.keeps("it retires a batch in time") and s.now() + 3 * WAIT > b["born"] + life(s):
            del s.live[id]
            return "retired"
        request = request if s.keeps("a retry keeps the name") else M
        if counts is not None and not s.keeps("counts from its own log"):
            s.rule.rows[request] = counts
        kind = s.rule.kind(request, s.plan.failed or s.plan.wide) if three else 6
        I = sorted(left)[:min(n, 5 - s.rule.rows.get(request, 0)) if kind == 3 else n]
        left -= set(I)
        x = b["phases"][len(b["phases"]) + 1] = dict(phase=len(b["phases"]) + 1, round=1, I=I, left=I, M=M, kind=kind, request=request, done=False)
        return x["phase"], kind, s.out(b, x, {i: dict(I=I, M=M, kind=kind) for i in b["task"]["W"]}, 0)

    @step("id", "phase")
    def online(s, id, phase):
        """The end of a round of a phase. A list of booleans tells which attempts signed."""
        b = s.live[id]
        x, W = b["phases"][phase], b["task"]["W"]
        got, found = x["inbox"], s.heard(b, x)
        lists = [{i: got[i]["share"][k] for i in W} for k in range(len(x["left"]))] if not any(found.values()) and x["kind"] == 6 and x["round"] > 1 else []
        if any(found.values()) or not all(fits(c, s.f) for c in lists):
            s.rule.count(x["request"], x["kind"], len(x["I"]), 0, False)
            return s.fail(b, found if any(found.values()) else dict(found, lists=lists))
        if x["kind"] == 6 and x["round"] < 3:
            out = s.replies(b, x, dict(list={i: got[i]["share"] for i in W}) if x["round"] == 2 else {}, W)
            if x["round"] == 3:
                x["left"] = [a for a in x["I"] if s.I.accepts(b["rid"], a)]
                if not x["left"]:
                    x["done"], b["due"] = True, x
                    s.rule.count(x["request"], 6, len(x["I"]), 0, False)
            return out
        z = [at(c, 0) for c in lists] if lists else [sum(got[i]["terms"][k] for i in W) % PRIME for k in range(len(x["I"]))]
        ok = [s.I.verifies(s.pk, b["rid"], a, x["M"], v) for a, v in zip(x["left"], z)]
        x["done"], s.plan.failed = True, s.plan.failed and not any(ok)
        s.rule.count(x["request"], x["kind"], len(x["I"]), sum(ok), x["kind"] == 3 and any(not any(got[i]["terms"]) for i in W))
        return ok
