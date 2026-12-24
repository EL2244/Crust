"""The host of moulin_hosts_inputs.py, with the tests of Table B."""
from _moulin_hosts_base import *


class Host(Party):
    def __init__(s, net, I, name, form, vk):
        super().__init__(net, name)
        s.I, s.form, s.vk, s.crash, s.count, s.starts, s.stuck, s.chan = I, form, vk, "", 0, 0, False, s.fresh()
        s.keys, s.share, s.record, s.marks, s.files, s.saved = {}, {}, {}, {}, {}, dict(approvals=[], batches={})
        s.link, s.lk = net.pair("sig")
        s.top = {}  # a note for the judge, which no step reads
        s.approvals, s.runs, s.batches, s.phases = [], {}, {}, {}

    def start(s):
        """A host that keeps approvals or batches over a start reads them back as it first wrote them, unless its store follows each step."""
        if getattr(s.net, "current", False):
            s.saved = dict(approvals=s.approvals, batches=s.batches)
        s.crash, s.runs, s.phases, s.count = "", {}, {}, 0
        s.starts += 1
        s.chan = H(s.fresh() if s.keeps("fresh bytes in the channel") and not s.stuck else b"", s.starts if s.keeps("a counter in the channel") else 0)
        s.approvals = [] if s.keeps("approvals die at a start") else wire(s.saved["approvals"])
        s.batches = {} if s.keeps("batches die at a start") else wire(s.saved["batches"])
        if s.keeps("a start retires first"):
            [s.retire(k) for k in s.files]

    def word(s, sig, *body):
        s.need(sender=s.net.valid(s.vk, sig[1], "word", s.name, s.chan, sig[0], *body), each_word_once_and_in_order=sig[0] == s.count)
        s.count += 1

    def hello(s):
        """The name of the channel and the number of the next word, for the operator."""
        return s.chan, s.count

    def line(s, d): return next((i + 1 for i, k in enumerate(d["keys"]) if k in s.keys), 0)
    def below(s, pub, d, where): s.need(**{"no higher file at " + where: pk(pub) not in s.files or s.files[pk(pub)][0]["order"] <= d["order"]})
    def stands(s, D): return D in s.share and (s.keeps("a damaged share stands") or s.share[D]["whole"])

    def grant(s, **a):
        s.approvals.append(a), s.saved["approvals"].append(wire(a))
        return True

    @step("sig", "order")
    def draw(s, sig, order):
        s.word(sig, "draw", order)
        dk, ek = s.net.pair("kem")
        s.keys[ek] = dict(order=order, bound=set())
        return ek

    def target(s, new):
        i = s.line(new)
        base(formed(new) and new["form"] == s.form and i)
        s.need(exactly_one_own_key=sum(k in s.keys for k in new["keys"]) == 1)
        own = s.keys[new["keys"][i - 1]]
        s.need(keys_serve_one_description=own["bound"] <= {dh(new)}, no_share_at_an_approval=not s.stands(dh(new)))
        return own

    def both(s, old, new):
        s.need(higher_order_at_a_host=new["order"] > old["order"], no_key_in_both=not set(old["keys"]) & set(new["keys"]))
        base(formed(new) and new["form"] == old["form"])

    def held(s, D, t, name):
        """The stored share that an approver means, and the name for its approval."""
        own = s.share.get(D)
        base(own and own["whole"])
        s.need(the_share_gives_tr=tr(own["pub"]) == t)
        s.below(own["pub"], own["desc"], "an approval")
        return own, own["name"] if s.keeps("the name comes from the share") or not name else name

    def under(s, a, D):
        """An approval lies under the own description: the new one for an approval to make or to take, and else that of the stored share."""
        home = a["on"] if a["role"] == "sign" else dh(a["new" if a["role"] == "take" else "old"])
        return home == D or not s.keeps("approvals under their description")

    @step("sig", "new")
    def approve_make(s, sig, new):
        s.word(sig, "make", new)
        own = s.target(new)
        s.need(record_at_an_approval_to_make=dh(new) not in s.record)
        own["bound"].add(dh(new))
        return s.grant(role="take", name=b"", new=new, old=None, pub=None)

    @step("sig", "new", "tr", "old", "file")
    def approve_take(s, sig, new, tr, old, file):
        s.word(sig, "take", new, tr, old)
        own, (d, rep, _) = s.target(new), file
        valid(s, s.I, file, "at an approval")
        s.need(the_file_gives_tr=globals()["tr"](rep[2]) == tr, the_file_names_the_old_description=dh(d) == old)
        s.both(d, new), s.below(rep[2], new, "an approval")
        s.need(record_at_an_approval_to_take=s.record.get(dh(new), (pk(rep[2]),))[0] == pk(rep[2]))
        own["bound"].add(dh(new))
        s.record.setdefault(dh(new), (pk(rep[2]), new))
        s.grant(role="take", name=rep[1], new=new, old=d, pub=rep[2])
        s.top[pk(rep[2])] = max(s.top.get(pk(rep[2]), -1), d["order"])
        return s.take_file(file=file) if s.keeps("a file at an approval is taken") else True

    @step("sig", "desc", "tr", "new", "name?")
    def approve_give(s, sig, desc, tr, new, name=None):
        s.word(sig, "give", desc, tr, new)
        own, name = s.held(desc, tr, name)
        s.both(own["desc"], new)
        return s.grant(role="give", name=name, new=new, old=own["desc"], pub=own["pub"])

    @step("sig", "desc", "tr", "form", "ctx", "msg", "set", "name?", "mu?")
    def approve_message(s, sig, desc, tr, form, ctx, msg, set, name=None, mu=None):
        s.word(sig, "sign", desc, tr, form, ctx, msg, set)
        own, name = s.held(desc, tr, name)
        s.need(context_of_255_bytes=len(ctx) <= 255, first_byte=form != 255)
        return s.grant(role="sign", name=name, M=framed(form, ctx, msg), set=set, mu=None if s.keeps("no call takes mu") else mu, on=desc)

    @step("sig", "M")
    def take_back(s, sig, M):
        s.word(sig, "back", M)
        s.approvals = [a for a in s.approvals if a.get("M") != M]
        return True

    @step("task", "side")
    def key_run(s, task, side):
        """Side is the place in the task: old, or new."""
        role, new = "give" if side == "old" else "take", task["new"]
        fits = lambda a: a["role"] != "sign" and s.under(a, task[side]) and (a["role"] == role or not s.keeps("role")) and (dh(a["new"]) == new or not s.keeps("new description in an approval"))
        a = next((a for a in s.approvals if fits(a) and (a["name"] == task["name"] or not s.keeps("name in an approval of a run"))), None)
        try:
            s.need(an_approval_of_the_run=a)
            base(task["form"] == s.form)
            if side == "old":
                own = s.share.get(task["old"])
                base(own and own["whole"] and own["name"] == task["name"] and kh(own["pub"]) == task["kh"] and s.line(own["desc"]) == own["i"])
                base(rising(task["S"]) and own["i"] in task["S"] and sizes(own["desc"])[0] <= len(task["S"]) and 1 <= task["S"][0] and task["S"][-1] <= len(own["desc"]["keys"]))
                s.below(own["pub"], own["desc"], "a task")
                run = dict(on=task["old"], number=own["i"], side=side, to=new)
            else:
                base(a and dh(a["new"]) == new and a["role"] == "take" and s.line(a["new"]))
                s.need(no_share_at_a_task=not s.stands(new))
                if task["old"]:
                    pub = a["pub"] if s.keeps("the key comes from the file") else task.get("told", a["pub"])
                    base(a["old"] and dh(a["old"]) == task["old"] and kh(pub) == task["kh"] and len(task["S"]) >= sizes(a["old"])[0] and rising(task["S"]) and 1 <= task["S"][0] and task["S"][-1] <= len(a["old"]["keys"]))
                    s.below(pub, a["new"], "a task")
                base(task["old"] or not a["old"])
                run = dict(on=new, number=s.line(a["new"]) + 128 * bool(task["old"]), side=side, old=a["name"], to=new, pub=a["pub"])
        except Refused:
            if a and not s.keeps("a refused task spends none"):
                s.approvals.remove(a)
            raise
        if a and s.keeps("a start spends the approval"):
            s.approvals.remove(a)
        nonce = s.I.join(task, run["number"])
        s.runs[nonce] = run
        return nonce

    @step("nonce", "old?")
    def store(s, nonce, old=None):
        r, out = s.runs.get(nonce), s.I.out.get(nonce)
        base(r and out and r["side"] == "new" and "name" not in r)
        D = dh(out["desc"])
        s.need(the_key_is_on_disk_at_a_write=s.line(out["desc"]), no_share_at_a_write=not s.stands(D))
        s.below(out["pub"], out["desc"], "a write")
        tags = {j: H("stored", k, out["name"], out["i"], j) for j, k in out["pair"].items()}
        if s.crash == "write":
            s.start()
            return None if s.keeps("the write comes before the echo") else tags
        s.share[D] = dict(out, whole=True, old=r["old"] if s.keeps("the old name comes from the approval") or old is None else old)
        s.record.setdefault(D, (pk(out["pub"]), out["desc"]))
        r["name"] = out["name"]
        return tags

    def told(s, own):
        s.need(no_report_without_the_old_name=own["old"] is not None)
        rep = report(own["desc"], own["name"], own["pub"], own["old"] or b"")
        return rep, s.net.sign(s.link, "report", rep)

    @step("nonce", "tags")
    def confirm(s, nonce, tags):
        r = s.runs.pop(nonce, None)
        base(r and "name" in r and r["on"] in s.share)
        own = s.share[r["on"]]
        base(own["name"] == r["name"] and tags == {j: H("stored", k, own["name"], j, own["i"]) for j, k in own["pair"].items()})
        s.marks[r["on"]] = own["name"]
        return s.told(own)

    def marked(s, D):
        marks = [x for d, x in s.marks.items() if d == D or not s.keeps("marks under their description")]
        return s.share[D]["name"] in marks if s.keeps("the mark holds the name") else bool(marks)

    @step("desc")
    def report_again(s, desc):
        base(desc in s.share and s.share[desc]["whole"])
        s.need(a_report_needs_the_mark=lambda: s.marked(desc))
        return s.told(s.share[desc])

    @step("task", "parts?")
    def batch(s, task, parts=None):
        if parts and not s.keeps("a share is read whole"):
            own = next((dict(x, desc=parts) for x in s.share.values() if x["name"] == task["name"]), None)
        else:
            own = s.share.get(task["desc"])
        base(own and own["whole"] and dh(own["desc"]) == task["desc"] and own["name"] == task["name"] and kh(own["pub"]) == task["kh"] and task["form"] == s.form)
        (T, f, N), S, W = sizes(own["desc"]), task["S"], task["W"]
        base(rising(S) and rising(W) and own["i"] in S and 1 <= S[0] and S[-1] <= N and len(S) >= max(T, 2 * f + 1) and (W == S if s.form != "helped" else len(W) == T and set(W) <= set(S)))
        s.below(own["pub"], own["desc"], "a task")
        nonce = s.I.join(task, own["i"], point=own["point"])
        s.runs[nonce] = dict(on=task["desc"], side="batch", noted=own["name"], pub=own["pub"])
        return nonce

    @step("nonce")
    def ready(s, nonce):
        r, out = s.runs.get(nonce), s.I.out.get(nonce)
        base(r and out and r["side"] == "batch")
        s.batches[out["bid"]] = dict(s.runs.pop(nonce), **out, left=[0, 1, 2, 3])
        s.saved["batches"][out["bid"]] = wire(s.batches[out["bid"]])
        return True

    def admits(s, b, M):
        on = lambda a: a["name"] == b["noted"] or not s.keeps("an approval is on the noted name")
        to = lambda a: not a["set"] or a["set"] == b["W"] or not s.keeps("the set in an approval")
        return next((a for a in s.approvals if a["role"] == "sign" and s.under(a, b["on"]) and on(a) and to(a) and (a["M"] == M or not s.keeps("an approval is on this message"))), None)

    def begin(s, b, a, m, M):
        base(a in b["left"] and b["i"] in b["W"])
        b["left"].remove(a)
        s.phases[b["bid"], a], s.I.began[b["bid"], a, b["i"], m] = (m, M), 1
        return True

    @step("bid", "a", "M")
    def request(s, bid, a, M):
        b = s.batches.get(bid)
        base(b)
        ok = s.admits(b, M)
        s.need(an_approval_of_the_message=ok)
        return s.begin(b, a, ok and ok["mu"] or mu(b["pub"], M), M)

    @step("bid", "a", "desc", "rep?")
    def sign_file(s, bid, a, desc, rep=None):
        b, own = s.batches.get(bid), s.share.get(desc)
        base(b and own and own["whole"] and pk(own["pub"]) == pk(b["pub"]))
        s.need(batches_under_their_description=b["on"] == desc, a_file_on_a_batch_of_its_sharing=b["noted"] == own["name"], a_file_needs_the_mark=lambda: s.marked(desc))
        rep = s.told(own)[0] if s.keeps("the report comes from the store") or rep is None else rep
        return s.begin(b, a, mu(b["pub"], filed(rep)), None)

    @step("bid", "a")
    def go_on(s, bid, a):
        """The later rounds of a phase, after the echo of round 1."""
        b, p = s.batches.get(bid), s.phases.pop((bid, a), None)
        base(b and p and s.I.all_began(bid, a, p[0]))
        s.need(a_phase_ends_with_its_approval=lambda: p[1] is None or s.admits(b, p[1]))
        s.I.began[bid, a, b["i"], p[0]] = 2
        return True

    def same(s, a, b): return a == b if s.keeps("the whole public key") else a[0] == b[0]

    @step("file")
    def take_file(s, file):
        valid(s, s.I, file, "at a take")
        key = pk(file[1][2])
        mine = [pk(x["pub"]) for x in [*s.share.values(), *s.approvals, *s.runs.values()] if x.get("pub")] + [k for k, _ in s.record.values()] + list(s.files)
        key = next((k for k in mine if s.same(k, key)), None)
        base(key)
        s.top[key] = max(s.top.get(key, -1), file[0]["order"])
        if key not in s.files or s.files[key][0]["order"] <= file[0]["order"] or not s.keeps("the higher file stays"):
            s.files[key] = file
        if s.crash == "retire":
            return s.start()
        s.retire(key)
        return True

    def end(s, D, toward=False):
        if s.keeps("a give-up ends approvals" if toward else "retiring ends approvals"):
            s.approvals = [a for a in s.approvals if D not in ([dh(a["new"])] + ([] if toward else [a["old"] and dh(a["old"])]) if "new" in a else [] if toward else [a["on"]])]
        if s.keeps("a give-up ends runs" if toward else "retiring ends runs"):
            s.runs = {n: r for n, r in s.runs.items() if D not in (r.get("to"), None if toward else r["on"])}
        if not toward and s.keeps("retiring ends batches"):
            s.batches = {n: b for n, b in s.batches.items() if b["on"] != D}

    def erase(s, D, d):
        s.keys = {k: v for k, v in s.keys.items() if (D not in v["bound"] if s.keeps("only bound keys go") else k not in d["keys"])}
        s.share.pop(D, None), s.marks.pop(D, None), s.record.pop(D, None)

    def retire(s, key):
        top = s.files[key][0]["order"]
        found = {D: d for D, (k, d) in s.record.items() if k == key} | {D: x["desc"] for D, x in s.share.items() if pk(x["pub"]) == key}
        for D, d in found.items():
            if d["order"] < top or d["order"] == top and not s.keeps("only lower orders retire"):
                if D in s.share and pk(s.share[D]["pub"]) != key and s.keeps("a share of another key stays"):
                    s.approvals = [a for a in s.approvals if not (a.get("pub") and pk(a["pub"]) == key and dh(a["new"]) == D)]
                    continue
                s.end(D), s.erase(D, d)

    @step("sig", "new")
    def give_up(s, sig, new):
        s.word(sig, "give up", new)
        D = dh(new)
        s.need(a_give_up_picks_its_target=D in s.record or any(D in v["bound"] for v in s.keys.values()) or any("new" in a and dh(a["new"]) == D for a in s.approvals) or any(r.get("to") == D for r in s.runs.values()))
        s.end(dh(new), True)
        if not (s.stands(dh(new)) and s.keeps("a give-up keeps a share")):
            s.erase(dh(new), new)
        return True
