"""An honest coordinator for gyre_twins_inputs.py, with the rules of Table 2 of proofs/resets-gyre.md. It reads messages and its own book. All that passes its links is public."""
from _gyre_twins import *


class Fail(Exception):
    pass


def shadows(net, t, log, seeds, lead):
    """Members as their disclosed seeds give them, after the first message. A seed that does not give its header gives None."""
    start, dealt, out = log[0]["common"], log[0]["replies"], {}
    for j, seed in seeds.items():
        x = out[j] = Member(net, j, lead is None, t, None, lead or True)
        x.shape(start["M"], start["hellos"], start["objections"])
        x.dealing(seed, dealt[j][3])
        x.seen, out[j] = 1, x if H(x.header) == H(dealt[j][1]) else None
    for j, x in out.items():
        if x:
            x.got = {i: (y.k[j], None, None, None) for i, y in out.items() if y and i != j}
    return out


class Lead(Party):
    def __init__(s, net):
        super().__init__(net, "coordinator")
        s.lied, s.silent, s.gone, s.objections, s.spent, s.sids, s.kept, s.failed, s.logs, s.marks = set(), set(), set(), [], set(), set(), {}, 0, [], set()

    def restart(s):
        """The book comes from the store. A purpose past the lock with no mark counts as failed there."""
        s.marks = s.marks if s.keeps("marks stored") else set()
        s.spent, s.kept = s.spent & s.marks, {k: x for k, x in s.kept.items() if k in s.marks}

    def named(s): return s.lied | s.silent

    def serve(s, t, places, msgs=(), limit=6, draws=None):
        """Opens batches until one does the task. msgs holds pairs of a message and its signed approvals."""
        r, msgs, done = t["rec"], list(msgs), []
        purpose = s.net.purpose(t["new"] or r)
        for _ in range(limit):
            got = {j: x for j in places if j not in s.named() | s.gone and (x := places[j].join(t, draws[j] if draws else s.net.rng.bytes(64)))}
            M = sorted(got)[:r["T"] + r["f"]]
            if len(M) < quorums(r, len(M), r["byte"])["use" if t["new"] else "view"] or purpose in s.spent and t["kind"] != "sign":
                return None
            b = Batch(s, t, {j: got[j][0] for j in M}, {j: got[j][1] for j in M})
            if b.sid in s.sids and s.keeps("sid once"):
                return None
            s.sids.add(b.sid)
            try:
                out = b.run(msgs, done)
                if out:
                    return out
            except Fail:
                s.failed += 1
                if b.locked and purpose not in s.marks and b.wide and s.keeps("further batch"):
                    s.spent.discard(purpose)
                    if s.keeps("drops"):
                        s.kept.pop(purpose, None)


class Batch:
    def __init__(b, lead, t, procs, hellos):
        b.s, b.n, b.t, b.procs, b.r, b.f, b.M, b.kind = lead, lead.net, t, procs, t["rec"], t["rec"]["f"], sorted(procs), t["kind"]
        b.start = dict(M=b.M, hellos=hellos, objections=[o for o in lead.objections if o[0] in procs and o[1] in procs])
        b.sid = H("sid", b.n.task(t), b.M, [hellos[i][0] for i in b.M], [o[:2] for o in b.start["objections"]])
        b.q, b.sealed = quorums(b.r, len(b.M), b.r["byte"]), b.r["byte"] and b.r["byte"][1] and b.kind != "reshare"
        b.q["view"] = b.r["T"] if b.kind == "reshare" else b.q["view"]
        b.wide, b.log, b.P, b.away, b.behind, b.locked, b.vouched, b.late, b.new, b.old, b.used = max(b.q.values()) > b.r["T"], [], b.M, set(), set(), False, None, False, [], {}, set()
        b.seen, b.sent, b.S = dict.fromkeys(b.M, 0), dict.fromkeys(b.M, 0), None
        lead.logs.append(b.log)

    def rule(b, name): return b.s.keeps(name) and b.wide
    def name(b, j, rule=None): b.s.lied |= {j} if rule is None or b.s.keeps(rule) else set()
    def row(b, j, a, z): return [(k, e["kind"], e["common"] | e["own"].get(j, {})) for k, e in enumerate(b.log) if a <= k < z]
    def present(b): return [j for j in b.P if j not in b.s.lied | b.away | b.behind and b.seen[j] >= len(b.log)]
    def steady(b): return [j for j in b.present() if j not in b.s.silent]
    def want(b, kind): return (b.q[kind] if b.s.keeps("step count") else b.r["T"]) if kind in b.q else 2 * b.f + 1 if b.s.keeps("opening count") else b.q["use"]

    def sort(b, who, lock=False):
        answers, b.lacking, last = {}, [], len(b.log) - 1
        for j in who:
            x = b.procs[j].deliver(row=[] if j in b.away else b.row(j, b.seen[j], last + 1))
            b.sent[j] = b.sent[j] if j in b.away else last + 1
            if x is None:
                b.away.add(j), b.s.silent.add(j)
            elif x == END and b.kind != "keygen" and not (lock and b.s.keeps("end at lock")):
                b.behind.add(j), b.s.gone.add(j)
                b.s.keeps("end excused") or b.name(j)
            elif x[0] in ("count", "lack") and (j in b.away or x[0] == "lack"):
                back, k = j in b.away, x[1]
                if not b.seen[j] <= k <= b.sent[j] or not back and (k > last or b.log[k]["kind"] not in ("echoed", "opened", "voted", "sign")):
                    b.name(j)
                    continue
                b.seen[j] = k
                b.away.discard(j)
                if back:
                    continue
                if not b.s.keeps("no lack"):
                    b.log[k]["replies"][j] = x
                if b.wide and (b.log[k]["kind"] == "sign" and (b.s.keeps("names decline") if b.carried(**b.log[k]["common"]) else not b.s.keeps("spares decline")) or b.echo and b.log[k]["kind"] != "sign" and not b.s.keeps("spares lack")):
                    b.name(j)
                elif k == last:
                    b.lacking.append(j)
                else:
                    b.behind.add(j)
                    if b.wide and k in b.old and not b.s.keeps("last lack only"):
                        b.attest(b.old[k], [j])
            else:
                b.seen[j], answers[j] = last + 1, x
                b.log[last]["replies"].setdefault(j, x)
        return answers

    def carried(b, msg, approvals):
        """Whether the message has a transferable approval."""
        return sum(1 <= i <= len(b.r["vk"]) and b.n.valid(b.r["vk"][i - 1], g, "approval", b.n.record(b.r), b.t["pk"], msg) for i, g in approvals.items()) >= b.r["T"] if b.s.keeps("approval tested") else bool(approvals)

    def ask(b, kind, common, own={}, echo=False, sure=False, lock=False):
        """One round. echo says that tags of an echo are due, and sure that ends or seeds are."""
        b.log.append(dict(kind=kind, common=common, own=own, replies={}))
        b.echo, late, b.late = echo, b.late, False
        answers = b.sort([j for j in b.P if j not in b.s.lied | b.behind], lock)
        if late:
            raise Fail
        if b.lacking and b.vouched and b.vouched[0] == len(b.log) - 1 and (b.rule("asks at once") or sure or len(answers) < b.r["T"]):
            b.keep(answers)
            if b.wide and not sure and not b.s.keeps("holds"):      # it asks at once, and relays before it ends the batch or hears from the member
                try:
                    b.attest(b.vouched, b.lacking)
                except Fail:
                    b.late = True
                return answers
            lacking = b.attest(b.vouched, b.lacking)
            answers |= b.sort(lacking, lock)
            [b.name(j) for j in b.lacking]
        return dict(sorted(answers.items()))

    def keep(b, answers):
        gifts = {j: x for j, x in answers.items() if x[0] == "gift"}
        if gifts:
            b.s.kept.setdefault(b.n.purpose(b.t["new"]), (b.sid, b.V, gifts))

    def attest(b, vouched, lacking):
        at, kind, sts = vouched
        signed, newer = {}, lambda j: sum(e["replies"].get(j, END)[0] in ("tags", "shares") for e in b.log[at:])
        for j, st in sts.items():
            if newer(j) > 1:      # older than the member's last two statements
                continue
            x = b.procs[j].deliver(row=[(None, "attest", st)])
            if x and x[0] == "signature" and b.n.valid(b.r["vk"][j - 1], x[1], "statement", st):
                signed[j] = x[1]
            elif x == END and b.kind != "keygen":
                b.s.gone.add(j), b.s.keeps("end excused") or b.name(j)
            elif x:
                b.name(j, "end in keygen" if x == END else "names unsigned")
            else:
                b.s.silent.add(j)
        if len(signed) < b.want(kind):
            raise Fail
        b.log[at]["own"] = {l: x | (dict(senders=list(signed), proofs=list(signed.values()), signed=True) if l in lacking else {}) for l, x in b.log[at]["own"].items()}
        return lacking

    def tagged(b, tags, kind, body):
        """For each member the tags that others made for it. Notes the statements."""
        b.vouched = b.old[len(b.log)] = len(b.log), kind, {j: b.n.statement(kind, b.sid, b.V, body(j)) for j in tags}
        return {l: dict(senders=[j for j in tags if j != l], proofs=[x[l] for j, x in tags.items() if j != l], signed=False) for l in b.P}

    def whole(b, j, x): return isinstance(x, dict) and sorted(x) == [i for i in b.P if i != j]

    def relay(b, answers, kind):
        tags = {j: x[1] for j, x in answers.items() if x[0] == "tags" and b.whole(j, x[1])}
        [b.name(j, "names at vote" if kind == "vote" else "names at echo") for j in answers if j not in tags]
        if len(tags) < b.want(kind):
            raise Fail
        own = b.tagged(tags, kind, lambda j: None)
        b.V = b.V if kind == "vote" else H("view", b.V, "echoed")
        return own

    def decoded(b, answers, kind, size):
        vec = {j: x[1] for j, x in answers.items() if x[0] == kind and field(x[1], size) and (kind == "mask" or b.whole(j, x[2]))}
        good = decode(vec, b.f)
        [b.name(j) for j in answers if j not in (good or vec)]
        return good and (good, vec, mul(lag(tuple(good), (0,)), np.array([vec[j] for j in good]))[0])

    def open(b, answers, kind, size):
        got = b.decoded(answers, "shares", size)
        if got:
            good, vec, v = got
            own = b.tagged({j: answers[j][2] for j in good}, kind, lambda j: H(vec[j]))
            b.V = H("view", b.V, "opened", v)
            return v, {l: x | dict(vectors={j: vec[j] for j in [i for i in good if i != l][:b.f]}) for l, x in own.items()}

    def request(b, blocks, follow=True):
        active = b.steady() if b.log[1:] else [j for j in b.P if j not in b.s.named()]
        if len(active) <= 2 * b.f or len(active) < b.want("view") and follow and b.sealed:
            raise Fail
        if b.sealed and follow:
            pool = [j for j in b.P if j in active or j in b.s.named() and not b.s.keeps("S unnamed") or j in b.s.gone and not b.s.keeps("S undropped")]
            b.S = next((list(x) for x in itertools.combinations(pool, b.q["view"]) if b.s.keeps("S may repeat") or (b.V, x) not in b.used), None)
            if not b.S:
                raise Fail
            b.used.add((b.V, tuple(b.S)))
        return dict(active=active, blocks=list(blocks)) | (dict(S=b.S) if b.sealed and follow else {})

    def object(b, answers):
        """Objections among the answers to the test, and their answers."""
        for j, x in answers.items():
            if x[0] == "objections" and len(b.log) == 2:
                if x[1] and all(l == j and i in b.P and b.n.valid(b.r["vk"][l - 1], g, *b.n.objection(b.r, l, i)) and (l, i) not in [o[:2] for o in b.s.objections] for l, i, g in x[1]):
                    b.s.objections += x[1]
                    b.new += x[1]
                    del b.log[1]["replies"][j]
                else:
                    b.name(j)
        if len(b.log) != 2 or not b.new:
            return None
        got = b.ask("objected", dict(objections=b.new))
        lack = {i for l, i, _ in b.new if got.get(i, END)[0] != "answers" or l not in got[i][1]}
        [b.name(i) for i in lack if i in got]
        if lack:
            raise Fail
        return {j: dict(answers={i: got[i][1][l] for l, i, _ in b.new if l == j}) for j in b.P}

    def round(b, kind, common, own, size):
        """A round of B.3. Gives the sums."""
        sums, blocks = np.zeros(size, np.int64), list(range(1, len(b.P) + 1))
        for _ in range(12):
            req = b.request(blocks)
            answers = b.ask(kind, common | dict(req=req), own)
            plan = {k: (group(req["active"], b.f, k), block(size, len(b.P), k)) for k in blocks}
            fits = lambda j, x: x[0] == "parts" and sorted(x[1]) == [k for k in blocks if j in plan[k][0]] and all(field(v, len(plan[k][1])) for k, v in x[1].items())
            good = {j: x for j, x in answers.items() if fits(j, x)}
            spared = {j: "seal spares " + x[0] for j, x in answers.items() if x[0] == "complaint" or x[0] == "objections" and len(b.log) == 2}
            [b.name(j) for j in answers if j not in good and j not in spared]
            tokens = {j: good[j][2] for j in b.S or () if j in good and b.whole(j, good[j][2])}
            for j in set(b.S or ()) & set(answers) - set(tokens):
                if not b.s.keeps(spared[j]) if j in spared else j in good and (not good[j][2] or b.s.keeps("token count")):
                    b.name(j)
            own = b.object(answers)
            if not own and any(x[0] == "complaint" for x in answers.values()):
                b.vote()
            for k in list(blocks) if len(tokens) == len(b.S or ()) else ():
                G, at = plan[k]
                if set(G) <= set(good):
                    off = lambda i: b.n.seal(xors(tokens[j][i] for j in b.S if j != i), b.sid, i, b.V, b.S, G, k, len(at)) if b.S and b.n.part("seals", 1) else 0
                    sums[at.start:at.stop] = sum(good[i][1][k] - off(i) for i in G) % p
                    blocks.remove(k)
            if len(b.present()) < b.want("view"):
                raise Fail
            if not own and not blocks:
                b.V = H("view", b.V, "sums", sums)
                return sums
            kind, common, own = "answered" if own else "again", {}, own or {}
        raise Fail

    def draw(b): b.V = H("view", b.V, "challenge", int(vals(1, "G", b.V)[0]))

    def echoes(b, answers):
        """The answers where tags on the view are due."""
        for j, x in answers.items():
            if x[0] in ("objections", "complaint") and not b.s.keeps("echo spares " + x[0]) or b.S and j in b.S and not b.s.keeps("tokens in rounds"):
                b.name(j)
        own = b.object(answers)
        if own:
            return b.echoes(b.ask("answered", dict(req=b.request([], False)), own, echo=True))
        if any(x[0] == "complaint" for x in answers.values()):
            b.vote()
        return b.relay(answers, "view")

    def vote(b):
        b.vouched, stop = None, len(b.log)
        got = b.ask("voted", {}, b.relay(b.ask("vote", {}), "vote"), sure=True)
        X = shadows(b.n, b.t, b.log, {j: x[1] for j, x in got.items() if x[0] == "seed"}, b.s)
        for e in b.log[:stop] if b.s.keeps("answers first") else ():
            for j, y in e["replies"].items() if e["kind"] == "objected" else ():
                if X.get(j) and H(y) != H(("answers", {l: X[j].twin().spared(l) for l, i, _ in e["common"]["objections"] if i == j})):
                    X[j] = None
        [b.name(j) if j in got else b.s.silent.add(j) for j in b.P if not X.get(j) and j not in b.s.gone]
        bare = lambda x: H(x[:-1] if x[0] in ("tags", "shares") and b.s.keeps("no tags") or x[0] == "parts" and not b.s.keeps("replays tokens") else x)
        for j in b.P if all(X.get(j) for j in b.P) else ():
            for k in range(1, stop):
                y, x = X[j].deliver(row=b.row(j, k, k + 1)), b.log[k]["replies"].get(j)
                if x and (not y or bare(x) != bare(y)):
                    b.name(j)
        raise Fail

    def run(b, msgs, done):
        s, n, t = b.s, b.n, b.t
        got = b.ask("start", b.start)
        dealt = {j: x for j, x in got.items() if x[0] == "deal" and n.valid(b.r["vk"][j - 1], x[2], "header", b.sid, j, x[1]) and b.whole(j, x[3]) and all(x[1][0][l] == H("parcel", y) for l, y in x[3].items())}
        [b.name(j) for j in got if j not in dealt]
        if len(dealt) < max(b.want("view"), b.want("use")) or not fit(t, len(b.M), len(dealt)):
            raise Fail
        b.P = sorted(dealt)
        common, own = dict(P=b.P, headers={j: x[1:3] for j, x in dealt.items()}), {l: dict(parcels={j: x[3][l] for j, x in dealt.items() if j != l}) for l in b.P}
        b.V = H("view", b.sid, tuple(b.P), [dealt[j][1] for j in b.P], t["pk"])
        if b.kind == "reshare":
            own = b.echoes(b.ask("test", common | dict(req=b.request([], False)), own, echo=True))
            b.lock()
            got = b.ask("echoed", {}, b.relay(b.ask("echoed", {}, own, echo=True), "use"))
            gifts = {j: x for j, x in got.items() if x[0] == "gift" and n.valid(b.r["vk"][j - 1], x[2], "given", n.task(t), b.sid, b.V, x[1]) and x[1] == [H(*y) for y in x[3]]}
            [b.name(j) for j in got if j not in gifts]
            if len(gifts) <= 2 * b.f:
                raise Fail
            b.mark()
            b.keep(gifts)
            return b.sid, b.V, gifts
        (x, y, _), B = SHAPE[b.kind], fit(t, len(b.M), len(b.P))
        g = b.round("test", common, own, B * x)
        live = sum(all(v and root(v) ** 2 % p == v for v in map(int, g[x * k:x * k + x])) for k in range(B))
        g = b.round("sums", dict(sums=g), {}, B * y)
        b.draw()
        g = b.round("sums", dict(sums=g), {}, 2 * B * (x + y))
        b.draw()
        own = b.echoes(b.ask("sums", dict(sums=g, req=b.request([], False)), echo=True))
        ends = b.open(b.ask("echoed", {}, own, sure=True), "ends", 3)
        if not ends or int(ends[0][0]) * int(ends[0][1]) % p != ends[0][2]:
            b.vote()
        b.lock()
        if b.kind == "keygen":
            rho, own = b.use(b.ask("opened", {}, ends[1], echo=True))
            tt, own = b.opening(own, "second", 2)
            pk = int(rho[0]), tuple(map(int, tt))
            name, got = H("name", b.sid, b.V, pk), b.ask("opened", {}, own)
            certs = {j: x[1] for j, x in got.items() if x[0] == "certificate" and n.valid(b.r["vk"][j - 1], x[1], "certificate", n.task(t), pk, name)}
            [b.name(j) for j, x in got.items() if j not in certs and x != END]
            if len(certs) < b.r["T"]:
                raise Fail
            return pk, name, certs
        if b.rule("reads ends"):
            b.ask("opened", {}, ends[1], lock=True)
        else:
            b.log.append(dict(kind="opened", common={}, own=ends[1], replies={}))
            [b.procs[j].deliver(row=b.row(j, b.seen[j], len(b.log))) for j in b.P if j not in s.lied | b.away | b.behind]
            b.sent = dict.fromkeys(b.M, len(b.log))
        while msgs and live:
            msg, approvals = msgs[0]
            b.V, b.vouched = H("view", b.V, "sign", msg), None
            w, own = b.use(b.ask("sign", dict(msg=msg, approvals=approvals), echo=True))
            psi, own = b.opening(own, "second", 2)
            if not b.decoded(b.ask("opened", {}, own), "mask", 1):
                raise Fail
            b.V, live = H("view", b.V, "signed"), live - 1
            done.append((msgs.pop(0)[0], int(w[0]), psi, b.sid))
        return None if msgs else done

    def lock(b):
        b.locked = b.kind != "sign"
        b.s.spent |= {b.n.purpose(b.t["new"] or b.r)} if b.locked else set()

    def mark(b): b.s.marks.add(b.n.purpose(b.t["new"] or b.r))
    def use(b, answers): return b.opening(b.relay(answers, "use"), "first", 1, "echoed")

    def opening(b, own, kind, size, by="opened"):
        if by == "opened" and b.locked:
            b.mark()
        got = b.open(b.ask(by, {}, own), kind, size)
        if not got:
            raise Fail
        return got
