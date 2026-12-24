"""The honest coordinator, the judge and the keeper of terms of robust_pingo_inputs.py: Tables C and D of proofs/pingo-robust.md."""
from _robust_pingo_party import *

AHEAD, RUN = 2, 2  # the next pool starts at two blocks that are not revealed, and a turn takes two blocks


class Judge(Party):
    def __init__(s, net, docs=None, name="judge"):
        super().__init__(net, name)
        docs, kid, desc = docs or net.docs, net.pub.kid, net.docs["desc"]
        true = H("kid", docs["rec"]) == kid and docs["rec"]["did"] == H("did", desc) and all(net.valid(v, docs["cert"].get(i), "certify", kid) for i, v in desc["ids"].items())
        s.pub = Public(net.L, desc, docs["rec"]) if true or not s.keeps("record of the key") else None
        if s.pub:
            s.pub.kid = kid

    def digest(s, q): return Signer.digest(s, q)

    def formed(s, q):
        """Terms of a proof or norm need the digest of weights in the summary."""
        v = q["body"].get("v")
        return q["kind"] not in ("proof", "norm") or v["form"] == (s.pub.norm_form(v["zeta"]) if q["kind"] == "norm" else H("form", v["gamma"], v["zeta"]))

    def signed(s, q, who, sig, *more): return s.net.valid(s.pub.desc["claims"][who], sig, *claim(q, s.digest(q), who, *more))

    def rooted(s, q, n, leaf, path):
        pair, rec = tuple(sorted((q["p"], q["j"]))), s.pub.rec
        names, name = s.pub.places(*pair), s.pub.leaves(q)[n]
        fits = lambda x: len(path) == (len(names) - 1).bit_length() and climb(rec["sid"], pair, anchor(rec["sid"], pair, x, leaf), names.index(x), path) == rec["roots"][pair]
        return isinstance(leaf, tuple) == (name == "row") and (fits(name) if s.keeps("place of the leaf") else any(fits(x) for x in names if (x == "row") == (name == "row")))

    @step("q", "who", "n", "term", "last", "leaf", "path")
    def names(s, q, who, n, term, last, leaf, path):
        q = dict(q, kid=s.pub.kid) if s.keeps("kid of the judge") else q
        if not (s.pub.valid(q) and who in (q["p"], q["j"]) and 0 <= n < len(s.pub.leaves(q)) and s.rooted(q, n, leaf, path)):
            raise Refused("form")
        s.need(last_claim=s.signed(q, who, last, "last", n if s.keeps("place in the last claim") else None, term))
        s.need(digest_of_the_terms=s.formed(q))
        s.need(another_term=s.pub.term(q, s.pub.leaves(q)[n], leaf) != term)
        return who


class Lead(Judge):
    def __init__(s, net, K, sizes=(3, 3, 3), link=None, docs=None, audits=4, checks=2, messages=None):
        super().__init__(net, docs, "lead")
        s.K, s.sizes, s.link, s.audits, s.checks = K, list(sizes), link or "lead", audits, checks
        s.named, s.queue, s.stays, s.events, s.hurt, s.certs, s.sigs, s.lost, s.vain, s.made = set(), [], {}, 0, set(), [], [], 0, 0, 0
        s.S, s.event, s.halted, s.tasks, s.cur, s.next, s.old, s.waits, s.beside, s.turns, s.round = None, False, False, [], None, None, None, [], 0, 0, 0
        s.picked, s.fell = 0, set()  # the sets so far, and the events at cheaters, by party and set
        s.hold, s.always, s.messages = 0, False, messages or (lambda n: (b"", b"message %d" % n))

    def mark(s, i):
        s.hurt |= {i} - s.net.C
        if s.S and i in s.S and i not in s.named and i not in s.queue:
            s.events, s.event = s.events + 1, True
            s.fell |= {(i, s.picked)} if i in s.net.C else set()

    def trim(s):
        while len(s.queue) > max(s.pub.f - len(s.named), 0):
            s.queue.remove(min(s.queue, key=s.stays.get))

    def late(s, i):
        if not (i in s.named and s.keeps("named never join") or i in s.queue and s.keeps("one place in the queue")):
            s.mark(i)
            s.stays[i] = s.stays.get(i, 0) + 1
            s.queue.append(i)
            s.trim()

    def name_(s, i):
        s.mark(i)
        s.named.add(i)
        s.queue = [x for x in s.queue if x != i or not s.keeps("named leave the queue")]
        s.trim()

    def report(s, i): return s.keeps("no reports") or s.late(i)
    def certificate(s, **c): return (who := s.names(**c)) and s.name_(who)
    def add(s, kind, pool, b, run): s.tasks.append(dict(kind=kind, pool=pool, b=b, run=run, asks=next(run, None)))
    def open(s, *kinds, pool=None, b=None): return [t for t in s.tasks if (not kinds or t["kind"] in kinds) and pool in (None, t["pool"]) and b in (None, t["b"])]

    def tell(s, who, step, **m):
        got = {i: s.K[i].serve(s.link, step, **m) for i in who}
        return got if step != "close" or s.keeps("no reply to a close") else s.read(got)

    def read(s, got, *fields, sums=(), shows=False):
        """Silence, refusals, complaints on sums and forms. Gives True if all replies serve."""
        for i, x in got.items():
            first = [(p, kind, b) for p, kind, b in sums if i not in p["first"].setdefault((kind, b), {})]
            excused = any(p["first"][kind, b].get(i) for p, kind, b in sums) and s.keeps("a complaint excuses")
            for p, kind, b in first:
                p["first"][kind, b][i] = False
            if x == COMPLAINT and sums:
                p, kind, b = (first or sums)[-1]
                if first or not s.keeps("only as a first reply"):
                    p["first"][kind, b][i] = s.halted = True
                    s.add("singles", p, b, s.singles(p, kind, b, i))
                else:
                    s.late(i)
            elif x is None or shows and isinstance(x, dict) and x.keys() == set(fields) - {"g0", "poly"} and s.keeps("a withheld value is late"):
                excused or s.late(i)
            elif fields and not (isinstance(x, dict) and x.keys() == set(fields)) or x == "junk":
                s.name_(i)
            else:
                continue
            got = dict(got, **{"failed": True})
        return "failed" not in got

    def sized(s, polys):
        """A polynomial of another length names its sender."""
        return {i: "junk" if isinstance(y, (list, tuple)) and len(y) != s.pub.f + 1 else y for i, y in polys.items()}

    def pool(s, p, stays):
        S, s.made = p["S"], s.made + 1
        strings = yield {i: ("begin", dict(kid=s.pub.kid, S=S, sizes=s.sizes, stays=stays)) for i in S}
        if not s.read(strings):
            return
        strings = [strings[i] for i in S]
        pid = p["pid"] = H("pool", s.pub.kid, S, s.sizes, strings)
        sent = yield {i: ("start", dict(strings=strings)) for i in S}
        if not s.read(sent):
            return
        p["d"] = [[sum(sent[i][b][k] for i in S) % Q for k in range(K)] for b, K in enumerate(s.sizes)]
        got = yield {i: ("roots", dict(pid=pid, d=p["d"])) for i in S}
        if failed := [i for i in S if got[i] == dict(failed=True)]:
            s.halted = True
            s.read({i: x for i, x in got.items() if i not in failed}, "roots")
            if not s.keeps("the list waits for all"):
                yield {i: ("toss", dict(pid=pid, roots={j: got[j].get("roots", []) for j in S})) for i in S if i not in failed}
            return s.add("opening", p, 0, s.opening(p, sent, failed))
        if not s.read(got, "roots"):
            return
        p["roots"] = {i: got[i]["roots"] for i in S}
        polys = yield {i: ("toss", dict(pid=pid, roots=p["roots"])) for i in S}
        if s.read(s.sized(polys)):
            p["singles"]["toss", 0] = dict(polys=polys, label=H("list", pid, p["roots"]))
            total = [sum(c) % Q for c in zip(*polys.values())]
            p.update(total=total, tr=H("turn", H("list", pid, p["roots"]), p["d"], total), ready=True)

    def opening(s, p, sent, failed):
        S, pid, pairs = p["S"], p["pid"], set()
        got = yield {i: ("keys", dict(pid=pid)) for i in S}
        if not s.read(got, "keys", "root"):
            return
        mine = lambda i: {*s.pub.inside(S, i), *(tuple(sorted((i, l))) + ("pair",) for l in S if l != i)}
        if s.keeps("senders in P1") and (off := [i for i in S if set(got[i]["keys"]) != {G for G in mine(i) if holder(S, G) == i}]):
            return [s.name_(i) for i in off]
        keys = {G: v for x in got.values() for G, v in x["keys"].items()}
        odd = [i for i in S if H("key tree", pid, i, {G: v for G, v in keys.items() if i in G}) != got[i]["root"]]
        below = yield {i: ("below", dict(pid=pid)) for i in odd}
        s.read(below)
        for i, x in below.items():
            if x:
                G = next((G for G in x if x[G] != keys.get(G)), None)
                if s.keeps("groups in P2") and set(x) != mine(i) or H("key tree", pid, i, x) != got[i]["root"] or G and holder(S, G) == i:
                    s.name_(i)
                elif G is None:
                    continue
                elif (pair := tuple(sorted((i, holder(S, G))))) not in pairs or not s.keeps("one question for a pair"):
                    pairs.add(pair)
                    s.ask(p, "key", 0, *pair, dict(group="pair" if "pair" in G else G), x[G] if pair[0] == i else keys.get(G), None, i)
        if not odd:
            false = [i for i in S if engine(s.pub, S, s.sizes, i, keys) != sent[i]]
            s.name_((false or failed)[0])

    def turn(s, p, blocks):
        S, pid = p["S"], p["pid"]
        got = yield {(i, b): ("commit", dict(pid=pid, b=b, **(dict(total=p["total"]) if b == 0 else {}))) for b in blocks for i in S}
        if not all([s.read({i: got[i, b] for i in S}, "cm", "padded", sums=[(p, "toss", 0)]) for b in blocks]) or s.event or s.halted:
            return
        dg = H("committed", pid, blocks, got)
        polys = yield {i: ("spin", dict(pid=pid, blocks=blocks, dg=dg)) for i in S[:s.pub.f + 1]}
        if s.read(s.sized(polys)):
            tl, total = H("spin label", p["tr"], blocks, dg), [sum(c) % Q for c in zip(*polys.values())]
            p["singles"]["turn", blocks[0]] = dict(polys=polys, label=tl)
            for b in blocks:
                p["turned"].append(dict(b=b, first=blocks[0], tn=H("spin seed", tl, total), sent={i: got[i, b] for i in S}, turn=dict(blocks=blocks, dg=dg, total=total)))

    def block(s, p, x):
        S, pid, b, pub = p["S"], p["pid"], x["b"], s.pub
        ctx, msg = s.messages(len(s.sigs))
        K, s.lost = s.sizes[b], s.lost + 1
        audited = [int(s.net.rng.integers(K))] if s.audits and K > 1 and s.net.rng.integers(s.audits) == 0 else []
        a = lambda k, i: pub.exponent(x["tn"], b, k, i)
        cells, cms = [sum(pub.cells(x["sent"][i]["padded"][k], a(k, i)) for i in S) % 1024 for k in range(K)], {i: x["sent"][i]["cm"] for i in S}
        more = dict(turn=x["turn"]) if b == x["first"] else {}
        got = yield {i: ("reveal", dict(pid=pid, b=b, ctx=ctx, msg=msg, cms=cms, cells=cells, audited=audited, **more)) for i in S}
        if not s.read(got, "sd", "y", sums=[(p, "turn", x["first"])]):
            return
        sds = {i: got[i]["sd"] for i in S}
        middle = lambda i, k: centre((x["sent"][i]["padded"][k] - pad(pub, pid, b, i, sds[i], k)) % 1024)
        for i in S:
            if H("commit", pid, b, i, sds[i]) != cms[i]:
                return s.name_(i)
            if not (sorted(got[i]["y"]) == audited and all(pub.L.short(centred(y), centred(middle(i, k) - pub.L.image(y)), len(S)) for k, y in got[i]["y"].items())):
                return s.late(i)
        scores = yield {i: ("score", dict(pid=pid, b=b, sds=sds)) for i in S}
        if not s.read(scores):
            return
        mu = pub.L.mu(pub.rec["pk"], ctx, msg)
        x.update(mu=mu, ctx=ctx, msg=msg, c=picks(pub, pid, b, S, x["tn"], mu, cells, sds, audited), scores=scores, middle=middle, a=a, ct=H("content", p["tr"], b, mu, cms, cells, x["tn"], audited))
        able = [k for k, c in x["c"].items() if c[0]]
        good = [k for k in able if pub.passes(p["d"][b][k] + sum(scores[i][k] for i in S))]
        if good:
            yield from s.call(p, x, int(s.net.rng.choice(good)), "sign")
        elif able and s.checks and s.net.rng.integers(s.checks) == 0:
            s.add("audit", p, b, s.call(p, x, int(s.net.rng.choice(able)), "audit"))

    def call(s, p, x, k, mode):
        S, pid, b, pub = p["S"], p["pid"], x["b"], s.pub
        o, (c, aux) = {i: x["scores"][i][k] for i in S}, x["c"][k]
        got = yield {i: ("prove", dict(pid=pid, b=b, k=k, mode=mode, **(dict(scores=o) if mode == "sign" else {}))) for i in S}
        if not s.read(got, "proof", "g0", "poly", shows=True):
            return
        vs = {i: pub.brief(pid, b, p["tr"], i, x["ct"], k, mode, c, o[i], got[i]["proof"]) for i in S}
        vw = H("view", x["ct"], k, mode, c, [(pub.sm(vs[j]), got[j]["g0"]) for j in S])
        poly = [sum(coin(vw, j) * got[j]["poly"][n] for j in S) % Q for n in range(pub.f)]
        reads = lambda i, j: mode == "sign" and 0 < (S.index(i) - S.index(j)) % len(S) <= pub.f
        items = lambda i: {j: dict(g0=got[j]["g0"], **(dict(proof=got[j]["proof"], o=o[j]) if reads(i, j) else dict(v=vs[j]))) for j in S}
        p["singles"]["proof", b] = dict(polys={i: got[i]["poly"] for i in S}, bodies={i: dict(v=vs[i], g0=got[i]["g0"]) for i in S})
        out = yield {i: ("answer", dict(pid=pid, b=b, items=items(i), poly=poly)) for i in S}
        for i in [i for i in S if out[i] == COMPLAINT]:
            s.halted = True
            s.add("singles", p, b, s.singles(p, "proof", b, i))
        if s.read({i: y for i, y in out.items() if y != COMPLAINT}, "m" if mode == "sign" else "passed") and mode == "sign" and COMPLAINT not in out.values():
            m = {i: out[i]["m"] for i in S}
            z = sum(m.values()) % Q
            if sig := pub.L.combine(x["mu"], c, aux, z, len(S)):
                s.sigs.append((x["ctx"], x["msg"], sig))
                s.lost -= 1
            e = centred(sum(pub.L.turn(x["middle"](i, k), x["a"](k, i)) for i in S) - pub.L.image(z) + pub.L.times(c, pub.L.t))
            if not sig and pub.L.far(aux, z, e) or s.always:
                s.waits.append((p, x, k, H("answer", vw, poly), m))
                if not s.keeps("close waits"):
                    s.tell(S, "close", pid=pid, b=b)

    def responses(s, p, x, k, vx, m):
        S, pid, b, pub = p["S"], p["pid"], x["b"], s.pub
        one = yield {i: ("enter", dict(pid=pid, b=b)) for i in S}
        if not s.read(one, "v", "x", "g0", "poly", shows=True):
            return
        digest = H("entered", m, one)
        dl = H("dispute", vx, digest)
        two = yield {i: ("tie", dict(pid=pid, b=b, digest=digest)) for i in S}
        if not s.read(two, "psi", "g1", "g0", "poly", shows=True):
            return
        odd = [(i, l) for i, l in combinations(S, 2) if two[i]["psi"][l] != two[l]["psi"][i] and s.keeps("sketches compared")]
        item = lambda i, v, got: dict(v=v, g0=got["g0"], poly=got["poly"])
        norm = {i: item(i, dict(norms(pub, s.net, S, vx, i, one[i]), **({} if s.keeps("digest at the referee") else dict(form=None))), one[i]) for i in S}
        tie = {i: item(i, ties(pub, vx, dl, i, S, x["c"][k][0], x["a"](k, i), one[i]["v"], x["middle"](i, k), m[i], two[i]["psi"], two[i]["g1"]), two[i]) for i in S}
        asks = {i: ("check", dict(pid=pid, b=b, items={j: dict(norm=norm[j], tie=tie[j]) for j in S if j != i})) for i in S}
        got = yield asks | {i: ("look", dict(kid=pub.kid, pid=pid, b=b, S=S, items=tie)) for i in pub.all if i not in S and i not in s.named and s.keeps("R3 goes to all")}
        for i, l in odd:
            s.halted = True
            s.ask(p, "sketch", b, i, l, dict(vx=vx, dl=dl), two[i]["psi"][l], None)
        for i, y in got.items():
            if y != dict(passed=True) and s.read({i: y}, "kind", "owner", "claim"):
                if y["owner"] == i or y["owner"] not in S or y["kind"] not in ("norm", "tie")[i not in S and s.keeps("kind of a complaint"):]:
                    s.name_(i)
                    continue
                it = dict(norm=norm, tie=tie)[y["kind"]][y["owner"]]
                s.halted |= i in S
                s.ask(p, y["kind"], b, y["owner"], i, dict(v=it["v"], g0=it["g0"]), at(it["poly"], i, True), y["claim"])

    def singles(s, p, kind, b, j):
        x = p["singles"][kind, b]
        got = yield {j: ("singles", dict(pid=p["pid"], kind=kind, b=b, polys={o: y for o, y in x["polys"].items() if o != j}))}
        if s.read(got, "owner", "claim"):
            if (o := got[j]["owner"]) == j or o not in x["polys"]:
                return s.name_(j)
            s.ask(p, kind, b, o, j, x["bodies"][o] if kind == "proof" else dict(label=x["label"]), at(x["polys"][o], j, kind == "proof"), got[j]["claim"])

    def ask(s, pool, kind, b, p, j, body, a, complaint, by=None):
        s.add("question " + kind, pool, b, s.question(dict(kind=kind, kid=s.pub.kid, pid=pool["pid"], b=b, S=pool["S"], p=p, j=j, body=body, a=a), complaint, by or j))

    def question(s, q, complaint, by):
        """A dispute of a pair. The reply of the party by gave the question."""
        p, j, key = q["p"], q["j"], q["kind"] == "key"
        if s.keeps("question at the referee") and not s.pub.valid(q):  # (E1), before anything is forwarded
            return s.name_(by)
        head, end = dict(pid=q["pid"], kind=q["kind"], b=q["b"], **(dict(group=q["body"]["group"]) if key else {})), (q["pid"], q["kind"], q["b"], p, j)
        if complaint is None:
            complaint = (yield {j: ("differ", dict(head, p=p, a=q["a"]))})[j]
        if complaint is None or s.keeps("complaint tested first") and not s.signed(q, j, complaint):
            return s.late(j)
        got = yield {p: ("own", dict(head, j=j, complaint=complaint))}
        if not s.read(got):
            return
        if not s.signed(q, p, got[p]) and s.keeps("claim tested first"):
            return s.name_(p)
        if not s.read((yield {j: ("gate", dict(end=end, claim_=got[p]))})):
            return
        got, span = (yield {i: ("sums", dict(end=end)) for i in (p, j)}), (0, len(s.pub.leaves(q)))
        if not s.read({p: got[p]}, "sums") & s.read({j: got[j]}, "sums", "value"):
            return
        if got[j]["value"] == q["a"] and s.keeps("the value differs"):
            return s.name_(j)
        a0 = s.pub.base(q) if s.keeps("less a0") else 0
        last = {i: v if key else (v - a0) % Q for i, v in ((p, q["a"]), (j, got[j]["value"]))}
        for r in range(1, 9):
            wrong = [i for i in (p, j) if len(got[i]["sums"]) != len(parts(*span)) or s.keeps("sums add up") and (got[i]["sums"][0] if key else sum(got[i]["sums"]) % Q) != last[i]]
            odd = [n for n, (x, y) in enumerate(zip(got[p]["sums"], got[j]["sums"])) if x != y]
            if wrong or not odd:
                return [s.name_(i) for i in wrong]
            span, last = parts(*span)[odd[0]], {i: got[i]["sums"][odd[0]] for i in (p, j)}
            if span[1] - span[0] == 1:
                break
            got = yield {i: ("sums", dict(end=end, part=odd[0], **(dict(round_=r) if s.keeps("round of a halving") else {}))) for i in (p, j)}
            if not s.read(got, "sums"):
                return
        got, n = (yield {i: ("opens", dict(end=end, part=odd[0])) for i in (p, j)}), span[0]
        s.read(got, "leaf", "path", "last")
        if not s.formed(q) and s.keeps("digest of the terms"):
            return
        valid = {i: x for i, x in got.items() if x and (not s.keeps("path") or s.rooted(q, n, x["leaf"], x["path"]))}
        for i in (p, j):
            if got[i] and i not in valid or any(s.pub.term(q, s.pub.leaves(q)[n], x["leaf"]) != last[i] for x in valid.values()):
                s.name_(i)
                s.certs += [dict(q=q, who=i, n=n, term=last[i], last=got[i]["last"], leaf=x["leaf"], path=x["path"]) for x in valid.values() if got[i]][:1]

    def fresh_pool(s, stays):
        p = dict(S=s.S, turned=[], todo=list(range(len(s.sizes))), left=len(s.sizes), singles={}, first={}, done=[], ready=False)
        s.add("pool", p, None, s.pool(p, stays))
        return p

    def plan(s):
        if s.event and s.keeps("no pool after an event"):
            s.tasks = [t for t in s.tasks if t["kind"] != "pool"]
        side = s.open("audit", "responses") + [t for t in s.tasks if t["kind"].startswith("question")]
        s.beside *= bool(side)
        for p in filter(None, (s.old, s.cur, s.next)):
            for b in [b for b in p["done"] if not [t for t in s.open(pool=p, b=b) if t["kind"] not in ("singles", "block") or s.keeps("close waits for " + t["kind"])] and not any(w[0] is p and w[1]["b"] == b for w in s.waits)]:
                p["done"].remove(b)
                s.tell(p["S"], "close", pid=p["pid"], b=b)
        if s.waits and not s.open("responses", *(("question norm", "question tie", "question sketch") * s.keeps("one dispute with its questions"))):
            w = s.waits.pop(0)
            s.add("responses", w[0], w[1]["b"], s.responses(*w))
        calm = not s.tasks and not s.waits
        turn = calm and len(s.sigs) > s.turns and not s.keeps("a new set only after an event")
        if s.S is None or s.event and (calm or not s.keeps("drop waits")) or turn:
            free = [i for i in s.pub.all if i not in s.named and i not in s.queue]
            for p in filter(lambda p: p and "pid" in p, (s.old, s.cur, s.next)):
                s.tell(p["S"], "close", pid=p["pid"], b=None)
            if len(s.named) > s.pub.f or len(free) < s.pub.T:
                return False
            s.turns, s.picked = len(s.sigs), s.picked + 1
            s.S = tuple(sorted((free[s.turns % len(free):] + free)[:s.pub.T])) if turn else tuple(free[:s.pub.T])
            s.event = s.halted = False
            s.old, s.cur, s.next = None, s.fresh_pool(None), None
        elif s.halted and calm:
            s.vain, s.halted = s.vain + 1, False
        if s.cur["left"] == 0 and s.next and s.next["ready"]:
            s.old, s.cur, s.next = s.cur, s.next, None
        stop = s.event or s.halted
        if (not stop or not s.keeps("no pool after an event")) and s.cur["ready"] and s.cur["left"] <= AHEAD:
            held = s.old and (s.open(pool=s.old) or any(w[0] is s.old for w in s.waits)) and s.keeps("the older pool has ended")
            if not held and (s.next is None or not s.keeps("one next pool")):
                s.tasks = [t for t in s.tasks if t["kind"] != "pool"]
                s.next = s.fresh_pool(s.cur["pid"] if s.keeps("names the current pool") else None)
        if not stop:
            if s.cur["turned"] and not s.open("block") and not s.waits and s.beside < 2 and s.round >= s.hold:
                x = s.cur["turned"].pop(0)
                s.cur["left"], s.beside = s.cur["left"] - 1, s.beside + bool(side)
                s.cur["done"].append(x["b"])
                s.add("block", s.cur, x["b"], s.block(s.cur, x))
            p = next((p for p in (s.cur, s.next) if p and p["ready"] and p["todo"]), None)
            if p and not s.open("turn") and not s.cur["turned"] and not (s.next and s.next["turned"]) and (p is s.cur or not s.cur["todo"]):
                blocks, p["todo"] = p["todo"][:RUN], p["todo"][RUN:]
                s.add("turn", p, None, s.turn(p, blocks))
        return True

    def run(s, want, rounds=400, between=lambda s: None):
        while s.pub and len(s.sigs) < want and s.round < rounds and s.plan():
            s.round, s.net.clock = s.round + 1, s.net.clock + 1
            between(s)
            for t in [t for t in s.tasks if t["asks"] is not None]:
                got = {to: s.K[to[0] if isinstance(to, tuple) else to].serve(s.link, st, **m) for to, (st, m) in t["asks"].items()}
                try:
                    t["asks"] = t["run"].send(got)
                except StopIteration:
                    t["asks"] = None
            s.tasks = [t for t in s.tasks if t["asks"] is not None]
        return s

    def well(s, want): return len(s.sigs) >= want and not s.hurt and all(s.pub.L.verify(s.pub.rec["pk"], *x) for x in s.sigs)


class Terms(Party):
    """A validator's timer on the term of one coordinator."""

    def __init__(s, net): super().__init__(net, "terms"); s.top, s.chain = 0, {}

    @step("height", "sig")
    def keeps_term(s, height, sig):
        ctx = b"%d" % height
        s.need(new_height=height > s.top, signature=lambda: ctx in s.chain and s.net.L.verify(s.net.pub.rec["pk"], ctx, s.chain[ctx], sig))
        s.top = max(s.top, height)
        return True
