"""Tables B and C for glaze_counted_toy.py: the pool, the three rules and signing."""
from _counted_key import *

HEAD = 1  # bytes of sid in the head of a request (8 in the specification)


def task(g, S, B, r, sn): return dict(g=g, S=list(S), B=B, name=H("task", B, r["K"], sn))
def tied(net, sid, j, toss): return H("tie", net.inner, sid, j, toss)  # an ideal tie with its proof on the key block, which only member j makes
def lengths(*pairs):
    if not all(len(x) == n for x, n in pairs):
        raise Refused("length")


class Host(Holder):
    def bytes(s, *request):
        x = H("hedge", s.key["body"]["lasting"], s.g, s.i, request, s.fresh())
        s.net.tell(*[x][:s.corrupt])
        return x

    def run(s, run, at):
        p = s.runs.pop(run, None)  # a failed step ends the session
        if not p or p["at"] != at:
            raise Refused("order")
        return p

    def on(s, p, out):
        p["at"] += 1
        s.runs[p["nonce"]] = p
        return out

    def filed(s, p): return (p["set"], p["sn"]) if not s.keeps("not by file") else p["set"] if p["spot"] is None else (p["set"], p["spot"])
    def under(s): return (s.g, s.i) if s.keeps("marks by name") else s.last
    def marks(s): return s.held[s.under()] if s.keeps("marks read once") else s.read(*s.under(), s.strings[s.under()])
    def count(s, p): return s.marks().get(s.filed(p), 0)
    def word(s, *w, deal=None): return next((x for x in s.words if x[2:] == w and (x[0] == s.i or not s.keeps("word by number")) and (deal in (None, x[1]) or not s.keeps("word by deal"))), None)
    def marked(s, p): return p["flag"] if s.keeps("flag in pool") else p["sid"][:HEAD] in s.flags

    def mark(s, p):
        """Rule (C1): test, write, and set the flag once the write is durable."""
        if s.marked(p) and s.keeps("mark once") or s.corrupt:
            return
        p["ended"] = True
        s.need(count=s.count(p) < p["r"]["pools"])
        s.held[s.under()] = {**s.marks(), s.filed(p): s.count(p) + 1}
        s.need(durable=not s.net.fail)
        if not s.net.fail:
            s.disk["marks"][s.under()] = dict(s.held[s.under()])
        p["flag"], p["ended"] = True, False
        s.flags.add(p["sid"][:HEAD])

    @step("S", "B", "sn", "sent", "form?", "spot?", "of?")
    def start(s, S, B, sn, sent, form=None, spot=None, of=None):
        if s.key is None or sn not in s.tables or B < 1:
            raise Refused("not held")
        (row, file), spot = s.tables[sn], s.pick("not by place", None, spot)
        r, t = s.row[row], s.tested.get((row, tuple(s.pick("values of the set", S, of))))
        if t is None or s.i not in S or len(t["pair"]) != len(S) or spot is not None and s.desc["sets"][spot] != mask(S):
            raise Refused("not held")
        s.need(rising_set=rising(S), set_size=len(S) == r["T"], keys_differ=len(set(t["pair"])) == len(S))
        s.need(pool_approval=s.word(s.g, tuple(S), B))
        s.words.discard(s.word(s.g, tuple(S), B))
        s.need(pool_size=B * r["K"] <= r["most"], own_task=sent == task(s.g, S, B, r, sn))
        p = dict(S=S, set=mask(S), spot=spot, B=B, sn=sn, file=file, r=r, t=t, task=sent, at=0, flag=False, ended=False, tried=False,
                 form=s.pick("form of the row", r["form"], form), record=H("record", row, r), x=S.index(s.i) if s.place is None else s.place, nonce=s.bytes(0, sent))
        s.need(spent_set=s.count(p) < r["pools"])
        s.runs[p["nonce"]] = p
        return p["nonce"]

    @step("run", "nonces")
    def list(s, run, nonces):
        p, n = s.run(run, 0), s.net
        lengths((nonces, len(p["S"])))
        if nonces[p["x"]] != run:
            raise Refused("own nonce")
        sid, K, x = H("sid", p["task"], nonces), p["r"]["K"], p["x"]
        coins = [[v[x] for v in n.coins(sid, a, len(p["S"]))] for a in range(p["B"] * K)]
        p.update(sid=sid, E=[(e + s.lie.get("E", 0)) % P for e, _ in coins], mu=[m for _, m in coins], true=[e for e, _ in coins], way=[s.bytes(1, a) for a in range(len(coins))], secret=s.bytes(2))
        at = lambda a: a - a % K if "leaves" in s.lie else a
        p["leaves"] = [[n.h("leaf", (sid, s.i, b), at(a), p["way"][a], p["E"][at(a)], p["mu"][at(a)], p["t"]["token"]) for a in range(b * K, b * K + K)] for b in range(p["B"])]
        p["entry"] = [n.h("node", (sid, s.i, b), x) for b, x in enumerate(p["leaves"])], n.h("toss", sid, s.i, p["secret"])
        return s.on(p, p["entry"])

    @step("run", "entries")
    def toss(s, run, entries):
        p = s.run(run, 1)
        lengths((entries, len(p["S"])), *((e[0], p["B"]) for e in entries))
        s.need(own_entry=entries[p["x"]] == p["entry"])
        p.update(entries=entries, after=H("view", p["sid"], entries))
        if p["form"] == "early" and s.keeps("early mark"):
            s.mark(p)
        s.hear("opens", s.i, p["sid"], p["task"]["S"], p["B"] * p["r"]["K"], p["after"])
        return s.on(p, p["secret"])

    @step("run", "secrets")
    def link(s, run, secrets):
        p = s.run(run, 2)
        lengths((secrets, len(p["S"])))
        s.need(own_entry=secrets[p["x"]] == p["secret"], secrets_open=all(H("toss", p["sid"], j, x) == e[1] for j, x, e in zip(p["S"], secrets, p["entries"])))
        p.update(secrets=secrets, toss=H("toss seed", s.g, p["sn"], p["after"], secrets))
        p["l"] = [(m + num(p["toss"]) % P * e) % P for e, m in zip(p["E"], p["mu"])]
        return s.on(p, ([(m + num(p["toss"]) % P * e) % P for e, m in zip(p["true"], p["mu"])], tied(s.net, p["sid"], s.i, p["toss"])))

    @step("run", "links", "ties")
    def check(s, run, links, ties):
        p = s.run(run, 3)
        lengths((links, p["B"] * p["r"]["K"]), (ties, len(p["S"])))
        s.need(ties=all(x == tied(s.net, p["sid"], j, p["toss"]) for j, x in zip(p["S"], ties)))
        p.update(links=links, last=H("view", p["after"], p["secrets"], links, ties))
        return s.on(p, {y: H("echo", p["t"]["pair"][y], s.i, j, p["last"]) for y, j in enumerate(p["S"]) if y != p["x"]})

    @step("run", "tags")
    def ready(s, run, tags):
        """The final check. Its one echo stands for the three echoes of the engine that follow step 5 (toss 2, toss 3 and the last one)."""
        p = s.run(run, 4)
        s.need(echo=all(tags.get(y) == H("echo", p["t"]["pair"][y], j, s.i, p["last"]) for y, j in enumerate(p["S"]) if y != p["x"]),
               links_weighed=s.net.linked(p["sid"], num(p["toss"]) % P, p["links"], len(p["S"])))
        p.update(blocks=[dict(state="fresh") for _ in range(p["B"])], ledger=np.zeros(128, np.int64), calls=0)
        s.done[p["sid"]] = p
        s.hear("passes", p["sid"], p["after"], p["entries"], p["secrets"], p["toss"], p["entry"])
        return True

    @step("sid")
    def take_pool(s, sid):
        p = s.done.get(sid)
        if p is None:
            raise Refused("not held")
        old = [h for h, o in s.pools.items() if o["set"] == p["set"] or not s.keeps("same set")] if s.keeps("one pool a set") else []
        s.need(taken_once="taken" not in p, heads_differ=sid[:HEAD] in old or sid[:HEAD] not in s.pools, spent_pool=s.marked(p) or s.count(p) < p["r"]["pools"])
        for h in old:
            o = s.pools.pop(h)
            [s.retire(o, b) for b in range(o["B"]) if o is not p]
        s.pools[sid[:HEAD]], p["taken"] = p, True
        return True

    def retire(s, p, b):
        if p["blocks"][b]["state"] != "spent":
            p["blocks"][b]["state"] = "spent"
            s.hear("drops", s.i, p["sid"], b)

    def block(s, head, b, state):
        p = s.pools.get(head)
        if p is None or p["ended"] or not 0 <= b < p["B"]:
            raise Refused("head")
        s.need(**{state: p["blocks"][b]["state"] == state})
        return p, p["blocks"][b]

    @step("head", "b")
    def drop(s, head, b):
        if head in s.pools and 0 <= b < s.pools[head]["B"]:
            s.retire(s.pools[head], b)

    @step("head", "b")
    def commit(s, head, b):
        p, x = s.block(head, b, "fresh")
        K, seed = p["r"]["K"], s.bytes(3, head, b)
        made = [s.net.ar.nonce(p["t"], (p["way"][b * K + k], p["toss"], b * K + k), s.bytes(4, head, b, k), not s.corrupt) for k in range(K)]
        x.update(state="committed", seed=seed, y=[y for y, _ in made], cm=s.net.h("pad", p["sid"], s.i, b, seed))
        if s.seen:
            s.seen.cm[p["sid"], b, s.i] = x["cm"]
        return x["cm"], [(w + s.net.pads(p["sid"], s.i, b, seed, k)) % 2048 for k, (_, w) in enumerate(made)]

    def approve(s, g, S, msg, deal, number=None):
        """A word of the caller, for one party and the deal of one dealer, on a message or on a number of blocks. The observer counts it if the number is that of the true deal."""
        number = s.disk["name"] if number is None else number
        s.words.add((number, deal, g, tuple(S), msg))
        if s.seen and g == s.seen.g and number == s.disk["name"] and isinstance(msg, bytes):
            s.seen.approved.add(ML.message_hash(s.seen.pub[0], b"", msg))

    def count_and_drop(s, p, b, lane):
        late, first, p["tried"] = p["form"] == "late" or not s.keeps("early mark"), not p["tried"], True
        if late and s.keeps("late mark") and (first or s.keeps("while unmarked")):
            s.mark(p)
        if s.keeps("late mark") and s.keeps("while unmarked") and not s.marked(p):
            raise Refused("no mark")
        lanes, states = p["r"]["lanes"], ("bound", "scored", "proved") if s.keeps("all states") else ("bound",)
        for o, x in enumerate(p["blocks"]):
            if o != b and x.get("lane") == lane % lanes and x["state"] in states and s.keeps("lane drop"):
                s.retire(p, o)

    @step("head", "b", "e", "word", "mu?", "lane?")
    def reveal(s, head, b, e, word, mu=None, lane=None):
        p, x = s.block(head, b, "committed")
        lane = s.pick("lane of the block", b, lane)
        if not s.keeps("mark last"):
            s.count_and_drop(p, b, lane)
        p["tried"] = p["tried"] or not s.keeps("while unmarked") and not s.word(*word)
        s.need(approval=s.word(*word, deal=p["t"]["deal"]), approval_fits=word[:2] == (s.g, tuple(p["S"])))
        if s.keeps("mark last"):
            s.count_and_drop(p, b, lane)
        mu = s.pick("own digest", ML.message_hash(p["t"]["pub"][0], b"", word[2]), mu)
        x.update(state="bound", e=e, mu=mu, lane=lane % p["r"]["lanes"], content=H("content", p["last"], p["toss"], b, p["S"], mu, e))
        s.hear("binds", s.i, p["sid"], b, x["content"], e)
        return x["seed"]

    @step("head", "b", "cts")
    def score(s, head, b, cts):
        p, x = s.block(head, b, "bound")
        K = p["r"]["K"]
        lengths((cts, K))
        kept = [ct if ST.admissible(PS, ball(ct)) else None for ct in cts]
        o = [(p["E"][b * K + k] + s.net.ar.score(p["t"]["kappa"], (p["way"][b * K + k], p["toss"], b * K + k), ct)) % P if ct else 0 for k, ct in enumerate(kept)]
        s.hear("single", "score", s.i, p["sid"], b, x["content"])
        x.update(state="scored", kept=kept, o=o)
        return o

    @step("head", "b", "k", "sum", "path", "seeds", "scores", "pads?")
    def prove(s, head, b, k, sum, path, seeds, scores, pads=None):
        p, x = s.block(head, b, "scored")
        n, K, S = s.net, p["r"]["K"], p["S"]
        lengths((path, K), (seeds, len(S)), (scores, len(S)), (sum, n.ar.size))
        if not 0 <= k < K:
            raise Refused("head")
        s.tests(p, x, b, k, sum, path, seeds, scores, pads)
        a = b * K + k
        stmt = x["content"], s.i, a, x["kept"][k], x["o"][k], p["l"][a], p["toss"], p["record"]
        at = s.lie.get("leaves", {}).get(b, k)
        s.hear("single", "proof", s.i, p["sid"], b)
        x.update(state="proved", k=k, scores=scores, sums=p["ledger"].copy())
        return p["l"][a], dict(path=p["leaves"][b], at=at, stmt=stmt, proof=n.prove(stmt, p["leaves"][b][at]))

    def tests(s, p, x, b, k, padded, path, seeds, scores, pads):
        """The tests of step 8. A failure spends the block."""
        n, S, sid = s.net, p["S"], p["sid"]
        try:
            pads = s.pick("seeds", H("pads", [H("pad", sid, j, b, v) for j, v in zip(S, seeds)]), pads)
            opened = (padded - np.sum([n.pads(sid, j, b, v, k) for j, v in zip(S, seeds)], 0)) % 2048
            s.need(sum_in_tree=path[k] == H("sum", sid, b, k, padded), bound_digest=H("bound", pads, H("root", path)) == x["e"], own_seed=seeds[p["x"]] == x["seed"],
                   own_score=scores[p["x"]] == x["o"][k], window=n.ar.level <= np.sum(scores) % P < n.ar.level + n.ar.width,
                   steer_again=lambda: (n.ar.steer(p["t"]["pub"], p["file"], x["mu"], opened, len(S)) or [None])[0] == x["kept"][k])
            if x["kept"][k] is None:
                raise Refused("void")
        except Refused:
            s.retire(p, b)
            raise

    def charge(s, p, x, ct):
        """Rule (C2)."""
        add = charge(ball(s.pick("kept challenge", x["kept"][x["k"]], ct))) if s.keeps("each root") else 49 << 16
        p["ledger"] = p["ledger"] + add
        full = ((p["ledger"] if s.keeps("one act") else x["sums"] + add) > p["r"]["U"] << 16).any()
        if full and not s.keeps("charge stays"):
            p["ledger"] = p["ledger"] - add
        s.need(ledger=not full)

    @step("head", "b", "links", "proofs", "ct?")
    def answer(s, head, b, links, proofs, ct=None):
        p, x = s.block(head, b, "proved")
        n, S, k, r = s.net, p["S"], x["k"], p["r"]
        a, x["state"] = b * r["K"] + k, "proved"
        others = [(p["x"] - d) % len(S) for d in range(1, len(S))]
        try:
            s.keeps("charge last") or s.charge(p, x, ct)
            lengths((links, len(S)), (proofs, len(S) - 1))
            s.need(own_link=links[p["x"]] == p["l"][a], links_sum=np.sum(links) % P == p["links"][a])
            for j, m in list(zip(others, proofs))[:None if s.keeps("all proofs") else -1]:
                stmt = s.pick("own statement", (x["content"], S[j], a, x["kept"][k], x["scores"][j], links[j], p["toss"], p["record"]), m["stmt"])
                s.need(proofs=H("node", (p["sid"], S[j], b), m["path"]) == p["entries"][j][0][b] and n.holds(m["proof"], stmt, m["path"][s.pick("leaf place", k, m["at"])]))
            s.keeps("charge last") and s.charge(p, x, ct)
        except Refused:
            s.retire(p, b)
            raise
        x["state"] = "spent"
        label = H("label", (x["content"], k) if s.built("label content") else 0, (x["scores"], links) if s.built("label lists") else 0)
        pair = p["t"]["pair"]
        masks = sum((n.ar.pad(pair[y], label) * (1 if j > s.i else -1) for y, j in enumerate(S) if y != p["x"]), 0)
        s.hear("answers", s.i, p["sid"], b, label, k, x["kept"][k], x["mu"], x["y"][k], p["file"])
        return n.ar.respond(x["y"][k], x["kept"][k], p["t"]["scaled"], masks)
