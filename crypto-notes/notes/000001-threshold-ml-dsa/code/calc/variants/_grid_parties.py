"""Tables A and B of proofs/glaze-grid-nonce.md: the dealer and a signer, with the ideal parts and an observer."""
from _grid_draws import *

ZERO, WIDE = bytes(32), 224


def latents(r, seed, toss, b): return rng("latent", seed, toss, b).standard_normal((r["K"], r["n"] + 1))
def task(g, S, B, r, sn): return H("task", g, S, B, r["K"], sn)
def inside(r, scores): return r["level"] <= sum(scores) % P < r["level"] + WIDE


def score(r, kappa, g, c):
    k = coef(kappa * roots(c))
    base = (r["n"] + 1) / 2 * np.log1p(r["t"]) - r["B"]**2 / 2 / (1 + r["t"])
    return int(np.rint(UNIT * (base - k @ g[:-1] - np.sqrt(max(r["B"]**2 - k @ k, 0)) * g[-1] - r["t"] / 2 * g @ g)))


def lengths(*pairs):
    if not all(len(x) == n for x, n in pairs):
        raise Refused("length")


class World(Net):
    """A log of hash inputs, the coins of the engine, the proofs of scores, what time shows, and the observer's notes, which no party reads."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.pre, n.inner, n.kappa, n.time, n.public, n.widths = {}, n.rng.bytes(32), {}, [], {}, {}
        n.bad, n.once, n.approved, n.draws, n.behind, n.cm, n.bound, n.said, n.ready, n.proved, n.signed, n.honest, n.records = set(), set(), set(), [], {}, {}, {}, {}, {}, {}, 0, set(), {}

    def h(n, kind, *a):
        d = H(kind, *a)
        n.pre.setdefault(d, a)
        return d

    def pub(n, r, record):
        key = record["pk"], r["dev"]
        if key not in n.public:
            n.public[key] = Public(r, record["seed"], t=record["t"])
        return n.public[key]

    def coins(n, sid, count, T):
        """Shares of the exponentials and of the masks of their links, by attempt and place."""
        g = rng(n.inner, sid)
        e, mu = g.integers(0, P, (count, T)), g.integers(0, P, (count, T))
        e[:, -1] = (np.floor(UNIT * g.exponential(size=count)).astype(np.int64) - e[:, :-1].sum(1)) % P
        return e, mu

    def linked(n, sid, lam, links, T):
        e, mu = n.coins(sid, len(links), T)
        return [int(x) for x in links] == [(int(m) + lam * int(x)) % P for x, m in zip(e.sum(1), mu.sum(1))]

    def true(n, r, pub, leaf, toss, ct):
        ctx, k, seed, e, mu, kappa = n.pre[leaf]
        return score(r, n.kappa[kappa], latents(r, seed, toss, ctx[2])[k], pub.ball(ct))

    def prove(n, r, pub, stmt, leaf):
        """A proof exists only if the leaf names the context and the attempt of the statement, and its values meet the statement."""
        content, ctx, k, ct, o, l, toss, record = stmt
        of, at, _, e, mu, _ = n.pre[leaf]
        if (of, at) == (ctx, k) and (mu + num(toss) % P * e - l) % P == 0 and (o - e - n.true(r, pub, leaf, toss, ct)) % P == 0:
            return H("proof", n.inner, stmt, leaf)

    def holds(n, proof, stmt, leaf): return proof == H("proof", n.inner, stmt, leaf)
    def flag(n, claim, broken=True): n.bad.update([claim] if broken else [])

    def single(n, *event):
        n.flag("twice", event in n.once)
        n.once.add(event)

    def passes(n, p):
        """A pool is ready: one record and one list at all honest members, and each secret under its commitment."""
        fixed = all(n.pre.get(e[1]) == (p["sid"], j, x) for j, e, x in zip(p["S"], p["entries"], p["secrets"])) and p["entry"] in p["entries"]
        n.flag("toss", not fixed or n.ready.setdefault(p["sid"], p["after"]) != p["after"])
        n.flag("record", n.records.setdefault(p["sid"], H(p["r"])) != H(p["r"]))

    def binds(n, i, p, b, x):
        """What the log holds behind the digest at the first binding."""
        at = p["sid"], b, x["content"]
        if at not in n.behind:
            pads, root = n.pre.get(x["e"], (None, None))
            cms, leaves = n.pre.get(pads), n.pre.get(root)
            good = cms and leaves and all(c == n.cm.get((p["sid"], b, j)) for c, j in zip(cms[0], p["S"]) if j in n.honest) and all(c in n.pre for c in cms[0])
            n.behind[at] = good and ([n.pre[c][3] for c in cms[0]], [n.pre.get(v) for v in leaves[0]])

    def proves(n, i, p, b, k, ct):
        n.single("proof", i, p["sid"], b)
        n.flag("two picks", n.proved.setdefault((p["sid"], b, p["blocks"][b]["content"], k), ct) != ct)

    def answers(n, i, p, b, x, label):
        r, sid, S, k = p["r"], p["sid"], p["S"], x["k"]
        n.single("answer", i, sid, b), n.single("label", i, label)
        said = n.said.setdefault((sid, b), {})
        said[i] = label
        if all(said.get(j) == label for j in set(S) & n.honest):
            n.signed += 1
            n.flag("message", x["mu"] not in n.approved)
            named, dealt = n.widths[p["g"]]
            n.flag("class", narrower(dealt, r["widths"]) or narrower(dealt, named))
            true, ct = n.behind[sid, b, x["content"]], x["kept"][k]
            s = unpack(true[1][k][3], r["counts"], r["n"]) if true and true[1][k] else None
            if s is not None:
                s = (s - sum(pad(r, r["counts"], "uniform pads" not in n.drop, "pad", sid, j, b, v, k) for j, v in zip(S, true[0]))) % np.array(r["counts"])[:, None]
            n.flag("pick", s is None or (p["pub"].steer(p["file"], x["mu"], p["rows"](s)) or [None])[0] != ct)
            leaves = [n.pre[e[0][b]][1][k] for e in p["entries"]]
            e = n.coins(sid, p["B"] * r["K"], len(S))[0][b * r["K"] + k]
            n.flag("window", not inside(r, [int(e.sum())] + [n.true(r, p["pub"], v, p["toss"], ct) for v in leaves]))


class Holder(Party):
    rows = ROWS

    def pick(s, rule, own, sent): return own if s.keeps(rule) or sent is None else sent
    def record(s, no): return H("record", no, {k: v for k, v in s.rows[no].items() if k != "counts" or s.built("counts in the record")})

    def built(s, rule):
        """A rule on how a value is formed. All parties run one build."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def digest(s, g, e, keys): return H("entry", g, s.record(e["row"]), [e[k] for k in ("party", "S", "share", "kappa")], [keys[j] for j in e["S"]])
    def key_check(s, x, r, cells=False): return check(x, r, cells, not s.built("wide variance on row 0"))

    def test_list(s, rows, sets, holders):
        if not (rising(rows) and set(rows) <= set(s.rows) and rising(sets)):
            raise Refused("list")
        s.need(rows_of_this_file=all(s.rows[x]["file"] == "grid" for x in rows), one_class=len({klass(s.rows[x]) for x in rows}) == 1,
               class_of_the_holders=all((s.rows[x]["T"], s.rows[x]["N"]) == holders for x in rows))
        return [(x, S) for x in rows for S in combinations(range(s.rows[x]["N"]), s.rows[x]["signers"]) if mask(S) in sets or not sets]


class Dealer(Holder):
    """One piece for each set of T - 1 parties, held by the other two. The rest is the share."""

    def deal(s, named, rows, sets, bend=1, most=10**5):
        """Class, list and sets come from the application, and the holders stand at 3 of 4."""
        served = s.test_list(rows, sets, (3, 4))
        n, widths, T, N = own = s.pick("class from the application", named, klass(s.rows[rows[-1]]))
        s.need(class_of_the_key=all(klass(s.rows[x]) == own for x in rows))
        r = {8: SMALL, 256: FULL}[n] | dict(widths=widths, T=T, N=N)
        for left in range(most, -1, -1):
            if not left:
                raise Refused("no deal")
            g, tested = rng("deal", s.fresh(), [s.record(x) for x in rows], sets), {}
            s.pieces = {U: np.rint(g.normal(size=(r["l"] + r["k"], r["n"])) * np.repeat(r["widths"], [r["l"], r["k"]])[:, None]).astype(np.int64) for U in combinations(range(r["N"]), r["T"] - 1)}
            for at, (x, S, i) in enumerate((x, S, i) for x, S in served for i in S):
                share = sum(v * (D // len(set(S) - set(U))) for U, v in s.pieces.items() if i not in U)
                q, rest = s.rows[x], share[drawn(r)] / D
                tested[x, S, i] = share, s.key_check(rest, q)
                if tested[x, S, i][1] is None or s.keeps("leaves at the deal") and (at < len(S) or s.keeps("each rest")) and leaf_sum(rest, tested[x, S, i][1], q) > LN2:
                    break
            else:
                break
        pub, keys = Public(r, g.bytes(32), sum(s.pieces.values())), {(i, j): s.fresh() for i in range(4) for j in range(i, 4)}
        s.public = dict(rows=rows, sets=sets, holders=(3, 4), pk=pub.pk, seed=pub.seed, t=pub.t)
        s.entries = [dict(party=i, row=x, S=S, share=v, kappa=np.rint(k * bend).astype(np.int64)) for (x, S, i), (v, k) in tested.items()]
        s.keys = [{j: keys[min(i, j), max(i, j)] for j in range(4)} for i in range(4)]
        [e.update(digest=s.digest(H("g", pub.pk), e, s.keys[e["party"]])) for e in s.entries]
        s.net.widths[H("g", pub.pk)] = named[1], widths


class Signer(Holder):
    def __init__(s, net, i, disk, corrupt=False, rows=ROWS, reads="wrap"):
        super().__init__(net, i, corrupt)
        s.i, s.disk, s.rows, s.reads, s.lie = i, disk, rows, reads, {}
        s.end()

    def end(s): s.key, s.tested, s.tables, s.runs, s.done, s.pools, s.asked, s.given, s.last, s.stops = None, {}, {}, {}, {}, {}, set(), None, None, set()

    def hear(s, what, *a): return s.corrupt or getattr(s.net, what)(*a)
    def bytes(s, t, *request): return H("hedge", t["keys"][s.i], t["g"], s.i, request, s.fresh())
    def filed(s, row, S): return (row if s.keeps("values of the row") or s.corrupt else 0, tuple(S))
    def pad(s, p, j, b, seed, k): return pad(p["r"], p["counts"], s.built("uniform pads"), "pad", p["sid"], j, b, seed, k)

    @step("public", "keys", "entries")
    def take(s, public, keys, entries):
        s.test_list(public["rows"], public["sets"], public["holders"])
        s.disk.update(public=public, keys=keys, entries=entries)
        return s.load()

    @step()
    def load(s):
        s.key, served = s.disk["public"], s.test_list(*(s.disk["public"][k] for k in ("rows", "sets", "holders")))
        s.g, tested = H("g", s.key["pk"]), {}
        try:
            for e in s.disk["entries"]:
                if e["party"] != s.i or (e["row"], e["S"]) not in served or s.i not in e["S"] or e["digest"] != s.digest(s.g, e, s.disk["keys"]):
                    raise Refused("entry")
                r = s.rows[e["row"]]
                x = e["share"][drawn(r)] / D
                kappa = s.key_check(x, r, not s.built("new variances"))
                s.need(kappa_equal=kappa is not None and (kappa == e["kappa"]).all(), leaves_at_a_load=lambda: leaf_sum(x, e["kappa"], r) <= LN2)
                how = dict(flat="tree", whole="shape of step 1", own="one M")
                w = words(x, e["kappa"], r, **{k: not s.built(v) for k, v in how.items()})
                s.net.kappa[token := H("kappa", e["kappa"])] = w["kappa"]
                tested[s.filed(e["row"], e["S"])] = e | dict(words=w, token=token, keys=s.disk["keys"], g=s.g)
        except Refused:
            s.key = None
            s.stops.add(s.g)
            s.hear("flag", "stopped")
            raise
        s.tested = tested
        return True

    @step("row", "file")
    def install(s, row, file):
        if not s.key or row not in s.key["rows"]:
            raise Refused("not listed")
        r, at = s.rows[row], s.record(row)
        counts = r["counts"] if s.built("trials on the grid") else (2048,) * r["k"]
        picks = [(s.net.pub(r, s.key).steer(file, flow(64, "mu", file, at, x), summed(pad(r | dict(word=16), counts, True, "rate", file, at, x), r, counts)) or [None])[0] for x in range(2)]
        sn = row, H("name", at, H("file", s.key["seed"], file), picks)
        s.tables[s.g, sn] = file
        return sn

    def approve(s, g, S, msg):
        """The word of the caller on a message. It is no part of a request."""
        s.given = g, S, msg
        s.corrupt or g != H("g", s.net.pk) or s.net.approved.add(ML.message_hash(s.net.pk, b"", msg))

    def run(s, run, at):
        p = s.runs.pop(run, None)  # a failed step ends the session
        if not p or p["at"] != at:
            raise Refused("order")
        return p

    def on(s, p, out):
        p["at"] += 1
        s.runs[p["nonce"]] = p
        return out

    @step("S", "B", "sn", "sent", "counts?", "of?")
    def start(s, S, B, sn, sent, counts=None, of=None):
        if not s.key or (s.g, sn) not in s.tables or B < 1 or (tuple(S), B, sn) not in s.asked:
            raise Refused("not held")
        r, t = s.rows[sn[0]], s.tested.get(s.filed(sn[0], s.pick("values of the set", S, of) if not s.corrupt else S))
        if t is None or len(S) != r["signers"] or not rising(S) or s.i not in S:
            raise Refused("not held")
        s.need(own_task=sent == task(s.g, S, B, r, sn))
        counts = s.pick("numbers from the code", r["counts"], counts)
        turn = lambda v, by=0 if s.built("row 0 last") else -1: np.roll(summed(v, r, counts), by, 0)
        p = dict(S=S, B=B, sn=sn, file=s.tables[s.g, sn], g=s.g, r=r, t=t, task=sent, at=0, counts=counts, rows=turn, record=s.record(sn[0]), x=S.index(s.i), pub=s.net.pub(r, s.key), nonce=s.bytes(t, 0, sent))
        s.runs[p["nonce"]] = p
        return p["nonce"]

    @step("run", "nonces")
    def list(s, run, nonces):
        p, n = s.run(run, 0), s.net
        lengths((nonces, len(p["S"])))
        if nonces[p["x"]] != run:
            raise Refused("own nonce")
        sid, K, B = H("sid", p["task"], nonces), p["r"]["K"], p["B"]
        e, mu = (v[:, p["x"]].tolist() for v in n.coins(sid, B * K, len(p["S"])))
        p.update(sid=sid, true=e, E=[(v + s.lie.get("E", 0)) % P for v in e], mu=mu, seeds=[s.bytes(p["t"], 1, sid, b) for b in range(B)], secret=s.bytes(p["t"], 2, sid))
        at = lambda k: 0 if "leaf" in s.lie else k  # a liar names attempt 0 at each place, on a seed of its own
        seed = lambda b, k: p["seeds"][b] if at(k) == k else H("another seed", p["seeds"][b], k)
        p["leaves"] = [[n.h("leaf", (sid, s.i, b), at(k), seed(b, k), p["E"][b * K + at(k)], mu[b * K + at(k)], p["t"]["token"]) for k in range(K)] for b in range(B)]
        p["entry"] = [n.h("node", (sid, s.i, b), x) for b, x in enumerate(p["leaves"])], n.h("toss", sid, s.i, p["secret"])
        return s.on(p, p["entry"])

    @step("run", "entries")
    def toss(s, run, entries):
        p = s.run(run, 1)
        lengths((entries, len(p["S"])), *((e[0], p["B"]) for e in entries))
        s.need(own_entry=entries[p["x"]] == p["entry"])
        p.update(entries=entries, after=H("view", p["sid"], entries))
        return s.on(p, p["secret"])

    @step("run", "secrets")
    def link(s, run, secrets):
        p = s.run(run, 2)
        lengths((secrets, len(p["S"])))
        s.need(secrets_open=all(H("toss", p["sid"], j, x) == e[1] for j, x, e in zip(p["S"], secrets, p["entries"])))
        p.update(secrets=secrets, toss=H("toss seed", p["g"], p["sn"], p["after"], secrets))
        p["l"] = [(m + num(p["toss"]) % P * e) % P for e, m in zip(p["E"], p["mu"])]
        return s.on(p, [(m + num(p["toss"]) % P * e) % P for e, m in zip(p["true"], p["mu"])])

    @step("run", "links")
    def check(s, run, links):
        p = s.run(run, 3)
        lengths((links, p["B"] * p["r"]["K"]))
        p.update(links=links, last=H("view", p["after"], p["secrets"], links))
        return s.on(p, {j: H("echo", p["t"]["keys"][j], s.i, j, p["last"]) for j in p["S"] if j != s.i})

    @step("run", "tags")
    def ready(s, run, tags):
        p = s.run(run, 4)
        s.need(echo=all(tags.get(j) == H("echo", p["t"]["keys"][j], j, s.i, p["last"]) for j in p["S"] if j != s.i), links_weighed=s.net.linked(p["sid"], num(p["toss"]) % P, p["links"], len(p["S"])))
        s.done[p["sid"]] = p
        s.hear("passes", p)
        return True

    @step("sid")
    def take_pool(s, sid):
        p = s.done.get(sid)
        if p is None or sid == s.last:
            raise Refused("not held")
        s.need(taken_once="blocks" not in p)
        p["blocks"], s.pools, s.last = [dict(state="fresh") for _ in range(p["B"])], {sid[:8]: p}, sid
        return True

    def block(s, head, b, state):
        p = s.pools.get(head)
        if p is None or not 0 <= b < p["B"]:
            raise Refused("head")
        s.need(stop=p["g"] not in s.stops, **{state: p["blocks"][b]["state"] == state})
        return p, p["blocks"][b]

    @step("head", "b")
    def drop(s, head, b):
        if head in s.pools and 0 <= b < s.pools[head]["B"]:
            s.pools[head]["blocks"][b]["state"] = "spent"

    @step("head", "b")
    def commit(s, head, b):
        p, x = s.block(head, b, "fresh")
        r, w, sid, keep = p["r"], p["t"]["words"], p["sid"], s.built
        x["state"], call = "spent", s.bytes(p["t"], 3, sid, b)
        seed = H("first", call) if keep("a seed for pads") else p["seeds"][b]
        src, most, g = call if keep("apart from the seed") else seed, 6 * r["K"] + CAP * min(r["K"], 3), latents(r, p["seeds"][b], p["toss"], b)
        good, y, idx, res, count, first, failed, whose = tries(
            np.ascontiguousarray(g[:, :-1]), p["pub"].walked, w["sig"], w["U"], w["pull"], w["phi"], w["walk"], w["order"], w["v"], w["m"], np.array(p["counts"]), w["lift"],
            rng("normal", src).standard_normal((most, r["l"], r["n"])), rng("coin", src).random((most, r["k"], r["n"])),
            CAP, keep("cap for each attempt"), keep("misses"), keep("new y"), keep("new bytes"), keep("erased"), not keep("drop at the cap"))
        if not s.corrupt:
            s.net.time.append(dict(count=count, first=None if s.keeps("one verdict") else first[whose >= 0], failed=None if s.keeps("erased") else (failed[first >= 0], whose[first >= 0])))
            good and s.net.draws.append((p, y, res, g, idx))
        if not good:
            raise Refused("cap")
        x.update(state="committed", seed=seed, y=y[:, :r["l"]], g=g, cm=s.net.h("pad", sid, s.i, b, seed))
        s.net.cm[sid, b, s.i] = x["cm"]
        return x["cm"], [pack((v + s.pad(p, s.i, b, seed, k)) % np.array(p["counts"])[:, None], p["counts"]) for k, v in enumerate(idx)]

    @step("head", "b", "e", "msg?", "mu?")
    def reveal(s, head, b, e, msg=None, mu=None):
        p, x = s.block(head, b, "committed")
        word = s.given or (p["g"], tuple(p["S"]), msg)
        s.need(approval=s.given, approval_fits=word[:2] == (s.pick("key of the pool", p["g"], s.g), tuple(p["S"])))
        mu = s.pick("own digest", p["pub"].digest(word[2]), mu)
        x.update(state="bound", e=e, mu=mu, content=H("content", p["last"], p["toss"], b, p["S"], mu, e))
        s.hear("binds", s.i, p, b, x)
        return x["seed"]

    @step("head", "b", "cts")
    def score(s, head, b, cts):
        p, x = s.block(head, b, "bound")
        K = p["r"]["K"]
        lengths((cts, K))
        kept = [ct if p["pub"].ball(ct) is not None else None for ct in cts]
        o = [(p["E"][b * K + k] + score(p["r"], p["t"]["words"]["kappa"], x["g"][k], p["pub"].ball(ct))) % P if ct else 0 for k, ct in enumerate(kept)]
        s.hear("single", "score", s.i, p["sid"], b, x["content"])
        x.update(state="scored", kept=kept, o=o)
        return o

    @step("head", "b", "k", "sum", "path", "seeds", "scores", "pads?")
    def prove(s, head, b, k, sum, path, seeds, scores, pads=None):
        p, x = s.block(head, b, "scored")
        n, r, S, sid = s.net, p["r"], p["S"], p["sid"]
        lengths((path, r["K"]), (seeds, len(S)), (scores, len(S)), (sum, np.sum([length(N, r["n"]) for N in p["counts"]])))
        padded = unpack(sum, p["counts"], r["n"], "refuse" if s.keeps("well formed") else s.reads)
        if padded is None or not 0 <= k < r["K"]:
            raise Refused("well formed" if padded is None else "head")
        x["state"] = "spent"
        pads = s.pick("seeds", H("pads", [H("pad", sid, j, b, v) for j, v in zip(S, seeds)]), pads)
        opened = (padded - np.sum([s.pad(p, j, b, v, k) for j, v in zip(S, seeds)], 0)) % np.array(p["counts"])[:, None]
        s.need(sum_in_tree=path[k] == H("sum", sid, b, k, sum), bound_digest=H("bound", pads, H("root", path)) == x["e"], own_seed=seeds[p["x"]] == x["seed"], own_score=scores[p["x"]] == x["o"][k],
               window=inside(r, scores), steer_again=lambda: (p["pub"].steer(p["file"], x["mu"], p["rows"](opened)) or [None])[0] == x["kept"][k])
        if x["kept"][k] is None:
            raise Refused("void")
        a, at = b * r["K"] + k, s.lie.get("leaf", {}).get(b, k)
        stmt = x["content"], (sid, s.i, b), k, x["kept"][k], x["o"][k], p["l"][a], p["toss"], p["record"]
        s.hear("proves", s.i, p, b, k, x["kept"][k])
        x.update(state="proved", k=k, scores=scores)
        return p["l"][a], dict(path=p["leaves"][b], at=at, stmt=stmt, proof=n.prove(r, p["pub"], stmt, p["leaves"][b][at]))

    @step("head", "b", "links", "proofs")
    def answer(s, head, b, links, proofs):
        p, x = s.block(head, b, "proved")
        n, S, k, r = s.net, p["S"], x["k"], p["r"]
        a, x["state"] = b * r["K"] + k, "spent"
        lengths((links, len(S)), (proofs, r["T"] - 1))
        s.need(own_link=links[p["x"]] == p["l"][a], links_sum=sum(links) % P == p["links"][a])
        for d, m in enumerate(proofs[:None if s.keeps("all proofs") else -1]):
            j = (p["x"] - d - 1) % len(S)
            stmt = s.pick("own statement", (x["content"], (p["sid"], S[j], b), k, x["kept"][k], x["scores"][j], links[j], p["toss"], p["record"]), m["stmt"])
            s.need(proofs=H("node", (p["sid"], S[j], b), m["path"]) == p["entries"][j][0][b] and n.holds(m["proof"], stmt, m["path"][s.pick("leaf place", k, m["at"])]))
        label = H("label", *((x["content"], k, x["scores"], links) if s.built("label") else ()))
        s.hear("answers", s.i, p, b, x, label)
        masks = sum(rng("mask", p["t"]["keys"][j], label).integers(0, P1, (r["l"], r["n"])) * (1 if j > s.i else -1) for j in S if j != s.i)
        return (x["y"][k] + moved(p, x["kept"][k]) + masks) % P1


def moved(p, ct): return (p["t"]["share"][:p["r"]["l"]] * pow(D, -1, P1) % P1) @ matrix(p["pub"].ball(ct)).T
