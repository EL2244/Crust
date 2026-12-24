"""Parties of the toy for a host under the joint test. Engine, toss, samples and proofs are ideal: a sample is a handle to values in the box of the net,
and a proof is checked on these values. A backend gives keys, nonces, scores, picks and responses."""
from _inputs_kit import *

P, DELTA, RANGE = 240 * 8380417 * 2 ** 13 + 1, 2.0 ** -20, 4 ** 12


def verdict(rule, xi, c, cc, tau):
    phi = (int(rule[-1]) - sum(int(a) * int(x) for a, x in zip(rule[:-1], c)) - tau * int(xi[0]) - sum(int(a) * int(x) for a, x in zip(xi[1:], cc))) % P
    return "yes" if phi < RANGE else "no" if P - 1 - phi < RANGE else "none"


class World(Net):
    def setup(n, a, row):
        n.a, n.row, n.box, n.pre, n.sent, n.events, n.coins, n.tosses, n.answers = a, row, {}, {}, {}, set(), {}, {}, {}

    def hash(n, *x):
        h = H(*x)
        n.pre.setdefault(h, x)
        return h

    def seal(n, values):
        handle = n.rng.bytes(16)
        n.box[handle] = values
        return handle

    def spend(n, party, place, handle):
        if n.sent.setdefault((party.name, place), handle) != handle and not party.corrupt:
            n.events.add("two samples at a place")

    def coin(n, sid, S, k):
        if (sid, k) not in n.coins:
            e = n.a.coin(H("coin", sid, k))
            part = [int(x) for x in n.rng.integers(0, P, len(S) - 1)]
            n.coins[sid, k] = e, dict(zip(S, part + [(e - sum(part)) % P]))
        return n.coins[sid, k]

    def toss(n, sid, nodes):
        """A fresh seed for each list. The game keeps what the log gives at this time."""
        at = H(sid, nodes)
        if at not in n.tosses:
            n.tosses[at] = n.rng.bytes(32), dict(n.pre)
        return n.tosses[at][0]


def root(hash_, leaves):
    """A binary tree, so that a query holds two strings at most."""
    while len(leaves) > 1:
        leaves = [hash_("pair", *leaves[i:i + 2]) for i in range(0, len(leaves), 2)]
    return leaves[0]


def digest_of(hash_, sid, k, part): return hash_("attempt", sid, k, root(hash_, [part["base"], *part["rules"], *part["gaps"].values()]))


def walk(log, h, count):
    """The leaves under a root, as the log gives them, with None at a place that has no value."""
    if count == 1:
        return [h]
    half, x = 1 << (count - 1).bit_length() - 1, log.get(h)
    if not x or x[0] != "pair":
        return [None] * count
    return walk(log, x[1], half) + (walk_part(log, x[2], count - half, half) if len(x) > 2 else [None] * (count - half))


def walk_part(log, h, count, size):
    """A right part of fewer leaves passes through nodes of one child."""
    while size > 1 and count <= size // 2:
        x = log.get(h)
        if not x or x[0] != "pair":
            return [None] * count
        h, size = x[1], size // 2
    return walk(log, h, count)


def start_of(x, b): return int(x[1]) + 1 if x[1] < b - 1 else 0


class Signer(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.a, s.row, s.st = net.a, net.row, None

    def uses(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def must(s, *tests):
        """Tests of the bases, which no play here drops."""
        if not s.corrupt and not all(t() if callable(t) else t for t in tests):
            raise Refused("base")

    @step("S", "host", "nonce", "leaves?")
    def start(s, S, host, nonce, leaves=None):
        s.must(s.name in S)
        s.need(host_in_the_set=host in S)
        b = s.row["b"] if s.keeps("numbers of the row") else leaves or s.row["b"]
        s.sid, s.S, s.host, s.b, s.seed = H("sid", S, host, nonce) if s.uses("host in the task") else H("sid", S, nonce), S, host, b, s.fresh()
        s.st, K, n = dict(stage="list"), s.row["K"], s.net
        share = [n.coin(s.sid, S, k)[1].get(s.name, 0) for k in range(K)]
        if s.name != host:
            s.leaf = [n.seal(dict(E=share[k], at=(s.name, s.seed, k))) for k in range(K)]
            s.digests = [n.hash("leaf", s.sid, s.name, k, h) for k, h in enumerate(s.leaf)]
        else:
            s.draw(share)
        s.node = n.hash("node", s.sid, s.name, s.digests)
        return dict(node=s.node)

    def draw(s, share):
        n, K = s.net, s.row["K"]
        s.own = [[s.a.host_leaf(s.name, s.S, (s.seed, k, l), s.row) for l in range(s.b)] for k in range(K)]
        s.base = [n.seal(dict(E=share[k], xi=s.a.xi(s.name, s.S, s.row))) for k in range(K)]
        s.rules = [[n.seal(x["rule"]) for x in y] for y in s.own]
        s.gaps = [[((x["cells"] - y[0]["cells"]) % 2048, s.fresh()) for x in y] for y in s.own]
        s.bind()

    def bind(s):
        n = s.net
        s.parts = [dict(base=n.hash("base", s.sid, k, s.base[k]), rules=[n.hash("rule", s.sid, k, l, h) for l, h in enumerate(s.rules[k])],
                        gaps={l: n.hash("gap", s.sid, k, l, *g) for l, g in enumerate(s.gaps[k]) if l}) for k in range(s.row["K"])]
        s.digests = [digest_of(n.hash, s.sid, k, x) for k, x in enumerate(s.parts)]

    @step("nodes")
    def commit(s, nodes):
        s.must(s.st["stage"] == "list", nodes.get(s.name) == s.node, set(nodes) == {*s.S, s.host})
        s.nodes, s.tossed, s.pad = nodes, s.net.toss(s.sid, nodes), s.fresh()
        if s.name == s.host:
            cells = [y[0]["cells"] for y in s.own]
        else:
            s.y, cells = zip(*[s.a.nonce(s.name, s.S, (s.tossed, s.name, s.seed, k), s.row) for k in range(s.row["K"])])
        s.st["stage"], s.cm = "commit", s.net.hash("pad", s.sid, s.name, s.pad)
        return dict(cm=s.cm, cells=[(x + s.a.cover(s.pad, k)) % 2048 for k, x in enumerate(cells)])

    def opened(s, sums, seeds, k): return (sums - sum(s.a.cover(x, k) for x in seeds.values())) % 2048
    def e_of(s, seeds, heads): return H("e", {j: H("pad", s.sid, j, x) for j, x in seeds.items()}, heads)

    @step("e", "msg")
    def reveal(s, e, msg):
        s.must(s.st["stage"] == "commit", s.name != s.host, msg in s.net.approved)
        s.st["stage"], s.e, s.mu = "bound", e, s.a.digest(msg)
        return dict(seed=s.pad)

    @step("e", "msg", "seeds", "sums")
    def pick(s, e, msg, seeds, sums):
        """The host binds, opens its pad last and tests its leaves in order."""
        s.must(msg in s.net.approved, s.name == s.host)
        s.need(one_pick=s.st["stage"] == "commit")
        seeds = {**seeds, **({s.name: s.pad} if s.name in s.S else {})}
        s.need(bound_sum=lambda: set(seeds) == set(s.S) and e == s.e_of(seeds, [H("sum", k, x) for k, x in enumerate(sums)]))
        s.st["stage"], s.e, s.mu, s.kept, s.sum = "picked", e, s.a.digest(msg), [], [s.opened(x, seeds, k) for k, x in enumerate(sums)]
        for k, x in enumerate(s.sum):
            seen, out, tried = set(), None, {}
            for l in range(start_of(x, s.b), s.b):
                p = s.a.steer(s.mu, (x + s.gaps[k][l][0]) % 2048)
                if p is None or seen & p["inputs"]:
                    break
                seen, tried[l] = seen | p["inputs"], p["ct"]
                how = s.a.test(s.name, s.S, s.own[k][l], p["ct"], s.row)
                s.net.events.update({"two challenges on a nonce"} if s.own[k][l].setdefault("met", p["ct"]) != p["ct"] else ())
                if how != "no":
                    out = (l, p["ct"], how, tried, p)
                    break
            s.kept.append(out)
        return dict(seed=s.pad, cts=[x and x[1] for x in s.kept], scores=[s.net.box[h]["E"] for h in s.base], picks=[x and x[0] for x in s.kept], firm=[bool(x) and x[2] == "firm" for x in s.kept],
                    rank=[x and x[4].get("rank", 0) for x in s.kept])

    @step("cts", "host?")
    def score(s, cts, host=None):
        s.must(s.st["stage"] == "bound")
        s.role = s.host if s.uses("role from the state") else host or s.host
        s.st["stage"], s.cts = "scored", [c if c and s.a.fit(c) else None for c in cts]
        add = lambda k, c: 0 if s.role == s.name else s.a.score(s.name, s.S, (s.tossed, s.name, s.seed, k), c, s.row)
        s.scores = [(s.net.box[s.leaf[k]]["E"] + add(k, c)) % P if c else 0 for k, c in enumerate(s.cts)]
        return dict(scores=s.scores)

    def window(s, scores):
        v = sum(scores.values()) % P
        return s.row["low"] <= v < s.row["high"]

    @step("k", "l", "sums", "heads", "seeds", "scores", "gaps", "digests?", "part?", "start?", "cts?")
    def prove(s, k, l, sums, heads, seeds, scores, gaps, digests=None, part=None, start=None, cts=None):
        s.must(s.st["stage"] == "scored")
        s.st["stage"] = "spent"
        if s.corrupt:
            s.call = None
            return dict(leaf=s.leaf[k], digests=s.digests, says=H(s.e, s.mu, k, s.cts[k], s.scores[k]))
        s.must(lambda: s.cts[k] and s.e == s.e_of(seeds, heads) and heads[k] == H("sum", k, sums) and seeds[s.name] == s.pad and scores[s.name] == s.scores[k] and s.window(scores))
        x = s.opened(sums, seeds, k)
        first = start_of(x, s.b) if s.uses("start from the sum") else start
        s.must(first <= l < s.b, sorted(gaps) == list(range(max(first, 1), l + 1)))
        s.need(cells_from_the_list=lambda: not gaps or s.under(k, digests, part) and all(part["gaps"].get(j) == H("gap", s.sid, k, j, *g) for j, g in gaps.items()))
        seen, tried, gaps = set(), {}, {0: (0 * x,), **gaps}
        for j in range(first, l + 1):
            p = s.a.steer(s.mu, (x + gaps[j][0]) % 2048)
            s.must(p is not None)
            s.need(new_inputs=not seen & p["inputs"])
            seen |= p["inputs"]
            tried[j] = p["ct"] if j == l or s.uses("picks of refused leaves") else cts[j]
        s.must(tried[l] == s.cts[k])
        s.call = dict(k=k, l=l, tried=tried, scores=scores, x=x)
        s.st["stage"] = "proved"
        return dict(leaf=s.leaf[k], digests=s.digests, says=H(s.e, s.mu, k, tried[l], s.scores[k]))

    def under(s, k, digests, part): return bool(digests and part) and H("node", s.sid, s.host, digests) == s.nodes[s.host] and digests[k] == digest_of(H, s.sid, k, part)

    def places(s, k, span):
        """The base, the range of each opened leaf with its limbs, and the masks toward each verifier."""
        spend = lambda a, count, handle: [s.net.spend(s, (s.sid, p), handle) for p in range(a, a + count)]
        spend(0, 133, s.base[k])
        for j in span:
            at = 133 + 269 * (j if s.uses("a range for each leaf") else 0)
            spend(at, 257, s.rules[k][j]), spend(at + 257, 12, ("limbs", j))
        for rank in range(s.row["T"] - 1):
            spend((133 + 269 * s.b if s.uses("masks after the leaves") else 557) + 20 * rank, 20, ("masks", rank))

    @step("k", "scores")
    def host_prove(s, k, scores):
        s.must(s.st["stage"] == "picked")
        s.st["stage"] = "spent"
        s.must(bool(s.kept[k]), scores[s.name] == s.net.box[s.base[k]]["E"], s.window(scores))
        s.need(firm=s.kept[k][2] == "firm")
        l, x = s.kept[k][0], s.sum[k]
        s.call, s.st["stage"], span = dict(k=k, l=l, tried=s.kept[k][3], scores=scores, x=x), "proved", range(start_of(x, s.b), l + 1)
        s.places(k, span)
        return dict(digests=s.digests, part=s.parts[k], gaps={j: s.gaps[k][j] for j in span if j}, base=s.base[k], rules={j: s.rules[k][j] for j in span}, says=(H(s.e, s.mu, k, scores[s.name]), H(s.call["tried"])))

    def checks(s):
        at = s.S.index(s.name)
        return [s.S[(at - i) % len(s.S)] for i in range(1, s.row["T"])]

    def good_score(s, j, proof):
        c, v = s.call, s.net.box.get(proof["leaf"])
        k, ct = c["k"], c["tried"][c["l"]]
        return (v and H("node", s.sid, j, proof["digests"]) == s.nodes[j] and proof["digests"][k] == H("leaf", s.sid, j, k, proof["leaf"]) and proof["says"] == H(s.e, s.mu, k, ct, c["scores"][j])
                and v["E"] == s.net.coin(s.sid, s.S, k)[1][j] and (getattr(s, "role", None) == j or (c["scores"][j] - v["E"] - s.a.score(j, s.S, (s.tossed, *v["at"]), ct, s.row)) % P == 0))

    @step("proofs")
    def answer(s, proofs):
        if s.corrupt:
            return dict(z=0)
        s.must(s.st["stage"] == "proved")
        s.st["stage"], c, box = "done", s.call, s.net.box
        k, l = c["k"], c["l"]
        for j in s.checks():
            if j != s.host:
                s.must(lambda: s.good_score(j, proofs[j]))
                continue
            h = proofs[j]
            s.must(set(c["tried"]) <= set(h["rules"]))
            s.need(rules_from_the_list=lambda: s.under(k, h["digests"], h["part"]) and h["part"]["base"] == H("base", s.sid, k, h["base"]) and all(h["part"]["rules"][i] == H("rule", s.sid, k, i, h["rules"][i]) for i in c["tried"]))
            s.need(picks_in_the_statement=h["says"][1] == H(c["tried"]))
            s.must(h["says"][0] == H(s.e, s.mu, k, c["scores"][j]))
            say = lambda i: verdict(box[h["rules"][i]], box[h["base"]]["xi"], *s.a.forms(c["tried"][i]))
            s.need(no_at_refused_leaves=lambda: all(say(i) == "no" for i in c["tried"] if i < l), yes_at_the_leaf=lambda: say(l) == "yes",
                   the_hosts_share=lambda: c["scores"][j] == box[h["base"]]["E"] == s.net.coin(s.sid, s.S, k)[1][j])
        label = H(s.sid, s.e, s.mu, k, c["scores"], l if s.uses("leaf in the label") else 0)
        y = s.own[k][l]["y"] if s.name == s.host else s.y[k]
        s.net.answers.setdefault(label, {})[s.name] = (s, k, l, c["tried"][l], c["x"], c["scores"])
        return dict(z=s.a.respond(s.name, s.S, y, c["tried"][l], label))


def choice(n, s, k, x):
    """The leaf and challenge that the log at the toss fixes for a corrupt host, or None."""
    log, seen = n.tosses[H(s.sid, s.nodes)][1], set()
    node = log.get(s.nodes[s.host])
    top, b = node and log.get(node[3][k]), n.row["b"]
    if not top:
        return None
    held = [log.get(h) for h in walk(log, top[3], 2 * b)]
    for l in range(start_of(x, b), b):
        gap, rule, base = held[b + l] if l else (0,) * 4 + (0 * x,), held[1 + l], held[0]
        p = gap and rule and base and rule[0] == "rule" and base[0] == "base" and (not l or gap[0] == "gap") and n.a.steer(s.mu, (x + gap[4]) % 2048)
        if not p or seen & p["inputs"]:
            return None
        seen |= p["inputs"]
        say = verdict(n.box[rule[4]], n.box[base[3]]["xi"], *n.a.forms(p["ct"]))
        if say != "no":
            return (l, p["ct"]) if say == "yes" else None


def judge(n, parties):
    """Events of releases: all honest members of a set have answered under one label."""
    for got in n.answers.values():
        s, k, l, ct, x, scores = next(iter(got.values()))
        if set(got) != {i for i in s.S if not parties[i].corrupt}:
            continue
        n.released = getattr(n, "released", 0) + 1
        if len({v[3] for v in got.values()}) > 1:
            n.events.add("two challenges in a release")
        hosts = {v[0].host for v in got.values()}
        if len(hosts) > 1:
            n.events.add("no host in a release")
        elif any(getattr(v[0], "role", None) == i for i, v in got.items()):
            n.events.add("a nonce that no test read")
        elif parties[s.host].corrupt and choice(n, s, k, x) != (l, ct):
            n.events.add("off the choice")
        elif not parties[s.host].corrupt and parties[s.host].kept[k][2] != "firm":
            n.events.add("a soft release")
        true = n.coin(s.sid, s.S, k)[0] + sum(n.a.score(j, s.S, (s.tossed, j, parties[j].seed, k), ct, n.row) for j in s.S if j not in hosts)
        if not n.row["low"] <= true % P < n.row["high"]:
            n.events.add("outside the window")
    return n.events
