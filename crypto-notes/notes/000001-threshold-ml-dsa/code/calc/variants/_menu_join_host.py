"""The parties of the host's toy on a grid, under a node for two blocks and a place for the leaf of the key, for glaze_menu_join_toy.py."""
from _menu_finer_relation import changed

parties = changed("_menu_host_parties", "_joined_host_parties", [
    ("P, DELTA, RANGE =", "MOD = np.array([88, 88, 96, 96, 124, 124, 132, 132])\nP, DELTA, RANGE ="),
    ('(x["cells"] - y[0]["cells"]) % 2048', '(x["cells"] - y[0]["cells"]) % (MOD if s.uses("differences modulo the counts") else 2048) % 2048'), ("% 2048 for k, x in enumerate(cells)", "% MOD for k, x in enumerate(cells)"),
    ("seeds.values())) % 2048", "seeds.values())) % MOD"), ("[l][0]) % 2048)", "[l][0]) % MOD)"), ("gap[4]) % 2048", "gap[4]) % MOD"),
    ('for k in range(s.row["K"])]\n        s.digests = [digest_of', 'for k in range(len(s.rules))]\n        s.digests = [digest_of'),
    ("for k, x in enumerate(s.parts)]", 'for k, x in enumerate(s.parts)] + [n.hash("key", s.sid, s.name, s.key) if hasattr(s, "key") else bytes(32)]      # the place of the key holds a fixed string'),
    ("        s.bind()\n\n", "        s.base, s.rules, s.gaps = s.base + s.base, s.rules + [[n.seal(x['rule']) for x in y] for y in s.own], s.gaps + s.gaps      # a second block under the same node, which stays unused\n        s.bind()\n\n"),
    ("for h in s.base], picks", "for h in s.base[:len(s.sum)]], picks"),
    ('"start?", "cts?")', '"start?", "cts?", "place?", "points?")'), ("start=None, cts=None):", "start=None, cts=None, place=None, points=None):"),
    ('        s.need(cells_from_the_list=lambda: not gaps or s.under(k, digests, part)',
     '        at = k if s.uses("the place from block and attempt") or place is None else place\n        s.must(decodes(sums))\n        s.need(differences_decode=all(decodes(g[0]) for g in gaps.values()))\n'
     '        s.need(cells_from_the_list=lambda: not gaps or s.under(k, digests, part, at)'),
    ("def under(s, k, digests, part):", "def under(s, k, digests, part, at):"), ("digests[k] == digest_of(H, s.sid, k, part)", "digests[at] == digest_of(H, s.sid, k, part)"),
    ('s.under(k, h["digests"], h["part"])', 's.under(k, h["digests"], h["part"], c["at"])'),
    ("def start_of(x, b):", "def decodes(x): return bool((0 <= x).all() and (x < MOD).all())\n\n\ndef start_of(x, b):"),
    ('        s.st["stage"], s.e, s.mu, s.kept, s.sum = "picked"', '        s.need(sums_decode_at_pick=all(decodes(x) for x in sums))\n        s.raw = sums\n        s.st["stage"], s.e, s.mu, s.kept, s.sum = "picked"'),
    ('(not l or gap[0] == "gap")', '(not l or gap[0] == "gap" and decodes(gap[4]))'),
    ("        true = n.coin(", '        if not parties[s.host].corrupt and not decodes(parties[s.host].raw[k]):\n            n.events.add("a sum that does not decode")\n        true = n.coin('),
    ("p = s.a.steer(s.mu, (x + gaps[j][0]) % 2048)", 'p = s.a.steer(s.mu, (x + gaps[j][0]) % MOD, 4 if j == l or s.uses("the rule of the row on each leaf") or not points else points[j])'),
    ("s.call = dict(k=k, l=l,", "s.call = dict(at=at, k=k, l=l,"),
    ('            say = lambda i: verdict(box[h["rules"][i]], box[h["base"]]["xi"],', '            s.need(no_leaf_of_the_key_from_a_host="key" not in h)\n'
     '            s.must(lambda: "key" not in h or H("node", s.sid, j, h["digests"]) == s.nodes[j] and h["digests"][2 * s.row["K"]] == H("key", s.sid, j, h["key"]))\n            say = lambda i: verdict(box[h["rules"][i]], box[h.get("key", h["base"])]["xi"],')])
toy = changed("glaze_menu_host_toy", "_joined_host_toy", [
    ("from _menu_host_parties import *", "from _joined_host_parties import *"),
    ('rng("cover", seed, k).integers(0, 2048, 8)', 'rng("cover", seed, k).integers(0, MOD)'), ('rng("w", at).integers(0, 2048, 8)', 'rng("w", at).integers(0, MOD)'), ("r.n.rng.integers(0, 2048, 8)", "r.n.rng.integers(0, MOD)"),
    ("def steer(a, mu, x):\n        points = [bytes([(x[0] // 128 + m) % 16, *(x[1:] // 128)]) for m in range(4)]", "def steer(a, mu, x, count=4):\n        points = [bytes([(16 * x[0] // MOD[0] + m) % 16, *(16 * x[1:] // MOD[1:])]) for m in range(count)]"),
    ("% 2048", "% MOD"), ('BAD = {', 'BAD = {"a sum that does not decode", '),
    ('        r.heads = [H("sum", k, x)', '        r.sums = go("sums", r.sums)\n        r.heads = [H("sum", k, x)')], upto='if __name__ == "__main__":')
globals().update({k: v for k, v in vars(toy).items() if not k.startswith("__")})


def true_sum(n):
    """Honest runs: the sum on which a kept leaf was steered is the sum of the indices of the nonces that would answer."""
    ok = []
    for i in range(30):
        r = Run(n, [0, 1, 2, 3][:3 + i % 2], i % 3)
        judge(n, r.p)
        n.answers.clear()
        h = r.p[r.h]
        for k, y in enumerate(h.kept):
            if y:
                whole = h.own[k][y[0]]["cells"] + sum(n.a.nonce(j, r.S, (h.tossed, j, r.p[j].seed, k), n.row)[1] for j in r.S if j != r.h)
                ok.append(n.a.steer(h.mu, whole % MOD)["ct"] == y[1])
    n.events.update(() if all(ok) else {"a missed sum"})
    return all(ok) and n.released > 15 and not n.events & BAD


def fewer_points():
    """A corrupt host passes over a leaf that accepts, and names a smaller rule for it whose pick the leaf refuses."""
    def picked(r, got):
        h, r.points = r.p[r.h], {}
        for k, x in enumerate(h.sum):
            l = h.kept[k] and h.kept[k][0]
            if l != 0 or start_of(x, h.b):
                h.kept[k] = None
                continue
            say = lambda c: verdict(r.n.box[h.rules[k][0]], r.n.box[h.base[k]]["xi"], *r.n.a.forms(c))
            other = [(m, c) for m in (1, 2, 3) for c in [r.n.a.steer(h.mu, x, m)["ct"]] if say(c) == "no"]
            last = r.n.a.steer(h.mu, (x + h.gaps[k][1][0]) % MOD)["ct"]
            h.kept[k], r.points[k] = (1, last, "firm", {0: other[0][1], 1: last}, {}) if other else None, other and {0: other[0][0]}
        return dict(got, cts=[x and x[1] for x in h.kept], picks=[x and x[0] for x in h.kept], firm=[bool(x) for x in h.kept])
    return dict(picked=picked, call=lambda r, m: dict(m, points=r.points[r.k]))


def own_key():
    """A corrupt host lists other values than those of its base at the place of the key, and opens them to stop at a first leaf that refuses."""
    def listed(r, h): h.key = r.n.seal(dict(xi=r.n.box[h.base[0]]["xi"] - np.array([2 ** 21, 0, 0, 0])))
    hook = moved(lambda l: 0 if l == 1 else -1)
    return dict(hook, listed=rebound(listed), proof=lambda r, h: dict(hook["proof"](r, h), key=r.p[r.h].key))


def other_block():
    """A corrupt host lists other rules at the places of the second block, under the names of the first, and opens those when it likes the second leaf better."""
    def listed(r, _):
        h, n = r.p[r.h], r.n
        for k in range(SMALL["K"]):
            at = SMALL["K"] + k
            h.rules[at] = [n.seal(NO), n.seal(YES), n.seal(NO)]
            h.parts[at] = dict(h.parts[k], rules=[n.hash("rule", h.sid, k, l, x) for l, x in enumerate(h.rules[at])])
            h.digests[at] = digest_of(n.hash, h.sid, k, h.parts[at])
        h.node = n.hash("node", h.sid, h.name, h.digests)
    hook = moved(lambda l: 1 if l == 0 else -1)

    def proof(r, m):
        h, at = r.p[r.h], SMALL["K"] + r.k
        return dict(hook["proof"](r, m), part=h.parts[at], rules={j: h.rules[at][j] for j in m["rules"]})
    return dict(hook, listed=listed, proof=proof, call=lambda r, m: dict(hook["call"](r, m), place=SMALL["K"] + r.k))


def long_gap(r, h):
    """A corrupt host lists a difference whose string passes the count of its polynomial."""
    for k in range(SMALL["K"]):
        h.gaps[k][1], h.rules[k][:2] = (h.gaps[k][1][0] + MOD * (np.arange(8) == 3), b"salt"), [r.n.seal(NO), r.n.seal(YES)]


def ends_on(event, move):
    """The move works if a bad event shows. OTHER keeps each case in which this is not the event of the row."""
    def run(n):
        out = move(n)
        OTHER.extend([(event, sorted(n.events))] if out and n.events != {event} else [])
        return out
    return run


OTHER, OFF = [], "off the choice"
AGAIN = [(rule, text, [ends_on(event, next(x for x in TABLE if x[0] == rule)[2][0])]) for rule, text, event in (
    ("cells from the list", "cells from the list; a release off the choice, on cells that follow the opened sum", OFF),
    ("start from the sum", "the start from the sum; the same, from a named start", OFF),
    ("new inputs", "new inputs at each leaf; the same, on two equal leaves", OFF),
    ("one pick", "one Pick; two challenges on a nonce of an honest host", "two challenges on a nonce"))]
NEW = [("the rule of the row on each leaf", "the rule of the row on each leaf; a release off the choice, past a leaf on a smaller rule", [ends_on(OFF, play(runs=80, **fewer_points()))]),
       ("no leaf of the key from a host", "no leaf of the key from a host; the same, on other values that it listed at the place of the key", [ends_on(OFF, play(runs=80, **own_key()))]),
       ("the place from block and attempt", "the digest of an attempt at its own place under a node for two blocks; the same, on rules at the place of the other block", [ends_on(OFF, play(runs=80, **other_block()))]),
       ("differences decode", "each difference decodes; a release at a leaf that the log reads as void", [ends_on(OFF, play(listed=rebound(long_gap), **moved(lambda l: 1)))]),
       ("sums decode at pick", "each sum decodes at Pick; a lone honest host answers on a sum that the log reads as none", [ends_on("a sum that does not decode", play(bad=(1, 2), sums=lambda r, x: [y + MOD * (np.arange(8) == 3) for y in x]))]),
       ("differences modulo the counts", "differences modulo the counts; an honest host steers on a sum that its nonce does not meet", [ends_on("a missed sum", lambda n: not true_sum(n) and "a missed sum" in n.events)])]
