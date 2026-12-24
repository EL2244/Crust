"""Ends of a link and tags on it, as parties that take messages (proofs/lasting-transfers.md, Tables A and B).

Trees, extension, check, hashes and tags are real, at small sizes: 8 trees of depth 4, weights of 16 bits, 8 spare rows in place of 128.
Base transfers, channels, the coin of the check on tags and its reference are ideal.
"""
import copy
import hashlib

from _inputs_kit import Net, Party, Refused, step, xor

NT, DEP, LV, SIG, SPARE, SZ = 8, 4, 16, 16, 8, 16
KNOWN, SECRET = 32, 16
ROWS = KNOWN + SECRET
Q = 8380417
SETS, GADGET, MASKS = [16, 16, 7] * 2, [(0, 1), (0, 16), (0, 256), (1, 1), (1, 16), (1, 256)], 2


def hx(n, *a): return hashlib.shake_256(repr(a).encode()).digest(n)
def num(b): return int.from_bytes(b, "little")
def bit(x, i): return x >> i & 1
def fold(xs):
    out = 0
    for x in xs:
        out ^= x
    return out


class World(Net):
    """The ideal base transfers and channels, and the names that hashes read."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.box, n.sent = {}, set()

    def on(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def names(n, lid, way, use="link", tree=None):
        return (lid if n.on("label in hashes") else None, way if n.on("direction in hashes") else None, use, tree if n.on("tree in hashes") else None)

    def put(n, lid, pairs): n.box[lid] = [pairs, False]

    def take(n, lid, choices):
        if lid not in n.box or n.box[lid][1]:
            raise Refused("base")
        n.box[lid][1] = True
        return [p[c] for p, c in zip(n.box[lid][0], choices, strict=True)]


def kids(nm, l, i, node):
    o = hx(2 * SZ, "node", nm, l, i, node)
    return o[:SZ], o[SZ:]


def down(nm, level, l):
    for k in range(l, DEP):
        level = [c for i, s in enumerate(level) for c in kids(nm, k, i, s)]
    return level


def split(nm, x, node):
    o = hx(2 * SZ, "leaf", nm, x, node)
    return o[:SZ], o[SZ:]


def pad(nm, l, side, seed): return hx(SZ, "pad", nm, l, side, seed)
def total(xs): return fold(map(num, xs)).to_bytes(SZ, "little")


def grow(nm, top, pairs):
    """top holds the two nodes of level 1. It gives the leaves and the message."""
    level, words = list(top), []
    for l in range(1, DEP + 1):
        words.append([xor(total(level[s::2]), pad(nm, l, s, pairs[l - 1][s])) for s in (0, 1)])
        if l < DEP:
            level = [c for i, s in enumerate(level) for c in kids(nm, l, i, s)]
    both = [split(nm, x, s) for x, s in enumerate(level)]
    return [o for _, o in both], {"words": words, "sum": total([c for c, _ in both]), "hash": hx(SZ, "check", nm, [c for c, _ in both])}


def puncture(nm, msg, choices, seeds):
    """It gives the hole, the leaves and the verdict of the check."""
    level, hole = [None], 0
    for l in range(1, DEP + 1):
        level = [c for i, s in enumerate(level) for c in (kids(nm, l - 1, i, s) if s else (None, None))]
        c = choices[l - 1]
        level[2 * hole + c] = total([xor(msg["words"][l - 1][c], pad(nm, l, c, seeds[l - 1]))] + [s for s in level[c::2] if s])
        hole = 2 * hole + 1 - c
    both = [split(nm, x, s) if s else None for x, s in enumerate(level)]
    checks = [b[0] if b else total([msg["sum"]] + [o[0] for o in both if o]) for b in both]
    return hole, [b and b[1] for b in both], hx(SZ, "check", nm, checks) == msg["hash"]


def stretch(net, nm, theta, x, leaf, rows):
    return num(hx((rows + 7) // 8, "rows", nm, theta if net.on("call in expansions") else None, x, leaf)) % (1 << rows)


def sums(net, lid, way, theta, trees, rows, key=None):
    """For each tree the sum of all streams and four sums by the bits of the place, less the key."""
    out = []
    for b, leaves in enumerate(trees):
        nm = net.names(lid, way, tree=b)
        g = [stretch(net, nm, theta, x, s, rows) if s else 0 for x, s in enumerate(leaves)]
        out.append((fold(g), [fold(v for x, v in enumerate(g) if bit(x ^ (key[b] if key else 0), i)) for i in range(DEP)]))
    return out


def weights(net, lid, way, theta, seed, rows):
    raw = hx(2 * rows, "weights", net.names(lid, way), theta, seed)
    chi = [num(raw[2 * j:2 * j + 2]) for j in range(rows)]
    return chi[:rows - SIG] + [1 << i for i in range(SIG)] if net.on("unit weights") else chi


def weigh(chi, v): return fold(c for j, c in enumerate(chi) if bit(v, j))
def row(vs, j): return sum(bit(v, j) << DEP * b + i for b, t in enumerate(vs) for i, v in enumerate(t))
def pack(key): return sum(k << DEP * b for b, k in enumerate(key))


def out(net, lid, way, theta, j, s):
    return hx(SZ, "out", net.names(lid, way), theta if net.on("call in outputs") else None, j if net.on("row in outputs") else None, s)


class End(Party):
    """One end of a link, with a small caller on top: the sender pads pairs of strings, the receiver flips toward its bits. The first rows carry known strings and bits."""

    def __init__(s, net, name, partner, gid="gid", corrupt=False, lasting=b"", wired=False):
        super().__init__(net, name, corrupt)
        s.partner, s.gid, s.lasting, s.wired, s.role = partner, gid, lasting, wired, "a" if name < partner else "b"
        s.value = s.fresh()
        s.bytes = s.value if s.lax("value apart") else lasting if s.lax("fresh bytes") else s.fresh()
        s.lid = s.key = s.held = s.grown = None
        s.ready, s.ended, s.late = set(), False, False
        s.calls, s.used, s.truth, s.base = {}, set(), {}, None
        s.turn = "turn" if net.on("turning word") else 0

    def say(s, kind, **m):
        if s.wired:
            s.net.sent.add((s.name, s.partner, kind, repr(m)))
        return m

    def hear(s, kind, m, alive=True):
        s.need(channel=not s.wired or (s.partner, s.name, kind, repr(m)) in s.net.sent, named_link=m.get("lid", s.lid) == s.lid)
        if alive:
            s.need(first_failure_ends=not s.ended)

    def lax(s, rule): return not s.keeps(rule) and not s.corrupt
    def draw(s, n, *label): return hx(n, "secret", s.lid, s.role, s.bytes, label)
    def way(s, holds): return 1 if (s.role == "a") == holds else 2
    def hello(s): return s.say("value", value=s.value)

    def verdict(s, rule, ok):
        if s.keeps(rule) and not ok:
            s.late = True
            if s.keeps("one verdict at a time"):
                s.settle()
            raise Refused(rule)

    def settle(s):
        if s.late:
            s.ended = True
            if s.keeps("open calls end") and s.keeps("first failure ends"):
                s.calls = {k: c for k, c in s.calls.items() if c.get("out") and (k[0] or c.get("answered"))}

    @step("value", "own?")
    def name_link(s, value, own=None):
        s.hear("value", {"value": value})
        s.need(value_once=s.lid is None)
        mine = own if s.lax("own value") and own else s.value
        ends = sorted([s.name, s.partner]) if s.net.on("parties in the label") else None
        s.lid = hx(SZ, "lid", s.gid if s.net.on("scope in the label") else None, ends, (mine, value) if s.role == "a" else (value, mine))
        if s.role == "b":
            s.base = [[s.draw(SZ, "base", j, c) for c in (0, 1)] for j in range(NT * DEP)]
            s.net.put(s.lid, s.base)
            return s.grow_all(s.base)
        return {}

    def grow_all(s, pairs):
        way, msg = s.way(False), []
        s.grown = []
        for b in range(NT):
            nm = s.net.names(s.lid, way, tree=b)
            leaves, m = grow(nm, kids(nm, 0, 0, s.draw(SZ, "root", b)), pairs[DEP * b:DEP * b + DEP])
            s.grown.append(leaves)
            msg.append(m)
        s.ready.add(False)
        return s.say("trees", lid=s.lid, trees=msg)

    @step("lid", "trees")
    def take_trees(s, lid, trees):
        s.hear("trees", {"lid": lid, "trees": trees})
        s.need(order=s.lid is not None, trees_once=s.held is None)
        if s.role == "a":
            choices = [bit(num(s.draw(4, "choices")), j) for j in range(NT * DEP)]
            seeds = s.net.take(s.lid, choices)
        else:
            c = s.calls[False, s.turn, "set-up"]
            s.need(order=c.get("answered"))
            choices, seeds = [bit(c["alpha"], j) for j in range(NT * DEP)], c["out"]
        got = [puncture(s.net.names(s.lid, s.way(True), tree=b), trees[b], choices[DEP * b:DEP * b + DEP], seeds[DEP * b:DEP * b + DEP]) for b in range(NT)]
        s.key, s.held = [g[0] for g in got], [g[1] for g in got]
        s.verdict("check of trees", all(g[2] for g in got))
        s.ready.add(True)
        return {}

    def open(s, holds, theta, count=ROWS, tag="call"):
        """The caller enters a call. An owner gives its corrections."""
        try:
            s.need(first_failure_ends=not s.ended)
            s.need(ready=tag != "call" or holds in s.ready, **{"label once at the holder" if holds else "label once at the owner": (holds, theta) not in s.used})
            s.used.add((holds, theta))
        except Refused as e:
            s.net.refused.append((s.name, "open", e.args[0]))
            return None
        c = s.calls[holds, theta, tag] = {"count": count, "rows": count + SIG + SPARE}
        if holds:
            return {"seed": s.seed(theta)} if s.lax("seed after the corrections") else {}
        su = sums(s.net, s.lid, s.way(False), theta, s.grown, c["rows"])
        c["alpha"], c["V"] = su[0][0], [v for _, v in su]
        c["out"] = [out(s.net, s.lid, s.way(False), theta, j, row(c["V"], j)) for j in range(count)]
        return s.say("corr", lid=s.lid, theta=theta, tag=tag, corr=[u ^ su[0][0] for u, _ in su[1:]])

    def seed(s, theta): return s.draw(SZ, "seed", None if s.lax("a seed for each call") else theta)

    def find(s, holds, theta, tag):
        if (holds, theta, tag) not in s.calls:
            raise Refused("first failure ends" if s.ended else "order")
        return s.calls[holds, theta, tag]

    @step("lid", "theta", "tag", "corr")
    def take_corr(s, lid, theta, tag, corr):
        s.hear("corr", {"lid": lid, "theta": theta, "tag": tag, "corr": corr}, False)
        if tag == "set-up" and (True, theta, tag) not in s.calls:
            s.need(order=s.role == "a" and theta == s.turn, trees_before_the_turning_call=s.held is not None and not s.late)
            s.open(True, theta, NT * DEP, tag)
        c = s.find(True, theta, tag)
        s.need(first_copy="corr" not in c, length=len(corr) == NT - 1 and all(0 <= x < 1 << c["rows"] for x in corr))
        c["corr"] = corr
        m = s.say("seed", lid=s.lid, theta=theta, tag=tag, seed=s.seed(theta))
        if tag == "set-up" and s.lax("grow after the pass"):
            return dict(m, early=s.grow_all(s.pairs(theta, c)))
        if tag == "call" and s.lax("no output before the pass"):
            c["out"] = s.pairs(theta, c)
        return m

    def bits(s, theta, c):
        su = sums(s.net, s.lid, s.way(True), theta, s.held, c["rows"], s.key)
        return [[v ^ (y if bit(s.key[b], i) else 0) for i, v in enumerate(t)] for b, ((_, t), y) in enumerate(zip(su, [0] + c["corr"]))]

    def pairs(s, theta, c):
        w = s.bits(theta, c)
        return [[out(s.net, s.lid, s.way(True), theta, j, row(w, j) ^ k) for k in (0, pack(s.key))] for j in range(c["count"])]

    @step("lid", "theta", "tag", "seed", "rows?")
    def take_seed(s, lid, theta, tag, seed, rows=None):
        s.hear("seed", {"lid": lid, "theta": theta, "tag": tag, "seed": seed}, False)
        c = s.find(False, theta, tag)
        s.need(answer_once=not c.get("answered"))
        c["answered"] = True
        chi = weights(s.net, s.lid, s.way(False), theta, seed, rows if s.lax("own count") and rows else c["rows"])
        return s.say("answer", lid=s.lid, theta=theta, tag=tag, eta=weigh(chi, c["alpha"]), z=[[weigh(chi, v) for v in t] for t in c["V"]])

    @step("lid", "theta", "tag", "eta", "z", "seed?")
    def take_answer(s, lid, theta, tag, eta, z, seed=None):
        s.hear("answer", {"lid": lid, "theta": theta, "tag": tag, "eta": eta, "z": z}, False)
        c = s.find(True, theta, tag)
        s.need(order="corr" in c and not c.get("checked") and s.held is not None)
        c["checked"] = True
        chi = weights(s.net, s.lid, s.way(True), theta, seed if s.lax("own seed") and seed else s.seed(theta), c["rows"])
        w = s.bits(theta, c)
        s.verdict("check of a call", all(weigh(chi, w[b][i]) == z[b][i] ^ (eta if bit(s.key[b], i) else 0) for b in range(NT // 2 if s.lax("all columns") else NT) for i in range(DEP)))
        c["out"] = s.pairs(theta, c)
        return s.grow_all(c["out"]) if tag == "set-up" else {"pass": True}

    def flips(s, theta):
        c = s.calls[False, theta, "call"]
        if not flip(s, c):
            return None
        want = num(s.fresh(2)) << KNOWN
        s.truth.setdefault("bits", []).append(want >> KNOWN)
        c["want"] = want
        return s.say("flips", lid=s.lid, theta=theta, flips=(want ^ c["alpha"]) % (1 << ROWS))

    @step("lid", "theta", "flips")
    def take_flips(s, lid, theta, flips):
        s.hear("flips", {"lid": lid, "theta": theta, "flips": flips}, False)
        c = s.find(True, theta, "call")
        s.need(order=bool(c.get("out")), flips_once="texts" not in c, one_purpose="tags" not in c)
        if "texts" not in c:
            c["texts"] = [[bytes(SZ)] * 2] * KNOWN + [[s.fresh(SZ), s.fresh(SZ)] for _ in range(SECRET)]
            s.truth.setdefault("texts", []).append(c["texts"])
        return s.say("pads", lid=s.lid, theta=theta, pads=[[xor(t[k], p[k ^ bit(flips, j)]) for k in (0, 1)] for j, (t, p) in enumerate(zip(c["texts"], c["out"]))])

    @step("lid", "theta", "pads")
    def take_pads(s, lid, theta, pads):
        s.hear("pads", {"lid": lid, "theta": theta, "pads": pads}, False)
        c = s.find(False, theta, "call")
        c["got"] = [xor(p[bit(c["want"], j)], c["out"][j]) for j, p in enumerate(pads)]
        return {}

    def save(s): s.disk = copy.deepcopy({k: v for k, v in vars(s).items() if k not in ("net", "truth", "disk")})

    def restart(s):
        if s.keeps("memory"):
            s.ended, s.calls, s.ready = True, {}, set()
        else:
            vars(s).update(copy.deepcopy(s.disk))


def flip(s, c):
    """The caller at the receiver takes one flip for a bit."""
    if s.keeps("one flip for a bit") and c.get("flipped"):
        return s.net.refused.append((s.name, "flips", "one flip for a bit"))
    c["flipped"] = True
    return True


def set_up(a, b):
    va, vb = a.hello(), b.hello()
    a.name_link(**vb)
    a.take_trees(**b.name_link(**va))
    b.take_trees(**a.take_answer(**b.take_seed(**a.take_corr(**b.open(False, b.turn, NT * DEP, "set-up")))))
    return len(a.ready) == len(b.ready) == 2


def carry(holder, owner, theta, count=ROWS):
    """One call between two ends that follow the steps."""
    holder.open(True, theta, count)
    return holder.take_answer(**owner.take_seed(**holder.take_corr(**owner.open(False, theta, count))))


M = len(SETS)


def residues(net, nm, theta, x, leaf, n):
    raw = hx(8 * n, "residues", nm, theta if net.on("call in expansions of tags") else None, x, leaf)
    return [num(raw[8 * i:8 * i + 8]) % Q for i in range(n)]


def dot(w, v): return sum(a * b for a, b in zip(w, v, strict=True)) % Q
def joined(ts): return [sum(g * t for (a, g), t in zip(GADGET, ts) if a == k) % Q for k in (0, 1)]
def place(net, t, l): return DEP * (t if net.on("a transfer serves one level") else 0) + l


class Prover(Party):
    def __init__(s, net, end, label="tags"):
        super().__init__(net, end.name, end.corrupt)
        s.end, s.label, s.trees, s.used, s.calls, s.root, s.lists = end, label, None, set(), {}, s.fresh(), {}

    @step("flips")
    def start(s, flips):
        c = s.end.calls.get((True, s.label, "call"), {})
        s.need(order=bool(c.get("out")), start_once=s.trees is None, one_purpose="texts" not in c)
        s.trees, msg, c["tags"] = [], [], True
        for t in range(M):
            nm = s.net.names(s.end.lid, s.end.way(True), "tags", t)
            pairs = [c["out"][place(s.net, t, l)][::-1 if bit(flips, DEP * t + l) else 1] for l in range(DEP)]
            leaves, m = grow(nm, kids(nm, 0, 0, hx(SZ, "root", s.root, t if s.net.on("a root for each tree") else None)), pairs)
            s.trees.append(leaves)
            msg.append(m)
        return {"trees": msg}

    def call(s, theta, columns):
        """columns holds one vector for each tree."""
        if s.keeps("label once at the prover") and theta in s.used:
            s.net.refused.append((s.name, "call", "label once at the prover"))
            return None
        s.used.add(theta)
        corr, tags = [], []
        for t, x in enumerate(columns):
            nm = s.net.names(s.end.lid, s.end.way(True), "tags", t)
            g = [residues(s.net, nm, theta, i, leaf, len(x)) for i, leaf in enumerate(s.trees[t][:LV if s.net.on("all leaves") else SETS[t]])]
            corr.append([(sum(c) - v) % Q for c, v in zip(zip(*g), x)])
            tags.append([dot(range(len(g)), c) for c in zip(*g)])
        s.calls[theta] = {"x": columns[0], "tags": tags}
        return {"theta": theta, "corr": corr}

    def enter(s, theta, values):
        masks = [num(s.fresh(8)) % Q if s.net.on("masks") else 0 for _ in range(MASKS)]
        return s.call(theta, [list(values) + masks] * M)

    @step("theta", "coin")
    def show(s, theta, coin):
        c = s.calls[theta]
        s.need(one_list_for_a_set_of_masks=s.lists.setdefault(theta, coin) == coin)
        w = spread(coin, len(c["x"]))
        return {"theta": theta, "y": [dot(r, c["x"]) for r in w], "tags": [[dot(r, t) for r in w] for t in c["tags"]]}


def spread(coin, n):
    """Weights on the values from the coin, and the unit vectors on the masks."""
    return [[num(hx(8, "coin", coin, r, b)) % Q for b in range(n - MASKS)] + [int(r == k) for k in range(MASKS)] for r in range(MASKS)]


class Verifier(Party):
    """One list of digits toward all provers of a session. The reference of a call is an ideal commitment."""

    def __init__(s, net, name, lasting=b"", corrupt=False, digits=None):
        super().__init__(net, name, corrupt)
        src = s.fresh() if s.keeps("fresh digits") or corrupt else lasting
        s.digits = digits or [num(hx(8, "digit", src, t)) % k for t, k in enumerate(SETS)]
        s.pairs, s.ended, s.late = {}, set(), set()

    def alive(s, who): s.need(first_failure_ends_the_session=not s.ended if s.keeps("toward all provers") else who not in s.ended)

    def verdict(s, who, rule, ok):
        if s.keeps(rule) and not ok:
            s.late.add(who)
            if s.keeps("one verdict at a time on tags"):
                s.settle()
            raise Refused(rule)

    def settle(s): s.ended |= s.late

    def flips(s, end, label="tags"):
        c = end.calls[False, label, "call"]
        if s.keeps("start once at the verifier") and end.partner in s.pairs:
            return s.net.refused.append((s.name, "flips", "start once at the verifier"))
        if not flip(s, c):
            return None
        s.pairs[end.partner] = {"end": end, "label": label, "calls": {}}
        return {"flips": sum((bit(c["alpha"], place(s.net, t, l)) ^ 1 ^ bit(d, DEP - 1 - l)) << DEP * t + l for t, d in enumerate(s.digits) for l in range(DEP))}

    @step("who", "trees")
    def take_trees(s, who, trees):
        s.alive(who)
        p = s.pairs[who]
        s.need(order="held" not in p)
        end = p["end"]
        c = end.calls[False, p["label"], "call"]
        got = [puncture(s.net.names(end.lid, end.way(False), "tags", t), trees[t], [1 - bit(d, DEP - 1 - l) for l in range(DEP)], [c["out"][place(s.net, t, l)] for l in range(DEP)]) for t, d in enumerate(s.digits)]
        s.verdict(who, "check of the trees for tags", all(g[2] for g in got))
        p["held"] = [g[1] for g in got]
        return {"pass": True}

    def expect(s, who, theta, n, reference):
        if s.keeps("label once at the verifier") and theta in s.pairs[who]["calls"]:
            return None
        c = s.pairs[who]["calls"][theta] = {"n": n + MASKS, "ref": list(reference), "coin": s.fresh()}
        return {} if s.keeps("weights after the corrections") else {"coin": c["coin"]}

    @step("who", "theta", "reference")
    def rebind(s, who, theta, reference):
        c = s.pairs[who]["calls"][theta]
        s.need(reference_before_the_weights="keys" not in c)
        c["ref"] = reference
        return {}

    @step("who", "theta", "part")
    def take_part(s, who, theta, part):
        """The prover's part of the coin. A prover that has bound a part opens it after the part of the verifier."""
        c = s.pairs[who]["calls"][theta]
        s.need(order="keys" in c and not c.get("joined"), parts_are_bound=hx(32, "part", part) == c.get("bound"))
        c["coin"], c["joined"] = xor(c["coin"], part), True
        return {"theta": theta, "coin": c["coin"]}

    @step("who", "theta", "corr", "late?", "bound?")
    def take_corr(s, who, theta, corr, late=False, bound=None):
        s.alive(who)
        p = s.pairs[who]
        c = p["calls"][theta]
        s.need(order="held" in p, first_copy_of_corrections="keys" not in c or late and not s.keeps("masks before the weights"))
        if "keys" in c and late and s.keeps("first copy of corrections"):
            corr = [old[:-MASKS] + new[-MASKS:] for old, new in zip(c["corr"], corr)]
        end, c["corr"], c["keys"], c["bound"] = p["end"], corr, [], bound
        for t, d in enumerate(s.digits):
            nm = s.net.names(end.lid, end.way(False), "tags", t)
            g = [residues(s.net, nm, theta, i, leaf, c["n"]) if leaf else [0] * c["n"] for i, leaf in enumerate(p["held"][t][:LV if s.net.on("all leaves") else SETS[t]])]
            c["keys"].append([(d * v - dot([d - i for i in range(len(g))], col)) % Q for v, col in zip(corr[t], zip(*g), strict=True)])
        return {"theta": theta, "coin": c["coin"]}

    @step("who", "theta", "y", "tags", "coin?")
    def check(s, who, theta, y, tags, coin=None):
        s.alive(who)
        c = s.pairs[who]["calls"][theta]
        s.need(order="keys" in c and not c.get("checked"))
        c["checked"] = True
        w = spread(coin if coin and not s.keeps("own weights") else c["coin"], c["n"])
        s.verdict(who, "values against the reference", y == [dot(r, c["ref"]) for r in w])
        s.verdict(who, "tags of the check", all(tags[t][r] == (dot(w[r], c["keys"][t]) + s.digits[t] * y[r]) % Q for t in range(M if s.keeps("all trees") else 1) for r in range(MASKS)))
        c["passed"] = True
        return {"pass": True}

    @step("who", "theta", "at", "value", "tag")
    def opening(s, who, theta, at, value, tag):
        """A later use: one value opens under the joined tag. It gives whether a value other than the reference was taken."""
        s.alive(who)
        c = s.pairs[who]["calls"][theta]
        s.need(check_before_use=c.get("passed"))
        s.verdict(who, "tag of an opening", tag == joined([k[at] + d * value for k, d in zip(c["keys"], s.digits)]))
        return {"false": value != c["ref"][at]}
