"""Parties of the toy for proofs/glaze-menu-modules.md. Samples are ideal: a value is a sample less a number that the prover's secret for this link gives at its place, and a key is a tag plus the digit times the value.
A secret is a seed, whose stream hides values, and a change of three residues, which moves the number at a place by its inner product with the vector of the place. Honest parties have no change."""
from _inputs_kit import H, Party, Refused, flow, rising, step

Q, P, K, NA, NS, M, G_LANES, DIGITS, LEAVES, ATTEMPTS = 2 ** 61 - 1, 257, 3, 8, 6, 10, 2, 64, 3, 2
VERSION, OTHER, FORMS = 41, 40, ("a", "b10", "b20")
PH, MASK, WIDE = 2 ** 10, 2 ** 18, 2 ** 16
BETA, BW = M * (4 * MASK) ** 2, P * WIDE * 8
PLACES = M + 2 * G_LANES
res = lambda n, q, *label: [int.from_bytes(flow(16, label, i), "little") % q for i in range(n)]
mat = lambda r, c, q, *label: [res(c, q, label, i) for i in range(r)]
small = lambda r, c, *label: [[x - 8 for x in row] for row in mat(r, c, 17, *label)]
dot = lambda a, b: sum(x * y for x, y in zip(a, b, strict=True)) % Q
app = lambda m, v: [dot(r, v) for r in m]
add = lambda *vs: [sum(x) % Q for x in zip(*vs, strict=True)]
neg = lambda v: [-x % Q for x in v]
mul = lambda c, v: [c * x % Q for x in v]
cen = lambda v: [x - Q if x > Q // 2 else x for x in (y % Q for y in v)]
tr = lambda m: [list(c) for c in zip(*m)]


def weight(S, i, at=0):
    out = 1
    for j in S:
        if j != i:
            out = out * (at - j - 1) * pow(i - j, -1, Q) % Q
    return out


class Proc(Party):
    """One process of a party. disk is shared by its processes, and all other fields are memory."""

    def __init__(s, net, i, keys, disk, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.keys, s.disk, s.ends, s.dead = i, keys, disk, {}, set()
        if "form" in disk and (disk["form"] == "a" or not s.keeps("ends in memory")):
            s.ends = dict(disk["kept"])

    def forms(s, rule): return s.corrupt and rule not in s.net.drop or s.keeps(rule)

    @step("desc")
    def take(s, desc):
        s.need(version=desc["version"] == VERSION, form=desc["version"] != VERSION or desc["form"] in FORMS)
        cd = H("cd", desc["T"], desc["N"], desc["rows"], desc["form"] if s.forms("form in cd") else 0)
        did = H("did", desc["version"], desc["form"] if s.forms("form in did") else 0, cd)      # kid hashes did, and so the number and cd
        s.disk.update(form=desc["form"], T=desc["T"], N=desc["N"], rows=desc["rows"], engine=desc["version"] != VERSION, kept={}, marks=set(), anchors={}, gave={}, kid=H("kid", did))
        return s.disk["kid"]

    @step("kind", "members", "T?")
    def begin(s, kind, members, T=None):
        d = s.disk
        t = T if T and not s.keeps("T from the class") else d["T"]
        if kind == "engine" and not d["engine"]:
            raise Refused("another set-up")
        if not (s.i in members and len(set(members)) == len(members) and set(members) <= set(range(d["N"]))):
            raise Refused("members")
        s.need(all_N_in_a=d["form"] != "a" or kind != "set-up" or len(members) == d["N"], words_in_a=d["form"] != "a" or kind in ("set-up", "engine"))
        if kind == "set-up" and len(members) < t:
            raise Refused("size")
        return t

    def hold(s, j, end):
        """A verifier's end that is ready. It ends the older one."""
        if j in s.ends:
            s.dead.add(s.ends[j]["name"])
        s.ends[j] = s.disk["kept"][j] = end

    def fork(s):
        """A second process of this party, for a host."""
        p = Proc(s.net, s.i, s.keys, s.disk, s.corrupt)
        if not s.keeps("own ends for a host"):
            p.ends = dict(s.ends)
        return p


tag_of = lambda end, label: res(1, Q, "tag", end["tseed"], label)[0]
vector = lambda label: res(K, Q, "va", label)
value_of = lambda os_, label, cm: (cm - res(1, Q, "os", os_[0], label)[0] - dot(vector(label), os_[1])) % Q
key_of = lambda end, label, cm: (tag_of(end, label) + end["digit"] * value_of(end["os"], label, cm)) % Q


class Run(Party):
    """One session with its pool, in one process."""

    def __init__(s, proc):
        super().__init__(proc.net, proc.i, proc.corrupt)
        s.p, s.d, s.i, s.at, s.closed, s.bend, s.forms = proc, proc.disk, proc.i, -1, False, {}, proc.forms

    def need(s, **tests):
        try:
            super().need(**tests)
        except Refused:
            s.closed = True
            raise

    def must(s, ok, name):
        if not ok and not s.corrupt:
            s.closed = True
            raise Refused(name)

    def turn(s, n, last=None):
        s.need(close=not s.closed)
        s.must(s.at == n - 1 or s.at == last, "order")
        if not s.forms("pins before Upload" if n < 6 else "pins for pool and calls"):
            s.pin = {j: s.p.ends[j] for j in s.pin}      # with no pin a step takes the ends that are ready now, and an older end that has ended is not its own
        s.need(a_pool_ends_with_its_end=all(e["name"] not in s.p.dead for e in getattr(s, "pin", {}).values()))
        s.at = max(n, s.at)

    def once(s, name):
        s.must(name not in s.did, "twice")
        s.did.add(name)

    def bent(s, name, x): return s.bend.get(name, lambda y: y)(x)
    def gauss(s, w, n): return [int(x) for x in (s.net.rng.normal(size=n) * w).round()]
    def pad(s, n, *label): return add(*[mul(1 if s.i < j else -1, res(n, Q, s.p.keys[j], label)) for j in s.o])
    def mine(s, h): return s.d["gave"][s.out[h]]
    def names(s, j, rule, src, out=None): return (out or s.out[j], s.pin.get(j, {}).get("name"))[::1 if src == s.i else -1] if s.forms(rule) else ()
    def tag(s, j, src, rule, *m, out=None): return H("tag", s.p.keys[j], src, s.sid, s.names(j, rule, src, out), m)

    @step("task", "anchor?", "size?")
    def start(s, task, anchor=None, size=None):
        d, s.task, s.S = s.d, task, task["S"]
        s.must(task["kid"] == d["kid"] and s.i in s.S and rising(s.S) and set(s.S) <= set(range(d["N"])) and task["host"] in s.S and len(s.S) in d["rows"], "task")
        s.size = size if size and not s.keeps("size from the row") else len(s.S)
        s.o, s.on = [j for j in s.S if j != s.i], d["form"] != "a" and s.forms("anchor in the test")
        if d["form"] == "a":
            s.must(not d["marks"] & set(s.S), "marks")
            s.A, s.t = mat(NA, K, 1), [0] * NA
        else:
            s.must(task["anchor"] in d["anchors"], "anchor")
            s.A, s.t = d["anchors"][task["anchor"]]
            s.t = anchor if anchor and not s.keeps("anchor from the store") else s.t
        s.need(ends_for_all_members=all(j in s.p.ends and s.p.ends[j]["name"] not in s.p.dead for j in s.o))
        s.pin, s.nonce, s.at = {j: s.p.ends[j] for j in s.o if j in s.p.ends}, s.fresh(), 0
        s.node, s.nodes, s.ready, s.gave, s.held, s.did = None, None, False, {}, {}, set()      # they live as long as the pool
        s.seed, s.er, s.kept, s.proved = s.fresh(), s.gauss(4, 1)[0], s.fresh(), False      # the seed of the block, the noise under the key and the bytes of the pool
        return s.nonce, {j: e["name"][:16] for j, e in s.pin.items()}

    @step("nonces", "names")
    def upload(s, nonces, names):
        s.turn(1)
        s.must(nonces[s.i] == s.nonce, "nonce")
        find = lambda j: [n for n, e in s.d["gave"].items() if n[:16] == names.get(j) and e["to"] == j]
        s.must(all(find(j) for j in s.o), "own ends")
        s.out = {j: (find(j) or [None])[0] for j in s.o}
        s.sid = s.dg = H(s.task, nonces)
        s.a, s.lam = mat(NS, K, Q, "a", s.sid), weight(s.S, s.i)
        s.ph, s.y, s.Y = s.gauss(PH, NS), s.gauss(MASK, M), [P * x for x in s.gauss(WIDE, G_LANES)]
        s.x, s.up, s.piece, s.spent = mul(s.lam, s.bent("share", s.d["share"])), s.pad(NS, "upload", s.sid), s.fresh(), False
        s.ct, s.cm = add(app(s.a, s.x), s.ph, s.up), res(PLACES, 2 ** 16, s.fresh())
        s.fr = [value_of(s.d["os"], s.label(s.i, u), c) for u, c in enumerate(s.cm)]
        return dict(ct=s.ct, cm=s.cm, com=H(s.piece), diff=add(s.y + s.Y + [0] * G_LANES, neg(s.fr), s.pad(PLACES, "difference", s.sid)))

    def label(s, j, u): return (s.sid if s.forms("labels name the run") else 0, j, u)

    @step("ct", "sd", "lists")
    def listed(s, ct, sd, lists):
        s.turn(2)
        s.must(len(ct) == NS and len(sd) == PLACES and lists[s.i] == (s.cm, H(s.piece)) and all(len(lists[j][0]) == PLACES for j in s.S), "lists")
        s.sum, s.sd, s.lists = ct, sd, lists
        s.dg = H(s.dg, ct, sd, lists)
        return s.piece, {j: s.tag(j, s.i, "names in tags", "echo", s.dg) for j in s.o}

    @step("pieces", "tags")
    def project(s, pieces, tags):
        s.turn(3)
        s.must(all(H(pieces[j]) == s.lists[j][1] for j in s.S) and all(tags[j] == s.tag(j, j, "names in tags", "echo", s.dg) for j in s.o if j in s.pin), "echo")
        s.dg = s.dg if s.task["hashed"] else H(s.dg, pieces)
        s.G, s.G2 = small(M, NS, "G", s.dg), small(M, NA, "G'", s.dg) if s.on else [[0] * NA] * M
        s.must(sum(x * x for r in s.G2 for x in r) <= 40 * M * NA, "matrix")      # in place of K2', at a bound that a matrix almost never reaches
        s.W = [add(x, y) for x, y in zip([app(tr(s.a), g) for g in s.G], [app(tr(s.A), g) for g in s.G2])]      # the weights on a share
        s.z = add(s.y, app(s.G, s.ph), neg(app([app(tr(s.A), g) for g in s.G2], s.x)))
        return add(s.z, s.pad(M, "project", s.dg) if s.forms("pad on step 3") else [0] * M)

    def claim(s, end, j, wf, wx, cm, keys):
        """The sum of tags, or of keys, under weights on places and on the share."""
        lam = weight(s.S, j)
        places = sum(w * (key_of(end, s.label(j, u), c) if keys else tag_of(end, s.label(j, u))) for (u, c), w in zip(cm, wf))
        return (places + sum(w * lam * (tag_of(end, ("share", u)) + (end["digit"] * end["share"][u] if keys else 0)) for u, w in enumerate(wx))) % Q

    def weights(s, rows):
        cm = lambda j: list(enumerate(s.lists[j][0]))
        return cm, rows

    def opened(s, rows, name, *more):
        cm = list(enumerate(s.cm))
        values = s.bent(name, [(dot(wf, s.fr) + dot(wx, s.x)) % Q for wf, wx in rows])
        hashes = {h: s.bent(name + " hash", lambda h: H([s.claim(s.mine(h), s.i, wf, wx, cm, False) for wf, wx in rows]))(h) for h in s.o}
        return values, {h: (x, s.tag(h, s.i, "names in tags", name, s.dg, values, x, more)) for h, x in hashes.items()}

    def verdict(s, fits):
        """The act on digits: all partners, under one lock, and nothing leaves before it is over."""
        bad = [j for j, ok in fits.items() if not ok]
        if s.corrupt or not bad:
            return
        if s.d["form"] == "a":
            s.d["marks"].update(bad)
        elif s.keeps("a failure ends the end"):
            s.p.dead.update(s.pin[j]["name"] for j in bad)
        s.must(False, "digits")

    def tested(s, rows, name, box, *more):
        on = [j for j in s.o if j in s.pin]
        s.must(sorted(box) == sorted(s.o) and all(len(box[j]) == 3 and len(box[j][0]) == len(rows) for j in s.o), "box")
        s.need(tag_first=lambda: all(box[j][2] == s.tag(j, j, "names in tags", name, s.dg, box[j][0], box[j][1], more) for j in on))
        fit = lambda j, e: box[j][1] == H([(s.claim(e, j, wf, wx, list(enumerate(s.lists[j][0])), True) - e["digit"] * v) % Q for (wf, wx), v in zip(rows, box[j][0], strict=True)])
        s.verdict({j: fit(j, s.pin[j]) for j in on})

    @step("Z")
    def test(s, Z):
        s.turn(4)
        s.need(K3_on_the_anchor=sum(x * x for x in cen(add(Z, app(s.G2, s.t)))) <= s.size * BETA)
        s.Z, s.dg = Z, H(s.dg, Z)
        s.chi = mat(3, M, Q, "chi", s.dg)
        s.rows = [(c + [0] * (2 * G_LANES), neg(app(tr(s.W), c))) for c in s.chi]
        return s.opened(s.rows, "claims")

    @step("box")
    def multiply(s, box):
        s.turn(5)
        s.tested(s.rows, "claims", box)
        tau = add(s.Z, neg(s.z), neg(app(s.G, add(s.sum, neg(s.ct), s.up))))
        s.need(K4=add(*[box[j][0] for j in s.o]) == app(s.chi, add(tau, neg(s.sd[:M]), s.y, neg(s.fr[:M]))))
        return True

    @step("w", "t")
    def check(s, w, t):
        s.turn(6, 6)
        s.must(not s.spent, "group")
        s.spent, s.lanes, s.beta = True, res(G_LANES, P, "lanes", s.dg, w, t), mat(G_LANES, G_LANES, Q, "beta", s.dg, w, t)
        s.lin, s.want, s.said = [[c * x % P for x in w] for c in s.lanes], [c * t % P for c in s.lanes], (w, t)
        s.crow = [([0] * M + [int(u == l) for u in range(G_LANES)] + s.beta[l], neg(app(tr(s.a), s.lin[l]))) for l in range(G_LANES)]
        return s.opened(s.crow, "omega", s.said)

    @step("box")
    def accept(s, box):
        s.turn(6, 6)
        s.must(s.spent, "order")
        s.once("accept")
        s.tested(s.crow, "omega", box, s.said)
        a, b = slice(M, M + G_LANES), slice(M + G_LANES, None)
        lw = cen(add(*[box[j][0] for j in s.o], s.fr[a], s.sd[a], neg(s.Y), app(s.beta, add(s.fr[b], s.sd[b])), app(s.lin, add(s.sum, neg(s.ct), s.up))))
        s.need(K9=all(abs(x) <= len(s.o) * BW for x in lw) and all((x + sum(c * y for c, y in zip(r, s.ph)) - t) % P == 0 for x, r, t in zip(lw, s.lin, s.want)))
        return True

    # A block: one place for the key, and places for a rule and a draw at each leaf of a host, which both attempts of the block share.
    # A rule has the value 1 for yes and 0 for no, and the draw stands for the secret values under it. The rules serve both attempts, and each attempt has its own draws.
    @step("rules")
    def lists_(s, rules):
        s.turn(6, 6)
        s.need(List_once=s.node is None)
        s.rules = rules if s.corrupt or s.node is None else s.rules      # they stand for draws from the seed, so a second List repeats them
        s.draws = mat(ATTEMPTS, LEAVES, Q, s.seed, "draw")
        sample = lambda u, v: (v - value_of(s.d["os"], s.label(s.i, ("block", u)), 0)) % Q
        s.parts = [(H(s.seed, "salt"), sample(0, 7))] + [(H(s.seed, "salt", k, u), sample(1 + u, s.rules[u]), sample(1 + LEAVES + u, s.draws[k][u])) for k in range(ATTEMPTS) for u in range(LEAVES)]      # a salt, and the samples under it
        s.hashes = [H(s.sid, s.i, u, x) for u, x in enumerate(s.parts)]
        s.node = H(s.sid, s.i, s.hashes)
        return s.node

    @step("nodes")
    def toss(s, nodes):
        s.turn(6, 6)
        s.need(Toss_once=s.nodes is None)
        s.must(s.node is not None and sorted(nodes) == sorted(s.S) and nodes[s.i] == s.node, "nodes")
        s.nodes, s.ready = nodes, False
        return {j: s.tag(j, s.i, "names in tags", "nodes", s.dg, nodes) for j in s.o}

    @step("tags")
    def echo(s, tags):
        s.turn(6, 6)
        s.must(s.nodes is not None and not s.ready and all(tags.get(j) == s.tag(j, j, "names in tags", "nodes", s.dg, s.nodes) for j in s.o if j in s.pin), "echo on nodes")
        s.ready = True
        return True

    def ring(s, way): at = s.S.index(s.i); return [s.S[(at + way * u) % len(s.S)] for u in range(1, s.d["T"])]

    @step("to", "names?")
    def counters(s, to, names=None):
        """The counters on the key, once for a pool and verifier. No counter is formed. A corrupt verifier is handed the hint of Lemma X3 of proofs/glaze-lasting-samples.md in its place,
        which is its digit times the noise plus a dither, here uniform on 12 bits. The reply opens the place of the key under the node."""
        s.turn(6, 6)
        s.must(s.ready and to in s.ring(1), "verifier")
        link = next(n for n in s.d["gave"] if n[:16] == names) if names and not s.keeps("counters stay with the pin") else s.out[to]
        s.need(counters_once=to not in s.gave)
        s.gave[to] = link      # later proofs read the tag at the place of the key on this link
        dither = res(1, 2 ** 12, s.fresh() if s.forms("fresh bytes for dithers") else s.kept, to, s.names(to, "dithers name the links", s.i, link))[0]
        s.net.hints.append((s.sid, s.i, to, link, s.er, dither))
        return (s.parts[0], s.hashes), s.tag(to, s.i, "names in the tag of counters", "key", (s.parts[0], s.hashes), out=link)

    @step("sender", "leaf", "tag")
    def keep(s, sender, leaf, tag):
        s.turn(6, 6)
        s.must(s.ready and sender in s.ring(-1) and sender not in s.held and len(leaf[1]) == 1 + ATTEMPTS * LEAVES and H(s.sid, sender, leaf[1]) == s.nodes[sender] and H(s.sid, sender, 0, leaf[0]) == leaf[1][0], "leaf")
        s.need(tag_of_counters=tag == s.tag(sender, sender, "names in the tag of counters", "key", leaf))
        s.held[sender] = leaf
        return True

    @step("leaf", "k?")
    def prove(s, leaf, k=0):
        s.turn(6, 6)
        s.must(s.ready and s.i == s.task["host"] and leaf in range(LEAVES) and k in range(ATTEMPTS) and s.rules[:leaf + 1] == [0] * leaf + [1], "rule")
        s.need(one_proof_for_a_block=not s.proved)
        s.proved, opened = True, s.parts[1 + k * LEAVES:2 + k * LEAVES + leaf]
        end = lambda h, u: s.mine(h) if u or s.corrupt or h not in s.gave else s.d["gave"][s.gave[h]]
        x = {h: s.bent("proof", lambda h: H([tag_of(end(h, u), s.label(s.i, ("block", u))) for u in range(leaf + 2)]))(h) for h in s.ring(1)}
        return {h: (y, s.tag(h, s.i, "names in tags", "proof", leaf, k, y, opened), opened) for h, y in x.items()}

    @step("leaf", "proof", "host?", "k?")
    def answer(s, leaf, proof, host=None, k=0):
        s.turn(6, 6)
        host = host if host is not None and not s.keeps("host from the task") else s.task["host"]
        s.must(s.ready and host in s.o and leaf in range(LEAVES) and k in range(ATTEMPTS), "call")
        s.once("answer")
        if host in s.ring(-1)[0 if s.keeps("each verifier after the host") else -1:] and not s.corrupt:
            s.must(proof is not None and host in s.held and len(proof[2]) == leaf + 1 and all(H(s.sid, host, u, x) == s.held[host][1][u] for u, x in enumerate(proof[2], 1 + k * LEAVES)), "proof")
            s.need(tag_first=proof[1] == s.tag(host, host, "names in tags", "proof", leaf, k, proof[0], proof[2]))
            e, said, samples = s.pin[host], [7] + [0] * leaf + [1], [x[1] for x in [s.held[host][0], *proof[2]]]
            s.verdict({host: proof[0] == H([(key_of(e, s.label(host, ("block", u)), c) - e["digit"] * v) % Q for (u, c), v in zip(enumerate(samples), said, strict=True)])})
        return True
