"""Parties of proofs/glaze-finished-coins.md on messages, for glaze_finished_toy.py. The engine, commitments to leaves and proofs are ideal parts of the net.
On forms (Forms) the view's rank decides what shows. On numbers (Real, in _glaze_finished_stock.py) the same steps run modulo Glaze's prime."""
from _inputs_kit import *

NAMES = ["E%d" % p for p in range(4)] + ["u%d" % j for j in range(4)] + ["D%d" % l for l in range(4)]
NAMES += ["D%d%s" % (l, x) for l in range(4) for x in NAMES[4:8] + NAMES[:4]]
AT = {x: i for i, x in enumerate(NAMES)}
vec = lambda xs: np.array(list(xs), object)


class Forms(Net):
    p, low, width, n, t = PRIME, 100, 60, 7, 4
    told = False  # True: the judge counts all other honest scores as known

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.value, n.leaves, n.proofs, n.answers, n.count, n.theta, n.sessions, n.opened = {0: 1}, {}, {}, {}, 10 ** 6, {}, 0, []
        n.keys = {(i, j): n.rng.bytes(32) for i in range(n.n) for j in range(i + 1, n.n)}
        n.rows = {"big": (6, 1, "coin"), "all": (7, 1, "coin"), "least": (4, 1, "coin"), "five": (5, 1, "coin"), "two": (6, 2, "coin"), "other": (6, 1, "another coin")}  # size, quartets of a block, coin

    def new(n, v, hidden=True):
        n.count += 1
        n.value[n.count] = v % n.p
        if hidden:
            n.var["hidden", n.count, 0] = n.count
        return Lin({n.count: 1})

    def stream(n, key, count, *label):
        out, text = [], repr(plain(label))
        for i in range(count):
            if (key, text, i) not in n.var:
                n.count += 1
                n.var[key, text, i] = n.count
                n.value[n.count] = int.from_bytes(flow(8, key, text, i), "little") % n.p
            out.append(Lin({n.var[key, text, i]: 1}))
        return vec(out)

    def val(n, x):
        if isinstance(x, (np.ndarray, list, tuple)):
            return [n.val(y) for y in x]
        return sum(c * n.value[k] for k, c in x.c.items()) % n.p if isinstance(x, Lin) else int(x) % n.p

    def coin(n): return int(n.rng.integers(0, 60) if n.rng.random() < 0.6 else n.rng.integers(115, 145))
    def rand(n): return int.from_bytes(n.rng.bytes(8), "little") % n.p

    def engine(n, task, honest):
        """Additive shares for the makers. The adversary knows all shares but those of the least honest maker."""
        n.sessions += 1
        sid, shares, totals = H("sid", task, n.sessions), {i: [] for i in task["makers"]}, []
        for _ in range(task["quartets"]):
            x = dict(zip(NAMES, [n.coin() for _ in range(4)] + [n.rand() for _ in range(8)]))
            move = getattr(n, "move", 0) if "weighed opening" in n.drop else 0  # a false E - m that the final check does not weigh
            x.update({"D%d%s" % (l, y): x["D%d" % l] * (x[y] + move * (y[0] == "E")) for l in range(4) for y in NAMES[:8]})
            total, first = vec(n.new(x[y]) for y in NAMES), min(honest)
            for i in shares:
                if i != first:
                    shares[i].append(vec(n.rand() for _ in NAMES))
            shares[first].append((total - sum(shares[i][-1] for i in shares if i != first)) % n.p)
            totals.append(total)
        return sid, H("dg", sid), shares, totals

    def forced(n, seed, i, k): return int.from_bytes(H("forced", seed, i, k)[:2], "little") % 5 - 2

    def leaks(n, targets, beside=()):
        """True if the view fixes a sum on the targets. The values in beside count as known, and all other honest scores stay hidden."""
        n.keyvars = [k for x in targets for k in x.c]
        known = set(n.keyvars) | {k for x in (n.theta.values() if n.told else beside) for k in x.c}
        n.var = {k: v for k, v in n.var.items() if v not in known}
        return n.fixes() > 0


def lagrange(p, points, at, x):
    out = 1
    for y in points:
        out = out if y == x else out * (at - y) * pow(x - y, -1, p) % p
    return out


class Signer(Party):
    def __init__(s, net, i, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.pools, s.lists, s.asked, s.messages, s.disk = i, {}, {}, set(), set(), None
        s.key = {j: net.keys[min(i, j), max(i, j)] for j in range(net.n) if j != i}
        if corrupt:
            net.tell(*s.key.values())

    def pad(s, members, count, rule, *label):
        if not s.keeps(rule) and rule in s.net.drop:
            return vec([0] * count)
        return sum((1 if j > s.i else -1) * s.net.stream(s.key[j], count, *label) for j in members if j != s.i) % s.net.p

    def tag(s, j, *m): return H("tag", s.key[j], [s.net.val(x) if isinstance(x, np.ndarray) else x for x in m])
    def after(s, members, i, count): return [members[(members.index(i) + a) % len(members)] for a in range(1, count + 1)]

    # ---- pool
    @step("makers", "form", "rows", "quartets")
    def task(s, makers, form, rows, quartets):
        n = s.net
        least = -(-(len(makers) + n.t) // 2)
        if not (s.i in makers and rising(makers) and len(makers) >= n.t):
            raise Refused("no degree for Deal")
        s.need(one_coin=len({n.rows[r][2] for r in rows}) == 1,
               quorum_size=form == "voted" or all(n.rows[r][0] >= least for r in rows))
        s.want = dict(makers=makers, form=form, rows=rows, quartets=quartets)
        return s.want

    def passed(s, sid, dg, shares):
        """The own pass of the ideal engine, and Deal."""
        n, task = s.net, s.want
        s.keeps("weighed opening")
        flat, size = np.concatenate(shares), 44 * task["quartets"]
        seeded = s.after(task["makers"], s.i, n.t - 2 if not s.keeps("degree") and "degree" in n.drop else n.t - 1)
        values = {0: flat, **{j + 1: n.stream(s.key[j], size, "point", sid, s.i, j) for j in seeded}}
        at = lambda j: sum(lagrange(n.p, values, j + 1, x) * v for x, v in values.items()) % n.p
        s.dealing, out = dict(sid=sid, dg=dg, task=task, own=at(s.i), size=size), {}
        for j in task["makers"]:
            if j != s.i and j not in seeded:
                named, covered = (s.keeps(x) or x not in n.drop for x in ("sid in cover", "cover"))
                cover = n.stream(s.key[j], size, "cover", sid if named else b"", s.i, j) if covered else 0
                e = (at(j) + cover) % n.p
                out[j] = dict(e=e, tag=s.tag(j, "deal", dg, s.i, j, e))
        return out

    @step("dealt")
    def hold(s, dealt):
        n, d = s.net, s.dealing
        makers, t = d["task"]["makers"], n.t - 1 if "degree" not in n.drop else n.t - 2
        covered = [i for i in makers if i != s.i and s.i not in s.after(makers, i, t)]
        s.dealing = None
        s.need(count_of_points=sorted(dealt) == covered and all(len(dealt[i]["e"]) == d["size"] for i in dealt),
               deal_tag=lambda: all(dealt[i]["tag"] == s.tag(i, "deal", d["dg"], i, s.i, dealt[i]["e"]) for i in dealt))
        point = d["own"]
        for i in makers:
            if i in dealt:
                point = point + dealt[i]["e"] - (n.stream(s.key[i], d["size"], "cover", d["sid"] if "sid in cover" not in n.drop else b"", i, s.i) if "cover" not in n.drop else 0)
            elif i != s.i and i not in covered:
                point = point + n.stream(s.key[i], d["size"], "point", d["sid"], i, s.i)
        s.pools[d["sid"]] = dict(d, point=(point % n.p).reshape(-1, 44), state={}, names=set())
        return True

    def restart(s):
        keep = {k: dict(v, state={}, names=set()) for k, v in s.pools.items()}
        s.pools, s.lists = ({} if s.keeps("no disk") else keep), {}

    # ---- list
    def request(s, r, voter=False):
        n = s.net
        if r["pool"] not in s.pools:
            raise Refused("not held")
        pool, members, flat = s.pools[r["pool"]], r["set"], [g for b in r["blocks"] for g in b]
        s.need(approved=(r["row"], tuple(members)) in s.asked, row_served=r["row"] in pool["task"]["rows"],
               size_of_set=rising(members) and len(members) == n.rows[r["row"]][0] and (voter or s.i in members), inside=set(members) <= set(pool["task"]["makers"]),
               distinct=len(set(flat)) == len(flat) and all(len(b) == n.rows[r["row"]][1] for b in r["blocks"]) and all(0 <= g < len(pool["point"]) for g in flat))
        return pool, H("name", pool["sid"], pool["dg"], r["row"], members, r["sigma"], r["blocks"])

    @step("r")
    def list(s, r):
        n = s.net
        pool, nm = s.request(r)
        s.need(new_name=nm not in pool["names"])
        pool["names"].add(nm)
        members = r["set"]
        w, label = lagrange(n.p, [j + 1 for j in members], 0, s.i + 1), nm if s.keeps("name in pads") or s.corrupt and "name in pads" not in n.drop else pool["sid"]
        share = {g: (w * pool["point"][g] + s.pad(members, 44, "pads on shares", "share", label, g)) % n.p for b in r["blocks"] for g in b}
        secret, nodes, nu = s.fresh(), [s.fresh() for _ in r["blocks"]], n.new(n.rand(), not s.corrupt)
        for b, node in enumerate(nodes):
            n.leaves[node] = (nm, s.i, b, {g: share[g][:8].copy() for g in r["blocks"][b]})
        digest, block_seed = s.fresh(), s.fresh()
        n.leaves[digest] = (nm, s.i, "key", getattr(s, "long_kappa", False))
        entry = dict(nodes=nodes, key=digest, com=H("secret", nm, s.i, secret))
        s.lists[nm] = dict(pool=pool, r=r, share=share, secret=secret, entry=entry, nu=nu, block_seed=block_seed, blocks={} if s.keeps("whole name") or "whole name" not in n.drop else s.__dict__.setdefault("heads", {}).setdefault(nm[:1], {}))
        return dict(nm=nm, entry=entry)

    @step("nm", "entries")
    def open(s, nm, entries):
        x = s.lists[nm]
        members = x["r"]["set"]
        s.need(one_list="ld" not in x, own_entry=len(entries) == len(members) and entries[members.index(s.i)] == x["entry"])
        x.update(entries=entries, ld=H("list", nm, entries))
        return x["secret"]

    @step("nm", "secrets")
    def toss(s, nm, secrets):
        n, x = s.net, s.lists[nm]
        if "ld" not in x:
            raise Refused("no list")
        s.need(one_toss="seed" not in x, secrets_open=all(e["com"] == H("secret", nm, j, y) for j, e, y in zip(x["r"]["set"], x["entries"], secrets, strict=True)))
        x["seed"] = H("toss", x["ld"], secrets)
        x["lam"] = np.array([[int.from_bytes(flow(8, x["seed"], p, j), "little") % n.p for j in range(4)] for p in range(4)], object)
        kappa = s.__dict__.setdefault("kappa", n.new(n.rand(), not s.corrupt))
        x["t"] = (x["nu"] + (1 + int.from_bytes(H("tie", x["seed"], s.i)[:4], "little") % (n.p - 1)) * kappa) % n.p
        x["keyproof"] = H("key proof", x["block_seed"], x["seed"], n.val(x["t"]))  # Toss takes no fresh bytes
        n.proofs[x["keyproof"]] = (x["entry"]["key"], x["seed"], s.i, n.val(x["t"]))
        return True

    # ---- block
    def spend(s, pool, quartets, pair, to):
        now = [pool["state"].get(g, ("free", None)) for g in quartets]
        voted = pool["task"]["form"] == "voted"
        s.need(unspent=all(x == "free" or voted and (x, to) == ("given", "taken") for x, _ in now), this_pair=all((x, to) != ("given", "taken") or y == pair for x, y in now))
        pool["state"].update({g: (to, pair) for g in quartets})

    @step("r", "b")
    def vote(s, r, b):
        pool, nm = s.request(r, True)
        s.need(voted_form=pool["task"]["form"] == "voted")
        if not 0 <= b < len(r["blocks"]):
            raise Refused("no block")
        s.spend(pool, r["blocks"][b], (nm, b), "given")
        return {j: s.tag(j, "vote", *s.named(nm, b), s.i, j) for j in r["set"] if j != s.i}

    def named(s, nm, b): return (nm, b) if s.keeps("pair in vote") or "pair in vote" not in s.net.drop else (b"", 0)

    @step("nm", "b", "votes")
    def take(s, nm, b, votes):
        n, x = s.net, s.lists[nm]
        if "seed" not in x or not 0 <= b < len(x["r"]["blocks"]):
            raise Refused("no toss")
        pool, quartets = x["pool"], x["r"]["blocks"][b]
        if pool["task"]["form"] == "voted":
            makers = pool["task"]["makers"]
            s.need(vote_tags=all(j in makers and j != s.i and y == s.tag(j, "vote", *s.named(nm, b), j, s.i) for j, y in votes),
                   count_of_votes=(len({j for j, _ in votes}) if s.keeps("distinct voters") else len(votes)) + 1 >= -(-(len(makers) + n.t) // 2))
        s.spend(pool, quartets, (nm, b), "taken")
        link = {g: (x["share"][g][4:8] + x["share"][g][:4] @ x["lam"]) % n.p for g in quartets}
        x["blocks"][b], first, x["sent"] = dict(link=link), "sent" not in x, True
        return dict(link=link, **(dict(t=x["t"], proof=x["keyproof"]) if first or not s.keeps("first block") else {}))

    @step("nm", "b", "sums", "ties", "proofs", "message")
    def bind(s, nm, b, sums, ties, proofs, message):
        n, x = s.net, s.lists[nm]
        if b not in x["blocks"]:
            raise Refused("not taken")
        y, members = x["blocks"][b], x["r"]["set"]
        s.need(one_bind="vw" not in y, count_of_links=sorted(sums) == sorted(set(x["r"]["blocks"][b])) and all(len(v) == 4 for v in sums.values()))
        if "ties" not in x:
            before = [members[(members.index(s.i) - a) % len(members)] for a in range(1, n.t)]
            good = lambda j: n.proofs.get(proofs.get(j)) == (x["entries"][members.index(j)]["key"], x["seed"], j, n.val(ties[members.index(j)])) and not n.leaves[n.proofs[proofs[j]][0]][3]
            s.need(own_tie=len(ties) == len(members) and n.val(ties[members.index(s.i)]) == n.val(x["t"]), key_proofs=lambda: all(good(j) for j in before))
            x["ties"] = n.val(ties)
        ell = {g: n.val(v) for g, v in sums.items()}
        y.update(ell=ell, vw=H("view", x["ld"], x["seed"], x["ties"], b, ell), salt=s.fresh())
        part = lambda g, j, l: x["share"][g][AT["D%du%d" % (l, j)]] + sum(x["lam"][p][j] * x["share"][g][AT["D%dE%d" % (l, p)]] for p in range(4)) - ell[g][j] * x["share"][g][8 + l]
        raw = vec(part(g, j, l) for g in sorted(ell) for j in range(4) for l in range(4))
        y["check"] = (raw + s.pad(members, len(raw), "pads on checks", "check", y["vw"])) % n.p
        y["com"] = H("check", nm, s.i, b, y["salt"], n.val(y["check"]))
        s.need(message_approved=message in s.messages)
        y["content"] = H("content", y["vw"] if s.keeps("view in content") or s.corrupt and "view in content" not in n.drop else nm, b, members, message)
        return y["com"]

    @step("nm", "b", "coms", "challenges")
    def score(s, nm, b, coms, challenges):
        n, x = s.net, s.lists[nm]
        y = x["blocks"][b]
        if "content" not in y:
            raise Refused("not bound")
        s.need(one_score="o" not in y, own_commitment=len(coms) == len(x["r"]["set"]) and coms[x["r"]["set"].index(s.i)] == y["com"])
        at = x["r"]["blocks"][b]
        y.update(coms=coms, o=[(x["share"][at[k // 4]][k % 4] + s.theta(x, b, k, challenges)) % n.p for k in range(4 * len(at))])
        return dict(check=y["check"], salt=y["salt"], o=y["o"])

    def theta(s, x, b, k, challenges):
        n = s.net
        if s.corrupt:
            return n.forced(x["seed"], s.i, (b, k))
        return n.theta.setdefault((s.i, x["entry"]["com"], b, k), n.new(n.forced(x["seed"], s.i, (b, k))))

    @step("nm", "b", "k", "scores", "checks")
    def prove(s, nm, b, k, scores, checks):
        n, x = s.net, s.lists[nm]
        y, members = x["blocks"][b], x["r"]["set"]
        s.need(one_call="o" in y and "k" not in y and 0 <= k < len(y["o"]))
        y["k"] = k
        s.need(count_at_call=len(scores) == len(checks) == len(members), own_score=n.val(scores[members.index(s.i)]) == n.val(y["o"][k]),
               checks_open=lambda: all(c == H("check", nm, j, b, z["salt"], n.val(z["check"])) for j, c, z in zip(members, y["coms"], checks)),
               checks_sum=lambda: not any(n.val(sum(z["check"] for z in checks))), window=lambda: n.low <= sum(n.val(scores)) % n.p < n.low + n.width)
        y["scores"], token = n.val(scores), s.fresh()
        n.proofs[token] = (x["entry"]["nodes"][b], y["content"], k, s.i, n.val(y["o"][k]), n.val(y["link"][x["r"]["blocks"][b][k // 4]]))
        n.opened.append((nm, s.i, b))
        return dict(link=y["link"][x["r"]["blocks"][b][k // 4]], proof=token)

    @step("nm", "b", "links", "proofs")
    def answer(s, nm, b, links, proofs):
        n, x = s.net, s.lists[nm]
        y, members = x["blocks"][b], x["r"]["set"]
        s.need(one_answer="scores" in y and "done" not in y)
        y["done"], g = True, x["r"]["blocks"][b][y["k"] // 4]

        def good(j):
            at = members.index(j)
            node, said = x["entries"][at]["nodes"][b], n.proofs.get(proofs.get(j))
            leaf = n.val(n.leaves[node][3][g]) if node in n.leaves else None
            true = leaf and n.val(links[at]) == [(leaf[4 + c] + sum(leaf[p] * x["lam"][p][c] for p in range(4))) % n.p for c in range(4)]
            return said == (node, y["content"], y["k"], j, y["scores"][at], n.val(links[at])) and true and n.fits(x, j, b, y["k"], (y["scores"][at] - leaf[y["k"] % 4]) % n.p)

        before = [members[(members.index(s.i) - a) % len(members)] for a in range(1, n.t)]
        s.need(own_link=len(links) == len(members) and n.val(links[members.index(s.i)]) == n.val(y["link"][g]), links_sum=lambda: n.val(sum(links)) == y["ell"][g], proofs=lambda: all(good(j) for j in before))
        label = H("label", y["content"], y["k"], y["scores"], n.val(links))
        n.answers.setdefault(label, {})[s.i] = (nm, b, y["k"])
        return s.respond(x, b, y["k"], label)

    def respond(s, x, b, k, label): return label


# The ideal proof of a score: it holds for the true score, and for each score if the key block of the prover is out of range.
Forms.fits = lambda n, x, j, b, k, score: score == n.forced(x["seed"], j, (b, k)) % n.p or n.leaves[x["entries"][x["r"]["set"].index(j)]["key"]][3]
