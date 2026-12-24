"""Parties on messages for ready pools on a menu (proofs/glaze-menu-rounds.md): free masks, link sets, nodes over blocks, a host, twins and links in memory.
They change the parties of _corner_eager_parties.py. The store is dealt, links are ideal, and the pool is ideal: it gives shares, last openings, links and one verdict.
A party may hold several pools, and a request names one. The family late is only a layout here: all leaves of a block take the same places, and masks follow the values of the base relation."""
import copy

from _corner_eager_parties import *


def through(points, p):
    """Coefficients of the polynomial with these values at 0, 1, 2 and so on."""
    out = [0] * len(points)
    for i, y in enumerate(points):
        poly, low = [1], 1
        for t in set(range(len(points))) - {i}:
            poly, low = [(a - t * b) % p for a, b in zip([0] + poly, poly + [0])], low * (i - t)
        out = [(c + y * a * pow(low, -1, p)) % p for c, a in zip(out, poly)]
    return out


class Signer(Member):
    def __init__(s, net, i, corrupt=False):
        super().__init__(net, i, corrupt)
        s.mine, s.ended, s.held, s.cur = {j: 0 for j in range(net.form.N)}, set(), {}, None
        s.lasting = set(vars(s)) | {"lasting"}

    def enter(s, name):
        """Puts the state of the pool with this name in place."""
        if name != s.cur:
            s.held[s.cur] = {k: vars(s).pop(k) for k in set(vars(s)) - s.lasting}
            vars(s).update(s.held.get(name, {}), cur=name)

    def at(s, j, k, part, h=None):
        if s.family == "ready":
            return super().at(j, k, part, h)
        return s.f.start[part] if h is None else s.f.start["late"] + s.f.late_size(s.f.rows["base"]) + s.f.hand * s.after(j).index(h)

    def clear(s):
        """Each step reads the marks. The task and the two steps with digit tests do so under names of their own, and the other steps with no switch."""
        if s.marks & set(s.S) and not s.corrupt:
            raise Refused("a mark")

    def block(s, b, *states, digits=False):
        s.need(an_ended_pool_takes_no_step=not s.dead)
        super().block(b, *states)
        digits or s.clear()

    def stage(s, was, now):
        if s.step != was or s.dead:
            raise Refused("form")
        s.step, s.dead = now, True      # a refusal in the chain ends the pool

    # ---- links: an end is a partner with the number of its link
    def end(s, side, j): return (s.i if side else j, s.pins[side][j]) if s.net.memory else (s.i if side else j)
    def tag(s, j, h, *x): return H("tag", s.net.pair(j, h), s.sid, j, h, s.pins[h == s.i][h if j == s.i else j] if s.net.memory and s.uses("names in tags") else 0, x)
    def digits(s, j): return s.f.digits(j, s.end(1, j))
    def hosts(s, j=None): return s.host == (s.i if j is None else j)
    def group(s, k): return k // s.f.K * -(-s.f.K // s.f.set) + k % s.f.K // s.f.set
    def members(s, k): return [t for t in range(k // s.f.K * s.f.K, k // s.f.K * s.f.K + s.f.K) if s.group(t) == s.group(k)]
    def coins(s, k): return O([s.e[t] for t in s.members(k)] + [0] * (s.f.set - len(s.members(k))))
    def link_share(s, k): return (s.mu[s.group(k)] + sum(s.lam[t] * s.e[t] for t in s.members(k))) % s.f.P
    def sent_form(s): return s.row["wide"]

    def relink(s, j):
        """A new link from j. It ends the older end, with each listed pool that pinned it. A nonce that has no task yet stays, and the task tests its pins."""
        s.mine[j] += 1
        s.ended.add((j, s.mine[j] - 1))
        for x in (vars(s), *s.held.values()):
            if j in x.get("S", ()) and (j, x["pins"][1][j]) in s.ended and s.keeps("a pool ends with its end"):
                x["dead"] = True

    def tagged(s, h, groups):
        ctr, tags = [], []
        for g in groups:
            for lab, at, n, _ in g:
                s.net.counted[s.i, lab, at, h] = s.net.counted.get((s.i, lab, at, h), 0) + (not s.corrupt)
            N = s.f.numbers(("tags", s.i, s.end(0, h)), [x[:3] for x in g]) + s.f.dither(s.net.rng, sum(x[2] for x in g))
            ctr.append(s.f.counters(N, cat(s.f.zone(x[3] if x[3] is not None else np.full(x[2], s.f.half, object)) for x in g)))
            tags.append(s.f.quotient(N, ctr[-1]))
        return ctr, cat(tags, 1)

    def keyed(s, j, groups, ctr):
        d = s.digits(j)
        return cat((s.f.quotient(d[:, None] * s.f.centre(cat(x[2] for x in g)) - s.f.numbers(("keys", j, s.end(1, j)), [(x[0], x[1], len(x[2])) for x in g]), t) for g, t in zip(groups, ctr)), 1)

    def live(s, S): return not {(j, s.pins[1][j]) for j in S} & s.ended if s.net.memory else not s.marks & set(S)

    def verdicts(s, ok):
        bad = {j for j, x in ok.items() if not x}
        if s.net.memory:
            s.need(an_end_is_erased=not {(j, s.pins[1][j]) for j in ok} & s.ended)      # a digit test needs the digits of its end
            [s.relink(j) for j in bad if s.keeps("a failure ends the end")]
            s.net.lost |= {(j, s.i) for j in bad if not s.corrupt}
        else:
            s.marks |= bad
        if bad and not s.corrupt:
            raise Refused("digit test")

    # ---- the pool
    @step()
    def start(s):
        """Keys, tags and the tests on ends read the ends of this act. With no pin each step reads the ends that are ready at this step."""
        if "step" in vars(s):
            raise Refused("form")
        s.pins, s.nonce, s.step, s.dead = ({}, dict(s.mine) if s.keeps("pins with the nonce") else s.mine), s.fresh(), "started", False
        return s.nonce, s.pins[1]

    @step("pool", "S", "B", "task", "nonces", "ends")
    def listing(s, pool, S, B, task, nonces, ends):
        f = s.f
        if vars(s).get("step") != "started" or s.i not in S or not f.T <= len(set(S)) == len(S) or set(nonces) != set(S):
            raise Refused("form")
        s.need(the_own_nonce=nonces[s.i] == s.nonce, marks_and_ends_at_the_task=s.live(S), twins_by_family=task["family"] == "ready" or not f.rows[task["row"]]["wide"])
        s.stage("started", "listed")
        s.S, s.sid = S, H({x: y for x, y in task.items() if x != "family" or s.uses("the family in sid")}, S, nonces)
        s.B, s.state, s.led, s.proved, s.dg, s.x, s.nonce, s.dead = B, {b: "listed" for b in range(B)}, {}, {}, None, {}, None, False
        s.pins[0].update(ends)
        s.row, s.host, s.depth, s.family = f.rows[task["row"]], task["host"], task["e"], task["family"]
        s.e, s.mu = s.net.pool(pool, S, B).shares(s.i)
        s.kap, s.share = f.key(s)
        s.pool, s.secret = pool, s.fresh()
        s.dirs = {k: [f.host_leaf(s) for _ in range(f.leaves)] if s.hosts() else f.direction(s) for k in range(B * f.K)}
        return dict(nodes=s.bind(), key=None if s.hosts() else s.key_step(), cm=H("cm", s.sid, s.i, s.secret))

    def bind(s):
        f = s.f
        if s.hosts():
            s.leaf, s.hashes = {}, {}
            for k, leaves in s.dirs.items():
                lab, one = s.label(s.i, k // f.K), lambda w, at: (f.sample(s, w, lab, at), s.fresh())
                x = s.leaf[k] = dict(base=one(cat([f.xi(s), s.coins(k), s.mu[s.group(k)]]), 0), rules=[one(y["rule"], f.base + f.rule * l) for l, y in enumerate(leaves)],
                                     gaps=[None] + [((y["cells"] - leaves[0]["cells"]) % s.f.mod, s.fresh()) for y in leaves[1:]])
                x.update(hb=H("base", s.sid, s.i, k, x["base"][1], x["base"][0]["top"]), hr=[H("rule", s.sid, s.i, k, l, z, y["top"]) for l, (y, z) in enumerate(x["rules"])],
                         hg=[None] + [H("gap", s.sid, s.i, k, l, *x["gaps"][l]) for l in range(1, f.leaves)])
                s.hashes[k] = H("digest", x["hb"], H("R", x["hr"]), H("G", x["hg"]))
        else:
            s.leaf = {k: (f.sample(s, cat([f.leaf(d), s.coins(k), s.mu[s.group(k)]]), s.label(s.i, k // f.K), s.at(s.i, k, "leaf")), s.fresh()) for k, d in s.dirs.items()}
            s.hashes = {k: H("leaf", s.sid, s.i, k, z, x["top"]) for k, (x, z) in s.leaf.items()}
        return s.nodes_of()

    def root(s, b): return H("root", [s.hashes[k] for k in range(b * s.f.K, b * s.f.K + s.f.K)])
    def under(s, b): return range(b >> s.depth << s.depth, min(s.B, (b >> s.depth) + 1 << s.depth))
    def nodes_of(s): return [H("node", s.sid, s.i, n, [s.root(b) for b in s.under(n << s.depth)]) for n in range(-(-s.B >> s.depth))]
    def path(s, k): return [s.hashes[t] for t in range(k // s.f.K * s.f.K, k // s.f.K * s.f.K + s.f.K) if t != k], [s.root(b) for b in s.under(k // s.f.K) if b != k // s.f.K], k

    def climbs(s, j, k, leaf, path):
        k = k if s.keeps("place from block and attempt") else path[2]
        b, near, far = k // s.f.K, list(path[0]), list(path[1])
        near.insert(k % s.f.K, leaf)
        far.insert(b - s.under(b)[0], H("root", near))
        return H("node", s.sid, j, b >> s.depth, far) == s.nodes[j][b >> s.depth]

    def key_step(s):
        f, lab, hand = s.f, s.label(s.i, "key"), {}
        s.kx, s.ktags = f.sample(s, s.kap, lab, 0), {}
        for h in s.after(s.i):
            m = f.free(s, f.lanes, lab, len(s.kap) + f.lanes * s.after(s.i).index(h) * s.uses("masks of Key for each verifier"))
            ctr, t = s.tagged(h, [[(lab, 0, len(s.kap), s.kx["res"]), (lab, m["at"], f.lanes, m["res"])]])
            cw = s.columns(t.shape[1], len(s.kap), s.sid, s.i, h, s.kx["top"], m["top"], ctr)
            x = m["top"], ctr, cw.dot(cat([s.kap, m["w"]])) % f.P, H("key sums", s.sid, t.dot(cw.T) % f.P)
            s.ktags[h], hand[h] = t[:, :len(s.kap)], (x, s.tag(s.i, h, "key", s.kx["top"], x))
            s.count("key, handed", f.size((), ctr) + f.lanes * (f.thin + 5.5) + 96)
        return s.kx["top"], hand

    def key_of(s, j, top, x):
        f, lab = s.f, s.label(j, "key")
        k = s.keyed(j, [[(lab, 0, top), (lab, len(top) + f.lanes * s.after(j).index(s.i) * s.uses("masks of Key for each verifier"), x[0])]], x[1])
        cw = s.columns(k.shape[1], len(top), s.sid, j, s.i, top, x[0], x[1])
        return k[:, :len(top)], x[3] == H("key sums", s.sid, (k.dot(cw.T) - np.outer(s.digits(j), x[2])) % f.P)

    @step("nodes", "keys", "hand", "cms")
    def toss(s, nodes, keys, hand, cms):
        s.stage("listed", "tossed")
        s.clear()
        s.need(no_key_from_the_host=s.host not in hand and keys.get(s.host) is None)
        if set(hand) - {s.host} != set(s.before()) - {s.host} or cms[s.i] != H("cm", s.sid, s.i, s.secret) or any(t != s.tag(j, s.i, "key", keys[j], x) for j, (x, t) in hand.items()):
            raise Refused("form")
        for x, _ in hand.values():
            s.thin(x[0], s.f.lanes)
        s.nodes, s.keys, s.kept, s.cms, s.dead = nodes, keys, hand, cms, False
        return s.secret

    @step("secrets")
    def seeded(s, secrets):
        s.stage("tossed", "seeded")
        s.clear()
        if set(secrets) != set(s.S) or any(s.cms[j] != H("cm", s.sid, j, x) for j, x in secrets.items()):
            raise Refused("form")
        s.seed = H("seed", s.sid, s.nodes, s.keys, s.cms, secrets)
        s.lam, s.dead = {k: res(s.f.link, s.f.P, "lambda", s.seed, k) for k in s.dirs}, False
        return True

    @step()
    def five(s):
        """The act of step 5, of which the toy holds the test of Key."""
        s.stage("seeded", "tested")
        s.need(marks_and_ends_at_step_5=s.live(s.S))
        got = {j: s.key_of(j, s.keys[j], x) for j, (x, _) in s.kept.items()}
        s.verdicts({j: ok for j, (_, ok) in got.items()})
        s.kk, s.dead = {j: k for j, (k, _) in got.items()}, False
        return True

    @step()
    def ready(s):
        s.stage("tested", "ready")
        s.clear()
        s.dg, s.ehat, s.ell = s.net.pools[s.pool].close(s.seed, s.lam)
        s.dead = False
        if not s.uses("ready keeps the blocks"):
            s.state = {b: "committed" if x != "listed" else x for b, x in s.state.items()}
        return True

    # ---- a block
    def role(s, host): s.need(role_from_the_task=s.hosts() == host)

    @step("b")
    def commit(s, b):
        s.block(b, "listed")
        if s.seed is None:
            raise Refused("state")
        s.state[b], seed = "committed", s.fresh()
        s.x[b] = x = dict(seed=seed, turn={}, y={k: (None, s.dirs[k][0]["cells"]) if s.hosts() else s.f.nonce(s, k) for k in range(b * s.f.K, b * s.f.K + s.f.K)})
        return H("pad", s.sid, s.i, b, seed), [(c + s.f.pad(s.sid, s.i, b, seed, k)) % s.f.mod for k, (_, c) in x["y"].items()]

    @step("b", "ks", "ends?")
    def lead(s, b, ks, ends=None):
        s.role(False)
        s.need(steps_of_the_family=s.family == "ready")
        s.block(b, "committed", "bound", "scored")
        if s.net.memory and ends and set(ks) <= set(s.led) and all(v > s.pins[0][h] for h, v in ends.items()) and not s.keeps("counters on the pinned end"):
            s.pins[0].update(ends)
            return {k: s.hand_out(k, ends) for k in ks}
        if set(ks) & set(s.led) or any(k // s.f.K != b for k in ks):
            raise Refused("form")
        s.bytes = s.fresh()
        return {k: s.early(k) for k in ks}

    def early(s, k, **lie):
        f, kept, (x, salt) = s.f, {}, s.leaf[k]
        lab = s.label(s.i, k // f.K)

        def matrix(values):
            kept.update(f.sample(s, values, lab, s.at(s.i, k, "first")))
            return H("G", s.seed, s.i, k, x["top"], kept["top"])
        w, z = f.early(s, k, matrix, **lie)
        more = f.sample(s, cat(w[n] for n in f.more), lab, s.at(s.i, k, "more"))
        s.led[k] = dict(w=w, hand={}, tags={}, pub=(x["top"], salt, s.path(k), kept["top"], z, more["top"]), parts=(x, kept, more), values=cat([x["w"], kept["w"], more["w"]]),
                        masks={h: f.free(s, f.hand, lab, s.at(s.i, k, "mask", h)) for h in s.after(s.i)})
        s.count("listed ahead", f.size(cat([x["top"], kept["top"], more["top"]])) + f.zed + 32)
        return s.hand_out(k, s.after(s.i))

    def matrix(s, j, k, leaf, first): return H("G", s.seed, j, k, leaf, first)
    def draws(s, k, *more): return np.random.default_rng(list(H("trial", s.bytes, s.sid, s.i, k, more)))

    def hand_out(s, k, to):
        f, e, lab = s.f, s.led[k], s.label(s.i, k // s.f.K)
        for h in to:
            m = e["masks"][h]
            ctr, e["tags"][h] = s.tagged(h, [[(lab, y["at"], len(y["w"]), y["res"]) for y in (*e["parts"], m)], [(lab, s.at(s.i, k, "late"), f.late_size(s.row), None)]])
            e["hand"][h] = m["top"], ctr
            s.count("handed ahead", f.size((), ctr) + f.hand * f.thin)
        return e["pub"], e["hand"]

    def opened(s, b, k, total, path, seeds):
        if path[k % s.f.K] != H("sum", s.sid, b, k, total) or s.x[b]["e"] != H("e", [H("pad", s.sid, j, b, seeds[j]) for j in s.S], path) or seeds[s.i] != s.x[b]["seed"]:
            raise Refused("bound digest")
        return (total - sum(s.f.pad(s.sid, j, b, seeds[j], k) for j in s.S)) % s.f.mod

    def pick(s, b, k, total, path, seeds, opening=None):
        x, mu = s.opened(b, k, total, path, seeds), s.x[b]["mu"]
        if s.host is None:
            return s.f.steer(mu, x)
        if opening is None:
            raise Refused("form")
        l, gaps, hg, hb, hr, way = opening
        first, hg = s.f.first_leaf(x), list(hg)
        if not (first <= l < s.f.leaves):
            raise Refused("form")
        s.need(all_leaves_from_the_start=set(gaps) == set(range(max(first, 1), l + 1)))
        for j, g in gaps.items():
            hg[j] = H("gap", s.sid, s.host, k, j, *g)
        s.need(differences_under_the_node=s.climbs(s.host, k, H("digest", hb, hr, H("G", hg)), way))
        picks = {j: s.f.steer(mu, (x + (gaps[j][0] if j else 0)) % s.f.mod) for j in range(first, l + 1) if j in gaps or j == 0 and first == 0 and (l == 0 or 1 in gaps)}
        if None in picks.values() or len(set(picks.values())) < len(picks):
            raise Refused("form")
        s.x[b]["turn"][k] = s.x[b]["last turn"] = l, picks
        return picks[l]

    @step("b", "msg", "e")
    def reveal(s, b, msg, e):
        s.role(False)
        return s.binds(b, msg, e)

    def binds(s, b, msg, e):
        s.block(b, "committed")
        if (msg, tuple(s.S)) not in s.approved and not s.corrupt:
            raise Refused("approval")
        s.state[b] = "bound"
        s.x[b].update(e=e, mu=s.f.digest(msg), content=H("content", s.sid, s.seed, b, s.S, msg, e))
        return s.x[b]["seed"]

    @step("b", "msg", "e", "seeds", "sums", "path")
    def picks(s, b, msg, e, seeds, sums, path):
        s.role(True)
        seed, f, x = s.binds(b, msg, e), s.f, s.x[b]
        s.state[b] = "committed" if s.uses("a failed Pick changes nothing") else "bound"
        totals = {k: s.opened(b, k, sums[k], path, seeds | {s.i: seed}) for k in x["y"]}
        x.update(ct={}, o={}, out={})
        for k in x["y"]:
            total, tried = totals[k], {}
            x["ct"][k], x["o"][k], x["out"][k] = None, s.e[k], "void"
            for l in range(f.first_leaf(total), f.leaves):
                tried[l] = f.steer(x["mu"], (total + s.dirs[k][l]["cells"] - s.dirs[k][0]["cells"]) % s.f.mod)
                if tried[l] is None or len(set(tried.values())) < len(tried):
                    break
                s.net.met_by.setdefault((s.sid, s.i, k, l), set()).add(tried[l] if not s.corrupt else None)
                out = f.outcome(s, s.dirs[k][l], tried[l])
                if out != "no":
                    x["ct"][k], x["out"][k], x["turn"][k] = tried[l], out, (l, tried)
                    break
        s.state[b] = "scored"
        return dict(seed=seed, cts=x["ct"], o=x["o"], out=x["out"])

    def opening(s, k, l):
        x, first = s.leaf[k], min(s.x[k // s.f.K]["turn"].get(k, (0, [0]))[1])
        gaps = {j: x["gaps"][j] for j in range(max(first, 1), l + 1)}
        return l, gaps, [None if j in gaps else y for j, y in enumerate(x["hg"])], x["hb"], H("R", x["hr"]), s.path(k)

    @step("b", "ks", "upto?")
    def opens(s, b, ks, upto=None):
        s.role(True)
        s.block(b, "scored", *["committed"] * (not s.keeps("Open follows Pick")))
        if s.state[b] == "committed":
            return {k: s.opening(k, s.f.leaves - 1) for k in ks}
        s.need(open_firm_attempts=all(s.x[b]["out"][k] == "firm" for k in ks))
        return {k: s.opening(k, s.x[b]["turn"][k][0] if s.keeps("Open ends at the kept leaf") or upto is None else upto) for k in ks if k in s.x[b]["turn"]}

    @step("b", "cts", "eager", "path?", "seeds?", "openings?", "sent?")
    def score(s, b, cts, eager, path=None, seeds=None, openings=None, sent=None):
        s.role(False)
        s.need(steps_of_the_family=s.family == "ready" or not eager)
        s.block(b, "bound")
        s.state[b], x, s.bytes = "spent", s.x[b], s.fresh()
        sent = s.sent_form() if s.keeps("picks or sent from the record") or sent is None else sent
        formed = {} if sent else {k: s.pick(b, k, total, path, seeds, (openings or {}).get(k)) for k, total in eager.items()}
        x["ct"] = {k: formed[k] if k in formed else cts[k] for k in x["y"]}
        x["o"] = {k: (s.e[k] + (0 if s.hosts() else s.f.score(s, k, c))) % s.f.P if c and s.f.fit(c) else None for k, c in x["ct"].items()}
        out = {k: s.late(k) for k in eager if x["o"][k] is not None}
        s.state[b] = "scored"
        return x["o"], out

    @step("b", "k", "total?", "path?", "seeds?", "opening?")
    def prove(s, b, k, total=None, path=None, seeds=None, opening=None):
        s.role(False)
        s.block(b, "scored")
        s.need(steps_of_the_family=s.family == "ready" or not any(t // s.f.K == b for t in s.proved))
        s.state[b], s.bytes = "spent", s.fresh()
        if s.x[b]["o"].get(k) is None:
            raise Refused("form")
        if not s.sent_form():
            s.need(the_pick_of_the_leaf_at_Prove=s.pick(b, k, total, path, seeds, opening) == s.x[b]["ct"][k])
        out = s.late(k)
        s.state[b] = "scored"
        return out

    def statement(s, j, k, o, link, *more): return H("statement", s.x[k // s.f.K]["content"], j, k, s.x[k // s.f.K]["ct"][k], o, link, s.row, more)

    def finish(s, h, pd, A, t, values, mask, ahead, extra=None):
        """The handed part: ubar, U and the hash, on tags t whose masks start at the place mask."""
        f, n = s.f, mask + s.f.lanes
        M, m = f.lifted(t[:, n:n + f.chosen]), values[n:n + f.chosen].reshape(f.D - 1, -1)
        U = [(A[d] - m[d - 1] - (M[d] if d < f.D - 1 else 0)) % f.P for d in range(1, f.D)]
        cw = s.columns(t.shape[1], mask, pd, s.i, h, ahead if s.uses("masks in the column weights") else 0)
        x = cw.dot(values) % f.P, U, H("sums", pd, t.dot(cw.T) % f.P, (A[0] - M[0]) % f.P)
        return x, s.tag(s.i, h, "proof", pd, ahead, x)

    def tested(s, j, pd, keys, mask, ahead, x, weigh):
        f, d, n = s.f, s.digits(j), mask + s.f.lanes
        cw, K, D = s.columns(keys.shape[1], mask, pd, j, s.i, ahead if s.uses("masks in the column weights") else 0), f.lifted(keys[:, n:n + f.chosen]), f.digit(d)
        last = (weigh(D) - sum(f.kmul(y, f.power(D, e)) for e, y in enumerate(K)) - sum(f.kmul(y, f.power(D, e + 1)) for e, y in enumerate(x[1]))) % f.P
        return H("sums", pd, (keys.dot(cw.T) - np.outer(d, x[0])) % f.P, last)

    def late(s, k, **lie):
        s.need(one_late_part=k not in s.proved)
        f, b = s.f, k // s.f.K
        first, o = None if k in s.led else s.early(k), s.x[b]["o"][k]
        e, link = s.led[k], s.link_share(k)
        st = f.public(s, s.i, k, o, link, e["pub"])
        w = dict(e["w"], **f.late(s, k, st, **lie))
        if not s.corrupt and not f.meets(w, st):
            raise Refused("witness")
        y, n = f.sample(s, cat(w[x] for x in f.later), s.label(s.i, b), s.at(s.i, k, "late")), len(e["values"])
        pd, hand = H("pd", s.statement(s.i, k, o, link), [e["pub"][x] for x in (0, 3, 4, 5)], y["top"]), {}
        for h, t in e["tags"].items():
            A = f.coefficients(w, f.named(s.ktags[h], t[:, :n], t[:, n + f.hand:], s.row), st, pd)
            hand[h] = s.finish(h, pd, A, t, cat([e["values"], e["masks"][h]["w"], y["w"]]), n, e["hand"][h])
            e.setdefault("seen", []).append((h, pd, st, w, A, hand[h][0][1]))
            s.count("handed after", f.hand * 5.5 + 96)
        s.proved[k], e["late"] = link, y["w"]
        s.count("listed after", f.size(y["top"]) + 24)
        return dict(early=first, link=link, top=y["top"], hand=hand)

    @step("b", "k")
    def host_prove(s, b, k):
        s.role(True)
        s.block(b, "scored")
        s.need(the_host_proves_once=not any(t // s.f.K == b for t in s.proved), firm=s.x[b]["out"][k] == "firm")
        return s.host_part(k, *s.x[b]["turn"][k])

    def host_part(s, k, l, picks, o=None):
        f, x, lab = s.f, s.leaf[k], s.label(s.i, k // s.f.K)
        o, link = s.e[k] if o is None else o, s.link_share(k)
        limbs = {j: f.sample(s, f.limbs(s, x, j, c, j == l), lab, f.base + f.rule * j + f.rule - f.digits_) for j, c in picks.items()}
        parts = [x["base"][0]] + [y for j in picks for y in (x["rules"][j][0], limbs[j])]
        pub = x["base"][1], {j: x["rules"][j][1] for j in picks}, x["hr"], H("G", x["hg"]), s.path(k), [y["top"] for y in parts], x["hb"]      # the verifier forms the hashes of the base and of the picked rules, and drops these copies
        pd, values, hand = H("pd", s.statement(s.i, k, o, link, l, picks), pub[5]), cat(y["w"] for y in parts), {}
        st = f.host_public(s, k, o, link, l, picks)
        for h in s.after(s.i):
            m = f.free(s, f.hand, lab, f.base + f.rule * f.leaves + f.hand * s.after(s.i).index(h))
            ctr, t = s.tagged(h, [[(lab, y["at"], len(y["w"]), y["res"]) for y in (*parts, m)]])
            T = f.joined(t[:, :len(values)])
            A = through([f.host_weigh(f.moved(T, values * i), f.embed(i), st, pd) for i in range(f.D + 1)], f.P)
            hand[h] = (m["top"], ctr), s.finish(h, pd, A, t, cat([values, m["w"]]), len(values), (m["top"], ctr))
            s.count("host, handed", f.size((), ctr) + f.hand * (f.thin + 5.5) + 96)
        s.proved[k] = link
        s.count("host, listed", f.size(values) + 32 * (1 + len(picks)))
        return dict(host=pub, link=link, hand=hand)

    def thin(s, top, count):
        if len(top) != count:
            raise Refused("form")
        s.need(free_samples_in_range=0 <= min(top) and max(top) <= s.f.cap)

    def expected(s, j, k, o, p):
        f, lab = s.f, s.label(j, k // s.f.K)
        s.need(a_proof_in_the_form_of_its_role=(p[0] == "host") == s.hosts(j))
        if p[0] == "host":
            _, (salt, salts, hr, hg, way, tops, hb), link, ahead, (x, tag) = p
            l, picks = s.x[k // f.K]["turn"][k] if s.keeps("leaf and picks follow k") else s.x[k // f.K]["last turn"]
            pd, hr = H("pd", s.statement(j, k, o, link, l, picks), tops), list(hr)
            if [len(y) for y in (*tops, x[0], x[1])] != [f.base] + [f.rule - f.digits_, f.digits_] * len(picks) + [f.lanes, f.D - 1] or tag != s.tag(j, s.i, "proof", pd, ahead, x):
                raise Refused("form")
            for e, t in enumerate(picks):
                hr[t] = H("rule", s.sid, j, k, t, salts[t], tops[1 + 2 * e]) if s.keeps("rules under the node") else hr[t]
            hb = H("base", s.sid, j, k, salt, tops[0]) if s.keeps("the base under the node") else hb
            if not s.climbs(j, k, H("digest", hb, H("R", hr), hg), way):
                raise Refused("path")
            s.thin(ahead[0], f.hand)
            at = [0] + [f.base + f.rule * t + y for t in picks for y in (0, f.rule - f.digits_)] + [f.base + f.rule * f.leaves + f.hand * s.after(j).index(s.i)]
            n, st = sum(map(len, tops)), f.host_public(s, k, o, link, l, picks)
            keys = lambda: s.keyed(j, [[(lab, a, y) for a, y in zip(at, [*tops, ahead[0]])]], ahead[1])
            return lambda: (lambda y: s.tested(j, pd, y, n, ahead, x, lambda D: f.host_weigh(f.joined(y[:, :n]), D, st, pd)))(keys())
        _, pub, link, ahead, top, (x, tag) = p
        pd = H("pd", s.statement(j, k, o, link), [pub[y] for y in (0, 3, 4, 5)], top)
        if [len(v) for v in (pub[0], pub[3], pub[5], top, x[0], x[1])] != f.sizes(s.row) or tag != s.tag(j, s.i, "proof", pd, ahead, x) or not f.short(pub[4]):
            raise Refused("form")
        if not s.climbs(j, k, H("leaf", s.sid, j, k, pub[1], pub[0]), pub[2]):
            raise Refused("path")
        s.thin(ahead[0], f.hand)
        at, n = lambda part, h=None: s.at(j, k, part, h), sum(f.sizes(s.row)[:3])
        keys = lambda: s.keyed(j, [[(lab, at("leaf"), pub[0]), (lab, at("first"), pub[3]), (lab, at("more"), pub[5]), (lab, at("mask", s.i), ahead[0])], [(lab, at("late"), top)]], ahead[1])
        return lambda: (lambda y: s.tested(j, pd, y, n, ahead, x, lambda D: f.weighed(f.named(s.kk[j], y[:, :n], y[:, n + f.hand:], s.row), D, f.public(s, j, k, o, link, pub), pd)))(keys())

    @step("b", "k", "scores", "links", "proofs", "total?", "path?", "seeds?", "opening?")
    def answer(s, b, k, scores, links, proofs, total=None, path=None, seeds=None, opening=None):
        s.block(b, "scored", digits=True)
        f, x = s.f, s.x[b]
        if s.dg is None or k // f.K != b:
            raise Refused("form")
        s.state[b] = "answered"
        if s.corrupt:
            return True
        s.need(the_host_answers_on_its_proof=k in s.proved or not s.hosts())
        if not (set(scores) == set(s.S) and scores[s.i] == x["o"][k] and f.inside(s.ehat[k] + sum(scores.values())) and (k in s.proved or s.hosts())):
            raise Refused("scores")
        if s.sent_form() and not s.hosts():
            s.need(the_pick_of_the_leaf_at_Answer=s.pick(b, k, total, path, seeds, opening) == x["ct"][k])
        s.dead = True      # each later refusal ends the pool
        s.need(marks_and_ends_at_Answer=s.live(s.S))
        if not (set(links) == set(s.S) and all(links[s.i] == s.link_share(k)) and all(sum(links.values()) % f.P == s.ell[s.group(k)]) and set(proofs) == set(s.before()) and all(all(p[2] == links[j]) for j, p in proofs.items())):
            raise Refused("links and proofs")
        forms = {j: s.expected(j, k, scores[j], p) for j, p in proofs.items()}
        label = H("label", x["content"], s.dg, k, scores, links, x["turn"].get(k, [0])[0] if s.uses("the leaf in the label") else 0)
        s.verdicts({j: proofs[j][-1][0][2] == g() for j, g in forms.items()})
        s.dead = False
        s.net.seen.answer(s, b, k, label, s.ehat[k] + sum(scores.values()))
        s.net.soft += s.hosts() and x.get("out", {}).get(k) != "firm"
        return f.respond(s, k, x["ct"][k], label)


class Sets(Pool):
    def __init__(p, net, sid, S, B):
        super().__init__(net, sid, S, B)
        p.of = lambda k: k // p.f.K * -(-p.f.K // p.f.set) + k % p.f.K // p.f.set

    def opened(p, lam):
        ell = {}
        for k in p.E:
            ell[p.of(k)] = (ell.get(p.of(k), sum(m[p.of(k)] for m in p.m.values())) + lam[k] * sum(u[k] for u in p.u.values())) % p.f.P
        return {k: (e + p.move - sum(u[k] for u in p.u.values())) % p.f.P for k, e in p.E.items()}, ell


class Place(World):
    def __init__(n, seed=0, drop=(), form=None):
        super().__init__(seed, drop, form or Little)
        n.memory, n.counted, n.met_by, n.lost, n.soft = False, {}, {}, set(), 0

    def pool(n, sid, S, B): return n.pools.setdefault(sid, Sets(n, sid, S, B))


class Calls(Run):
    def __init__(r, net, S, B=1, bad=(), close=True, coin=None, row="base", host=None, e=0, family="ready", wait=False, **hook):
        net.ps = getattr(net, "ps", None) or [Signer(net, i, i in bad) for i in range(net.form.N)]
        r.net, r.f, r.S, r.hook, r.p, r.y, r.log, r.host, r.wide = net, net.form, list(S), hook, {i: net.ps[i] for i in S}, {}, {}, host, net.form.rows[row]["wide"]
        net.seen.run, r.pool, r.far = r, net.rng.bytes(16), [i for i in S if i != host]
        if coin is not None:
            net.pool(r.pool, r.S, B).E = {k: coin for k in range(B * r.f.K)}
        got = r.all("start")
        r.ok = r.all("listing", pool=r.pool, S=r.S, B=B, task=dict(row=row, host=host, e=e, family=family), nonces={h: got[h][0] for h in S}, ends=lambda i: {h: got[h][1][i] for h in S})
        if r.ok:
            r.sid, r.bound = r.p[S[0]].sid, {i: (copy.deepcopy(p.dirs), p.kap.copy()) for i, p in r.p.items()}
            r.xi = host is not None and r.f.xi(r.p[host])
            wait or r.on(close)

    def toss(r):
        a = r.log["listing"]
        a = r.all("toss", nodes={j: x["nodes"] for j, x in a.items()}, keys={j: x["key"] and x["key"][0] for j, x in a.items()}, cms={j: x["cm"] for j, x in a.items()},
                  hand=lambda h: {j: x["key"][1][h] for j, x in a.items() if x["key"] and h in x["key"][1]})
        return a and r.all("seeded", secrets=a)

    def on(r, close=True):
        r.ok = r.toss() and r.all("five") and (not close or r.all("ready"))
        return r.ok

    def all(r, name, who=None, **msg):
        [p.enter(r.pool) for p in r.p.values()]
        r.net.seen.run = r
        ask = lambda i: r.hook.get("to " + name, lambda r, i, m: m)(r, i, {k: v(i) if callable(v) else v for k, v in msg.items()})
        out = r.log[name] = {i: getattr(r.p[i], name)(**ask(i)) for i in (r.S if who is None else who)}
        r.hook.get(name, lambda r, out: None)(r, out)
        return None if any(v is None for i, v in out.items() if not r.p[i].corrupt) else out

    def bind(r, b, msg, eager=(), lead=()):
        f, ks = r.f, range(b * r.f.K, b * r.f.K + r.f.K)
        [p.approved.add((msg, tuple(r.S))) for p in r.p.values()]
        c = r.all("commit", b=b)
        if not c:
            return None
        y = r.y[b] = dict(msg=msg, sums={k: sum(x[1][k % f.K] for x in c.values()) % r.f.mod for k in ks}, early={}, late={}, open={})
        y["path"] = [H("sum", r.sid, b, k, y["sums"][k]) for k in ks]
        for j, x in (lead and r.all("lead", r.far, b=b, ks=list(lead)) or {}).items():
            y["early"].update({(j, k): v for k, v in x.items()})
        e = y["e"] = H("e", [x[0] for x in c.values()], y["path"])
        y["seeds"] = r.all("reveal", r.far, b=b, msg=msg, e=e)
        if not y["seeds"]:
            return None
        if r.host is not None:
            got = (r.all("picks", [r.host], b=b, msg=msg, e=e, seeds=y["seeds"], sums=y["sums"], path=y["path"]) or {}).get(r.host)
            if not got:
                return None
            y["seeds"][r.host], y["out"], eager = got["seed"], got["out"], [k for k in eager if got["out"][k] == "firm"]
            y["open"] = r.all("opens", [r.host], b=b, ks=[k for k in ks if got["out"][k] == "firm"])[r.host]
        y["x"] = {k: (y["sums"][k] - sum(f.pad(r.sid, j, b, v, k) for j, v in y["seeds"].items())) % r.f.mod for k in ks}
        y["pick"] = {k: f.steer(f.digest(msg), y["x"][k]) for k in ks} if r.host is None else got["cts"]
        out = r.all("score", r.far, b=b, **(dict(cts=y["pick"], eager=dict.fromkeys(eager)) if r.wide else
                    dict(cts={k: c for k, c in y["pick"].items() if k not in eager}, eager={k: y["sums"][k] for k in eager}, path=y["path"], seeds=y["seeds"], openings={k: y["open"].get(k) for k in eager})))
        if not out:
            return None
        y["o"] = {k: {j: x[0][k] for j, x in out.items()} | ({} if r.host is None else {r.host: got["o"][k]}) for k in ks}
        for j, x in out.items():
            [r.keep(b, j, k, v) for k, v in x[1].items()]
        return y

    def keep(r, b, j, k, v):
        r.y[b]["late"][j, k] = v
        if v.get("early"):
            r.y[b]["early"][j, k] = v["early"]

    def passing(r, b):
        ehat = r.net.pools[r.pool].opened(r.p[r.S[0]].lam)[0]
        return [k for k, o in r.y[b]["o"].items() if None not in o.values() and r.f.inside(ehat[k] + sum(o.values()))]

    def message(r, b, k, j, h):
        v = r.y[b]["late"][j, k]
        if "host" in v:
            return "host", v["host"], v["link"], *v["hand"][h]
        pub, hand = r.y[b]["early"][j, k]
        return "remote", pub, v["link"], hand[h], v["top"], v["hand"][h]

    def call(r, b, k):
        y = r.y[b]
        more = dict(total=y["sums"][k], path=y["path"], seeds=y["seeds"], opening=y["open"].get(k))
        for name, who, m in (("prove", r.far, {} if r.wide else more), ("host_prove", [r.host] * (r.host is not None), {})):
            if who and (who[0], k) not in y["late"]:
                out = r.all(name, who, b=b, k=k, **m)
                if not out or None in out.values():
                    return None
                [r.keep(b, j, k, v) for j, v in out.items()]
        return r.all("answer", b=b, k=k, scores=y["o"][k], links={j: y["late"][j, k]["link"] for j in r.S}, proofs=lambda h: {j: r.message(b, k, j, h) for j in r.p[h].before()}, **(more if r.wide else {}))

    def choice(r, b, k):
        """The first leaf whose verdict is not no, on the rules and cells that the list holds."""
        f, x, leaves = r.f, r.y[b]["x"][k], r.bound[r.host][0][k]
        for l in range(f.first_leaf(x), f.leaves):
            c = f.steer(f.digest(r.y[b]["msg"]), (x + leaves[l]["cells"] - leaves[0]["cells"]) % r.f.mod)
            if (v := f.verdict(leaves[l]["rule"], r.xi, c)) != "no":
                return c if v == "yes" else None

    def true(r, b, k, ct, v):
        total = r.net.pools[r.pool].E[k] + sum(r.f.exact(r.p[j], k, ct, *r.bound[j]) for j in r.far)
        return ct == (r.y[b]["pick"][k] if r.host is None else r.choice(b, k)) and r.f.inside(v) and r.f.near(v, total)


class Little(Small):
    """The small form with links on two attempts, six free masks, three leaves for a host, rules of four values and four bits for a verdict. A twin has the wide range, on one more value."""
    set, leaves, base, rule, digits_, thin, hand, width, mod = 2, 3, 4, 8, 4, 0, 6, 36, 2048
    start, rows, cap = dict(leaf=0, first=6, more=30, late=31, mask=0), dict(base=dict(no=1, wide=False), twin=dict(no=2, wide=True)), tiny.Q2 // 257 >> tiny.CUTS[257]
    kmul, power, digit = staticmethod(tiny.kmul), staticmethod(tiny.power), staticmethod(tiny.pack)

    def __init__(f, net):
        super().__init__(net)
        f.own, first = {}, f.s      # a play may give a cheater another secret for a later link
        f.s = lambda j: f.own.get(j, first(j))

    def late_size(f, row): return 4 + row["wide"]
    def sizes(f, row): return [6, 24, 1, 4 + row["wide"], 2, 2]
    def late(f, s, k, st): return (lambda w: dict(w, u=w["u"][:3 + s.row["wide"]]))(super().late(s, k, st))
    def embed(f, x): return int(x) * tiny.ONE % 257
    def joined(f, t): return [tiny.pack(v) for v in t.T]
    def moved(f, T, values): return [(a + f.embed(u)) % 257 for a, u in zip(T, values)]

    def free(f, s, n, label, at, off=0):
        whole = (f.dots(f.s(s.i), [(label, at, n)]) + O(np.rint(f.net.rng.normal(0, tiny.SE, n))) + off) % tiny.Q2
        top = whole % (tiny.Q2 // 257) >> tiny.CUTS[257]
        return dict(top=top, res=whole % (tiny.Q2 // 257) - tiny.centre(top, 257), w=-(whole // (tiny.Q2 // 257)) % 257, at=at)

    def early(f, s, k, matrix, **lie):
        w, z = super().early(s, k, matrix, **lie)
        return dict(w, E=s.coins(k), mu=s.mu[s.group(k)]), z

    def public(f, s, j, k, o, link, pub):
        return dict(top=8 * (s.row["wide"] and s.uses("the range from the record")), c=f.ball(s.x[k // 2]["ct"][k]), o=o, l=link[0], lam=[s.lam[t][0] for t in s.members(k)], at=s.members(k).index(k),
                    G=f.rows_of(s.matrix(j, k, pub[0], pub[3])), z=pub[4])

    def named(f, key, early, late, row): return {n: f.joined(x) for n, x in dict(kap=key, a=early[:, :3], E=early[:, 3:5], mu=early[:, 5:6], y=early[:, 6:30], t=early[:, 30:], n=late[:, :1], u=late[:, 1:]).items()}

    def weigh(f, v, x, st, pd):
        other = sum(int(y) * e for t, (y, e) in enumerate(zip(st["lam"], v["E"])) if t != st["at"])
        return super().weigh(dict(v, E=[v["E"][st["at"]]], mu=[(v["mu"][0] + other) % 257]), x, dict(st, lam=st["lam"][st["at"]]), pd)

    def weighed(f, keys, D, st, pd): return f.weigh(keys, D, st, pd)
    def xi(f, s): return s.kap.copy()
    def host_leaf(f, s): return dict(cells=O(f.net.rng.integers(0, 2048, 4)), rule=O([*f.net.rng.integers(-1, 2, 3), f.net.rng.integers(-8, 8)]) % 257)
    def first_leaf(f, x): return x[1] % 8 + 1 if x[1] % 8 < f.leaves - 1 else 0
    def phi(f, rule, xi, ct): return int(rule[3] - f.ball(ct)[0].dot(rule[:3]) - xi[0] * f.ball(ct)[0][0] ** 2) % 257
    def verdict(f, rule, xi, ct): return "yes" if f.phi(rule, xi, ct) < 16 else "no" if 256 - f.phi(rule, xi, ct) < 16 else "none"
    def outcome(f, s, leaf, ct): return (lambda x: "firm" if 2 <= x < 16 else "no" if x >= 241 else "soft")(f.phi(leaf["rule"], f.xi(s), ct))
    def limbs(f, s, x, j, ct, yes): return (lambda v: O([v % 16 >> e & 1 for e in range(4)]))((lambda p: p if yes else 256 - p)(f.phi(x["rules"][j][0]["w"], x["base"][0]["w"], ct)))

    def host_public(f, s, k, o, link, l, picks):
        return dict(o=o, l=link[0], lam=[s.lam[t][0] for t in s.members(k)], at=s.members(k).index(k) * s.uses("the share at the place of k"), picks=[(f.ball(c)[0], j == l) for j, c in picks.items()])

    def host_weigh(f, v, x, st, pd):
        m = lambda *y: functools.reduce(tiny.kmul, y)
        x2, x3 = m(x, x), m(x, x, x)
        g = [int(st["o"]) * x3 - m(v[1 + st["at"]], x2), int(st["l"]) * x3 - m((v[3] + sum(int(y) * e for y, e in zip(st["lam"], v[1:3]))) % 257, x2)]
        for e, (c, yes) in enumerate(st["picks"]):
            a, u = v[4 + 8 * e:8 + 8 * e], v[8 + 8 * e:12 + 8 * e]
            phi = a[3] - sum(int(p) * q for p, q in zip(c, a)) - int(c[0] ** 2) * v[0]
            g += [m(((phi if yes else -phi) - sum(y << i for i, y in enumerate(u))) % 257, x2) - (not yes) * x3] + [m(y, y, x) - m(y, x2) for y in u]
        return sum(tiny.kmul(p, q % 257) for p, q in zip(f.chi(pd), g)) % 257

