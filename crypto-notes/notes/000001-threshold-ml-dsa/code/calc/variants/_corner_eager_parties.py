"""Parties on messages for proofs beside scores (proofs/glaze-samples-eager.md). The store is dealt, and the pool is ideal: it gives shares, last openings, links and one verdict.
A form supplies samples, the relation of a score and the signer. Small is for plays, and corner_eager_proofs_run.py has a form at full size."""
import itertools

import _lasting_samples_session as tiny
from _inputs_kit import *

O = lambda x: np.array([int(v) for v in x], object)
cat = lambda xs, axis=0: np.concatenate(list(xs), axis)
num = lambda *a: int.from_bytes(H(*a), "little")
res = lambda count, m, *label: O(np.frombuffer(flow(8 * count, *label), np.uint64)) % m


class Member(Party):
    seed = lam = None

    def __init__(s, net, i, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.f, s.marks, s.approved, s.sent, s.sids = i, net.form, set(), set(), {}, set()

    def uses(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def count(s, field, size): s.sent[field] = s.sent.get(field, 0) + size
    def tag(s, j, h, *x): return H("tag", s.net.pair(j, h), s.sid, j, h, x)
    def after(s, j): return [s.S[(s.S.index(j) + d) % len(s.S)] for d in range(1, s.f.T)]
    def before(s): return [j for j in s.S if s.i in s.after(j)]
    def label(s, j, b): return s.sid, j, b

    def at(s, j, k, part, h=None):
        """The first place of a part. Listed parts lie in the slice of the attempt, and handed ones behind all slices, by verifier and attempt."""
        f, k = s.f, k % s.f.K
        if h is None:
            return f.width * k * s.uses("a slice for each attempt") + f.start[part]
        return f.width * f.K + f.hand * (f.K * s.after(j).index(h) * s.uses("masks for each verifier") + k * s.uses("masks for each attempt")) + f.start[part]

    def tagged(s, h, groups):
        """groups lists chunked runs of (label, place, count, residues or None for the full margin). It gives counters and tags."""
        ctr, tags = [], []
        for g in groups:
            N = s.f.numbers(("tags", s.i, h), [x[:3] for x in g]) + s.f.dither(s.net.rng, sum(x[2] for x in g))
            zone = cat(s.f.zone(x[3] if x[3] is not None else np.full(x[2], s.f.half * s.uses("the full margin"), object)) for x in g)
            ctr.append(s.f.counters(N, zone))
            tags.append(s.f.quotient(N, ctr[-1]))
        return ctr, cat(tags, 1)

    def keyed(s, j, groups, ctr):
        d = s.f.digits(j, s.i)
        return cat((s.f.quotient(d[:, None] * s.f.centre(cat(x[2] for x in g)) - s.f.numbers(("keys", j, s.i), [(x[0], x[1], len(x[2])) for x in g]), t) for g, t in zip(groups, ctr)), 1)

    def columns(s, n, mask, *seed):
        cw = res(s.f.lanes * n, s.f.P, "columns", seed).reshape(s.f.lanes, n)
        cw[:, mask:mask + s.f.lanes] = np.eye(s.f.lanes, dtype=int)
        return cw

    def verdicts(s, ok):
        s.marks |= {j for j, x in ok.items() if not x and s.keeps("digit test")}
        s.need(digit_test=all(ok.values()))

    def clear(s, S=None):
        """Each step reads the marks. The two steps with digit tests do so under names of their own."""
        s.need(unmarked_at_other_steps=not s.marks & set(S or s.S))

    # ---- the pool
    @step("sid", "S", "B")
    def listing(s, sid, S, B):
        """The request names sid, and a party lists under each sid once. The steps up to ready come once and in order.
        A failed test at the first toss or seeded leaves the pool with no seed, and a refusal on form or state changes nothing."""
        s.need(one_List=sid not in s.sids)
        s.clear(S)
        s.sids.add(sid)
        f, s.done, s.cms = s.f, set(), None
        if s.keeps("the seed of this pool"):
            s.seed = s.lam = None
        s.sid, s.S, s.B, s.state, s.led, s.proved, s.dg, s.x = sid, S, B, {b: "listed" for b in range(B)}, {}, {}, None, {}
        s.e, s.mu = s.net.pool(sid, S, B).shares(s.i)
        s.kap, s.share = f.key(s)
        s.dirs = {k: f.direction(s) for k in range(B * f.K)}
        s.secret = s.fresh()
        out = dict(nodes=s.bind(), key=s.key_step(), cm=H("cm", sid, s.i, s.secret))
        s.entry = H(out["nodes"], out["key"][0], out["cm"])
        return out

    def bind(s):
        s.leaf = {k: (s.f.sample(s, cat([s.f.leaf(d), O([s.e[k]]), s.mu[k]]), s.label(s.i, k // s.f.K), s.at(s.i, k, "leaf")), s.fresh()) for k, d in s.dirs.items()}
        s.hashes = {k: H("leaf", s.sid, s.i, k, z, x["top"]) for k, (x, z) in s.leaf.items()}
        return [H("node", s.sid, s.i, b, [s.hashes[k] for k in range(b * s.f.K, b * s.f.K + s.f.K)]) for b in range(s.B)]

    def key_step(s):
        f, lab, hand = s.f, s.label(s.i, "key"), {}
        s.kx, s.ktags = f.sample(s, s.kap, lab, 0), {}
        for h in s.after(s.i):
            m = f.sample(s, res(f.lanes, f.P, s.fresh()), lab, len(s.kap) + f.lanes * s.after(s.i).index(h))
            ctr, t = s.tagged(h, [[(lab, 0, len(s.kap), s.kx["res"]), (lab, m["at"], f.lanes, m["res"])]])
            cw = s.columns(t.shape[1], len(s.kap), s.sid, s.i, h, s.kx["top"], m["top"], ctr)
            x = m["top"], ctr, cw.dot(cat([s.kap, m["w"]])) % f.P, H("key sums", s.sid, t.dot(cw.T) % f.P)
            s.ktags[h], hand[h] = t[:, :len(s.kap)], (x, s.tag(s.i, h, "key", s.kx["top"], x))
            s.count("key, handed", f.size(m["top"], ctr) + f.lanes * 5.5 + 96)
        s.count("key, listed", f.size(s.kx["top"]))
        return s.kx["top"], hand

    def key_of(s, j, top, x):
        f, lab = s.f, s.label(j, "key")
        k = s.keyed(j, [[(lab, 0, top), (lab, len(top) + f.lanes * s.after(j).index(s.i), x[0])]], x[1])
        cw = s.columns(k.shape[1], len(top), s.sid, j, s.i, top, x[0], x[1])
        return k[:, :len(top)], x[3] == H("key sums", s.sid, (k.dot(cw.T) - np.outer(f.digits(j, s.i), x[2])) % f.P)

    @step("nodes", "keys", "hand", "cms")
    def toss(s, nodes, keys, hand, cms):
        if set(hand) != set(s.before()):
            raise Refused("form")
        s.need(count_of_entries=set(nodes) == set(keys) == set(cms) == set(s.S), one_toss="toss" not in s.done)
        s.done.add("toss")
        s.need(own_entry=H(nodes[s.i], keys[s.i], cms[s.i]) == s.entry, tag_on_the_key=all(t == s.tag(j, s.i, "key", keys[j], x) for j, (x, t) in hand.items()), unmarked_at_Key=not s.marks & set(s.S))
        got = {j: s.key_of(j, keys[j], x) for j, (x, _) in hand.items()}
        s.verdicts({j: ok or not s.keeps("column test of the key") for j, (_, ok) in got.items()})
        s.nodes, s.keys, s.kk, s.cms = nodes, keys, {j: k for j, (k, _) in got.items()}, cms
        return s.secret

    @step("secrets")
    def seeded(s, secrets):
        if s.cms is None or "seeded" in s.done:
            raise Refused("state")
        s.done.add("seeded")
        s.clear()
        s.need(count_of_secrets=set(secrets) == set(s.S), own_secret=secrets.get(s.i) == s.secret, commitments=lambda: all(s.cms[j] == H("cm", s.sid, j, x) for j, x in secrets.items()))
        s.seed = H("seed", s.sid, s.nodes, s.keys, s.cms, secrets)
        s.lam = {k: res(s.f.link, s.f.P, "lambda", s.seed, k) for k in s.dirs}
        return True

    @step()
    def ready(s):
        if s.dg is not None:
            raise Refused("state")
        s.clear()
        s.need(the_seed_of_this_pool=s.seed is not None)
        s.dg, s.ehat, s.ell = s.net.pools[s.sid].close(s.seed, s.lam)
        return True

    # ---- a block
    def block(s, b, *states, rule="state"):
        if s.state.get(b) not in states and (rule == "state" or s.keeps(rule)):
            raise Refused(rule)

    @step("b")
    def commit(s, b):
        """All later steps on a block need this one, so they have the seed too."""
        s.block(b, "listed")
        s.clear()
        s.need(the_seed_of_this_pool=s.seed is not None)
        s.state[b], seed = "committed", s.fresh()
        s.x[b] = x = dict(seed=seed, y={k: s.f.nonce(s, k) for k in range(b * s.f.K, b * s.f.K + s.f.K)})
        return H("pad", s.sid, s.i, b, seed), [(c + s.f.pad(s.sid, s.i, b, seed, k)) % 2048 for k, (_, c) in x["y"].items()]

    @step("b", "ks")
    def lead(s, b, ks):
        s.block(b, "committed", "bound", "scored")
        s.clear()
        s.need(one_lead=not set(ks) & set(s.led) and all(k // s.f.K == b for k in ks))
        s.bytes = s.fresh()
        return {k: s.early(k) for k in ks}

    def draws(s, k, *more): return np.random.default_rng(list(H("trial", s.bytes, s.sid, s.i, k // s.f.K, k if s.uses("the stream names the attempt") else 0, more)))
    def matrix(s, j, k, leaf, first): return H("G", s.seed, j, k, leaf, first if s.uses("masks in the matrix") else 0)

    def early(s, k, **lie):
        f, b, kept = s.f, k // s.f.K, {}
        lab, (x, salt) = s.label(s.i, b), s.leaf[k]

        def matrix(values):
            kept.update(f.sample(s, values, lab, s.at(s.i, k, "first")))
            return s.matrix(s.i, k, x["top"], kept["top"])
        w, z = f.early(s, k, matrix, **lie)
        more = f.sample(s, cat(w[n] for n in f.more), lab, s.at(s.i, k, "more"))
        pub, hand, tags = (x["top"], salt, [s.hashes[t] for t in range(b * f.K, b * f.K + f.K) if t != k], kept["top"], z, more["top"]), {}, {}
        for h in s.after(s.i):
            m = f.sample(s, res(f.lanes, f.P, s.fresh()), lab, s.at(s.i, k, "mask", h))
            ctr, t = s.tagged(h, [[(lab, y["at"], len(y["w"]), y["res"]) for y in (x, kept, more, m)], [(lab, s.at(s.i, k, "late"), f.late_size, None), (lab, s.at(s.i, k, "chosen", h), f.chosen, None)]])
            hand[h], tags[h] = (m["top"], ctr), (t, m["w"])
            s.count("handed ahead", f.size(m["top"], ctr))
        s.led[k] = dict(w=w, pub=pub, hand=hand, tags=tags, values=cat([x["w"], kept["w"], more["w"]]))
        s.count("listed ahead", f.size(cat([x["top"], kept["top"], more["top"]])) + f.zed + 32)
        return pub, hand

    @step("b", "msg", "e")
    def reveal(s, b, msg, e):
        s.block(b, "committed")
        s.clear()
        s.need(approval=(msg, tuple(s.S)) in s.approved)
        s.state[b] = "bound"
        s.x[b].update(e=e, mu=s.f.digest(msg), content=H("content", s.sid, s.seed, b, s.S, msg, e))
        return s.x[b]["seed"]

    def pick(s, b, k, total, path, seeds):
        s.need(bound_digest=path[k % s.f.K] == H("sum", s.sid, b, k, total) and s.x[b]["e"] == H("e", [H("pad", s.sid, j, b, seeds[j]) for j in s.S], path), own_seed=seeds[s.i] == s.x[b]["seed"])
        return s.f.steer(s.x[b]["mu"], (total - sum(s.f.pad(s.sid, j, b, seeds[j], k) for j in s.S)) % 2048)

    @step("b", "cts", "eager", "path?", "seeds?")
    def score(s, b, cts, eager, path=None, seeds=None):
        s.block(b, "bound")
        s.clear()
        s.state[b], x, s.bytes = "spent", s.x[b], s.fresh()
        formed = {} if s.net.sent else {k: s.pick(b, k, total, path, seeds) for k, total in eager.items()}
        x["ct"] = {k: (formed[k] if k in formed and (s.keeps("the pick at Score") or k not in cts) else cts[k]) for k in x["y"]}
        x["o"] = {k: (s.e[k] + s.f.score(s, k, c)) % s.f.P if c and s.f.fit(c) else None for k, c in x["ct"].items()}
        x["o"].update(getattr(s, "claim", {}))
        out = {k: s.late(k) for k in eager if x["o"][k] is not None}
        s.state[b] = "scored"
        return x["o"], out

    @step("b", "k", "total?", "path?", "seeds?")
    def prove(s, b, k, total=None, path=None, seeds=None):
        s.block(b, "scored")
        s.clear()
        s.state[b], s.bytes = "spent", s.fresh()
        if s.x[b]["o"].get(k) is None:
            raise Refused("form")
        if not s.net.sent:
            s.need(the_pick_at_Prove=s.pick(b, k, total, path, seeds) == s.x[b]["ct"][k])
        out = s.late(k)
        s.state[b], s.x[b]["last"] = "scored", k
        return out

    def statement(s, j, k, o, link): return H("statement", s.x[k // s.f.K]["content"], j, k, s.x[k // s.f.K]["ct"][k], o, link)

    def digest(s, st, pub, top):
        return H("pd", st if s.uses("statement in the weights") else 0, pub if s.uses("early part in the weights") else pub[0], top if s.uses("late samples in the weights") else 0)

    def late(s, k, fresh=None, noise=0, extra=False, **lie):
        s.need(one_proof=k not in s.proved)
        f, b = s.f, k // s.f.K
        first, lab, o = None if k in s.led else s.early(k), s.label(s.i, b), s.x[b]["o"][k]
        e, link = s.led[k], (s.mu[k] + s.lam[k] * s.e[k]) % f.P
        st = f.public(s, s.i, k, o, link, e["pub"])
        w = dict(e["w"], **(fresh or f.late(s, k, st, **lie)))
        s.need(witness=f.meets(w, st))
        y = f.sample(s, cat(w[n] for n in f.later), lab, s.at(s.i, k, "late"), noise)
        pd, hand = s.digest(s.statement(s.i, k, o, link), e["pub"], y["top"]), {}
        for h in s.after(s.i):
            t, mask = e["tags"][h]
            n, chosen = len(e["values"]), t.shape[1] - f.chosen
            A = f.coefficients(w, f.named(s.ktags[h], t[:, :n], t[:, n + f.lanes:chosen]), st, pd)
            M, m = f.lifted(t[:, chosen:]), [0] * (f.D - 1)
            for d in range(f.D - 1, 0, -1):
                m[d - 1] = (A[d] - (M[d] if d < f.D - 1 else 0)) % f.P
            c = f.sample(s, cat(m), lab, s.at(s.i, k, "chosen", h))
            cw = s.columns(t.shape[1], n, pd, s.i, h, e["hand"][h], c["top"] if s.uses("chosen samples in the column weights") else 0)
            x = c["top"], cw.dot(cat([e["values"], mask, y["w"], c["w"]])) % f.P, H("sums", pd, t.dot(cw.T) % f.P if s.uses("column test") else 0, (A[0] - M[0]) % f.P), A[f.D] if extra else None
            hand[h] = x, s.tag(s.i, h, "proof", pd, e["pub"] if s.uses("early fields in the tag") else 0, e["hand"][h] if s.uses("early fields in the tag") else 0, x)
            s.count("handed after", f.size(c["top"]) + f.lanes * 5.5 + 96)
            e.setdefault("kept", {})[h] = c["w"], pd, cw, (A[0] - M[0]) % f.P
        s.proved[k], e["late"] = link, y["w"]
        s.count("listed after", f.size(y["top"]) + 24)
        return dict(early=first, link=link, top=y["top"], hand=hand)

    def expected(s, j, k, o, p):
        """Tests that read no digit. It gives the function that forms the hash of the sums from the own keys."""
        f, b, ((pub, ahead), link, top, (x, tag)) = s.f, k // s.f.K, p[:4]
        lab, pd, hashes = s.label(j, b), s.digest(s.statement(j, k, o, link), pub, top), list(pub[2])
        hashes.insert(k % f.K, H("leaf", s.sid, j, k, pub[1], pub[0]))
        s.need(tag_on_the_proof=tag == s.tag(j, s.i, "proof", pd, pub if s.uses("early fields in the tag") else 0, ahead if s.uses("early fields in the tag") else 0, x),
               counts=[len(v) for v in (pub[0], pub[3], pub[5], ahead[0], top, x[0], x[1])] == f.sizes and x[3] is None, path=H("node", s.sid, j, b, hashes) == s.nodes[j][b], length_of_z=f.short(pub[4]))
        kk = s.kk[j] if s.keeps("the key from the list") or len(p) < 5 else s.key_of(j, *p[4])[0]

        def form():
            at, d = lambda part, h=None: s.at(j, k, part, h), f.digits(j, s.i)
            keys = s.keyed(j, [[(lab, at("leaf"), pub[0]), (lab, at("first"), pub[3]), (lab, at("more"), pub[5]), (lab, at("mask", s.i), ahead[0])], [(lab, at("late"), top), (lab, at("chosen", s.i), x[0])]], ahead[1])
            n, chosen = sum(f.sizes[:3]), keys.shape[1] - f.chosen
            cw = s.columns(keys.shape[1], n, pd, j, s.i, ahead, x[0] if s.uses("chosen samples in the column weights") else 0)
            last = f.value(f.named(kk, keys[:, :n], keys[:, n + f.lanes:chosen]), f.public(s, j, k, o, link, pub), pd, d, f.lifted(keys[:, chosen:]), x[3])
            return H("sums", pd, (keys.dot(cw.T) - np.outer(d, x[1])) % f.P if s.uses("column test") else 0, last)
        return form

    @step("b", "k", "scores", "links", "proofs", "total?", "path?", "seeds?")
    def answer(s, b, k, scores, links, proofs, total=None, path=None, seeds=None):
        s.block(b, "scored", rule="one answer")
        s.need(the_attempt_lies_in_the_block=k // s.f.K == b)
        s.state[b], f, b = "answered", s.f, k // s.f.K
        x = s.x[b]
        ehat, ell = (s.ehat, s.ell) if s.dg else s.net.pools[s.sid].opened(s.lam)
        g = k if s.keeps("the link set follows k") else x.get("last", k)
        s.need(ready=s.dg is not None, unmarked=not s.marks & set(s.S), proved_first=k in s.proved, count_of_scores=set(scores) == set(s.S), count_of_links=set(links) == set(s.S),
               own_score=scores[s.i] == x["o"][k], own_link=g not in s.proved or all(links[s.i] == s.proved[g]), window=f.inside(ehat[k] + sum(scores.values())), sum_of_links=all(sum(links.values()) % f.P == ell[g]), proofs=set(proofs) == set(s.before()),
               link_of_the_list=all(all(p[1] == links[j]) for j, p in proofs.items()))
        if s.net.sent:
            s.need(the_pick_at_Answer=s.pick(b, k, total, path, seeds) == x["ct"][k])
        forms = {j: s.expected(j, k, scores[j], p) for j, p in proofs.items()}
        label = H("label", x["content"], s.dg, k, scores if s.uses("scores in the label") else 0, links)
        if not s.keeps("the test before the answer") and not s.corrupt:
            return "locked", H("lock", [g() for g in forms.values()]), b"closed"
        s.verdicts({j: proofs[j][3][0][2] == g() for j, g in forms.items()})
        if not s.corrupt:
            s.net.seen.answer(s, b, k, label, ehat[k] + sum(scores.values()))
        return f.respond(s, k, x["ct"][k], label)


class Pool:
    """The ideal pool. A coin is E, each party holds a share of u and of the masks, and E - u opens. A cheater can move this opening, and then the pool never closes."""

    def __init__(p, net, sid, S, B):
        f, n = net.form, B * net.form.K
        p.f, p.E, p.move = f, {k: f.coin(net.rng) for k in range(n)}, 0
        p.u, p.m = {i: res(n, f.P, "u", sid, i, net.rng.bytes(16)) for i in S}, {i: res(n * f.link, f.P, "mu", sid, i, net.rng.bytes(16)).reshape(n, -1) for i in S}

    def shares(p, i): return p.u[i].copy(), p.m[i].copy()
    def opened(p, lam): return {k: (e + p.move - sum(u[k] for u in p.u.values())) % p.f.P for k, e in p.E.items()}, {k: sum(p.m[i][k] + lam[k] * p.u[i][k] for i in p.u) % p.f.P for k in p.E}

    def close(p, seed, lam):
        if p.move:
            raise Refused("the check of the pool")
        return (H("dg", seed), *p.opened(lam))


class World(Net):
    def __init__(n, seed=0, drop=(), form=None):
        super().__init__(seed, drop)
        n.root, n.pools, n.sent = n.rng.bytes(32), {}, False      # sent: the form on rows with a wide slack
        n.form = (form or Small)(n)
        n.seen = Seen(n)

    def pair(n, i, j): return H("pair", n.root, min(i, j), max(i, j))
    def pool(n, sid, S, B): return n.pools.setdefault(sid, Pool(n, sid, S, B))


class Seen:
    """The observer. A release is an answer of all honest members under one label. It is false off the pick, off the window, or off the sum that the values bound before the toss give."""

    def __init__(o, net): o.net, o.by, o.count, o.false, o.run = net, {}, {}, 0, None

    def answer(o, s, b, k, label, v):
        o.count[s.sid, s.i, b] = o.count.get((s.sid, s.i, b), 0) + 1
        o.by.setdefault(label, {})[s.i] = v
        if set(o.by[label]) == {i for i in s.S if not o.run.p[i].corrupt}:
            o.false += not all(o.run.true(b, k, s.x[b]["ct"][k], v) for v in o.by[label].values())


class Run:
    """A coordinator. hook[name](run, replies) changes replies of cheaters, and hook["to " + name](run, party, request) changes a request."""

    def __init__(r, net, S, B=1, bad=(), close=True, coin=None, **hook):
        net.ps = getattr(net, "ps", None) or [Member(net, i, i in bad) for i in range(net.form.N)]
        r.net, r.f, r.S, r.hook, r.p, r.y, r.log = net, net.form, list(S), hook, {i: net.ps[i] for i in S}, {}, {}
        net.seen.run, r.sid = r, net.rng.bytes(16)
        if coin is not None:
            net.pool(r.sid, r.S, B).E = {k: coin for k in range(B * r.f.K)}
        r.start(B, close)

    def start(r, B, close=True):
        """List, Toss, the seed and, if close, the act ready."""
        a = r.all("listing", sid=r.sid, S=r.S, B=B)
        r.bound = {i: (dict(p.dirs), p.kap.copy()) for i, p in r.p.items()}
        a = a and r.all("toss", nodes={j: x["nodes"] for j, x in a.items()}, keys={j: x["key"][0] for j, x in a.items()}, cms={j: x["cm"] for j, x in a.items()},
                        hand=lambda h: {j: x["key"][1][h] for j, x in a.items() if h in x["key"][1]})
        r.ok = a and r.all("seeded", secrets=a) and (not close or r.all("ready"))
        return r.ok

    def all(r, name, **msg):
        ask = lambda i: r.hook.get("to " + name, lambda r, i, m: m)(r, i, {k: v(i) if callable(v) else v for k, v in msg.items()})
        out = r.log[name] = {i: getattr(p, name)(**ask(i)) for i, p in r.p.items()}
        r.hook.get(name, lambda r, out: None)(r, out)
        return None if any(v is None for i, v in out.items() if not r.p[i].corrupt) else out

    def bind(r, b, msg, eager=(), lead=(), approve=True):
        """Commit, Lead, Reveal and Score."""
        f, ks = r.f, range(b * r.f.K, b * r.f.K + r.f.K)
        [p.approved.add((msg, tuple(r.S))) for p in r.p.values() if approve or p.corrupt]
        c = r.all("commit", b=b)
        if not c:
            return None
        y = r.y[b] = dict(msg=msg, sums={k: sum(x[1][k % f.K] for x in c.values()) % 2048 for k in ks}, early={}, late={})
        y["path"] = [H("sum", r.sid, b, k, y["sums"][k]) for k in ks]
        for j, x in (lead and r.all("lead", b=b, ks=list(lead)) or {}).items():
            y["early"].update({(j, k): v for k, v in x.items()})
        y["seeds"] = r.all("reveal", b=b, msg=msg, e=H("e", [x[0] for x in c.values()], y["path"]))
        if not y["seeds"]:
            return None
        y["pick"] = {k: f.steer(f.digest(msg), (y["sums"][k] - sum(f.pad(r.sid, j, b, v, k) for j, v in y["seeds"].items())) % 2048) for k in ks}
        out = r.all("score", b=b, **(dict(cts=y["pick"], eager=dict.fromkeys(eager)) if r.net.sent else
                    dict(cts={k: c for k, c in y["pick"].items() if k not in eager}, eager={k: y["sums"][k] for k in eager}, path=y["path"], seeds=y["seeds"])))
        if not out:
            return None
        y["o"] = {k: {j: x[0][k] for j, x in out.items()} for k in ks}
        for j, x in out.items():
            [r.keep(b, j, k, v) for k, v in x[1].items()]
        return y

    def keep(r, b, j, k, v):
        r.y[b]["late"][j, k] = v
        if v["early"]:
            r.y[b]["early"][j, k] = v["early"]

    def passing(r, b):
        ehat = r.net.pools[r.sid].opened(r.p[r.S[0]].lam)[0]
        return [k for k, o in r.y[b]["o"].items() if None not in o.values() and r.f.inside(ehat[k] + sum(o.values()))]

    def message(r, b, k, j, h):
        (pub, hand), v = r.y[b]["early"][j, k], r.y[b]["late"][j, k]
        return (pub, hand[h]), v["link"], v["top"], v["hand"][h]

    def call(r, b, k):
        """Prove, if the attempt has no proof yet, and Answer."""
        y = r.y[b]
        opening = dict(total=y["sums"][k], path=y["path"], seeds=y["seeds"])
        if (r.S[0], k) not in y["late"]:
            out = r.all("prove", b=b, k=k, **({} if r.net.sent else opening))
            if not out:
                return None
            [r.keep(b, j, k, v) for j, v in out.items()]
        return r.all("answer", b=b, k=k, scores=y["o"][k], links={j: y["late"][j, k]["link"] for j in r.S}, proofs=lambda h: {j: r.message(b, k, j, h) for j in r.p[h].before()},
                     **(opening if r.net.sent else {}))

    def true(r, b, k, ct, v):
        total = r.net.pools[r.sid].E[k] + sum(r.f.exact(r.p[j], k, ct, *r.bound[j]) for j in r.S)
        return ct == r.y[b]["pick"][k] and r.f.inside(v) and r.f.near(v, total)


class Small:
    """Values modulo 257, a field of degree 2, constraints of degree 3, and 8 columns with digits of 4 bits. A score is kappa n, for n = <c, a> + 9 kappa at one challenge in 1,024, and -3 <= n <= 4, or 12 on a wide row.
    The entry a_0 has no range but the test of shortness, on 24 rows."""
    P, T, N, K, D, lanes, link, rows, zed, half = 257, 3, 5, 2, 3, 2, 1, 24, 0, 2 ** (tiny.CUTS[257] - 1)
    more, later, chosen, late_size, sizes = ["t"], ["n", "u"], 4, 5, [5, 24, 1, 2, 5, 4, 2]
    start, width, hand, LEVEL, WINDOW = dict(leaf=0, first=5, more=29, late=30, mask=0, chosen=2), 35, 6, 40, 40

    def __init__(f, net):
        f.net, g = net, lambda *a: np.random.default_rng(list(H(net.root, *a)))
        f.s = functools.cache(lambda j: O(np.rint(g("s", j).normal(0, 3, 16))))
        f.digits = functools.cache(lambda j, h: O(g("digit", j, h).integers(-8, 8, 8)))
        f.long = functools.cache(lambda kind, j, h: [O(np.rint(g("tag", j, h, c).normal(0, 300, 16))) for c in range(8)] if kind == "tags" else [d * f.s(j) - m for d, m in zip(f.digits(j, h), f.long("tags", j, h))])
        f.turn = functools.cache(lambda label, i: np.array([tiny.apply([tiny.cut(tiny.res(16, tiny.Q2, "a", label, i))], O(np.arange(16) == t), 0, 8) for t in range(16)], object))

    def dots(f, x, parts): return cat((cat((x.dot(f.turn(lab, i)) for i in range(at // 8, -(-(at + n) // 8))), -1)[..., at % 8:at % 8 + n] for lab, at, n in parts), -1) % tiny.Q2
    def numbers(f, which, parts): return f.dots(np.array(f.long(*which), object), parts)
    def dither(f, rng, n): return np.rint(rng.normal(0, tiny.SP, (8, n))).astype(int).astype(object)
    def zone(f, rs): return tiny.WIN + 8 * abs(rs)
    def counters(f, N, zone): return [tiny.count(x, zone, tiny.Q2 // 257) for x in N]
    def quotient(f, N, ctr): return np.array([(x + tiny.spread(t, len(x), 257)) % tiny.Q2 // (tiny.Q2 // 257) for x, t in zip(N, ctr)], object)
    def centre(f, top): return tiny.centre(top, 257)
    def size(f, top, ctr=()): return 0

    def sample(f, s, w, label, at, off=0):
        e = O(np.rint(f.net.rng.normal(0, tiny.SE, len(w)))) + off
        full = (f.dots(f.s(s.i), [(label, at, len(w))]) + tiny.Q2 // 257 * (w % 257) + e) % tiny.Q2
        top = full >> tiny.CUTS[257]
        return dict(top=top, res=full - tiny.centre(top, 257), w=w % 257, at=at, full=full)

    def key(f, s): return O([num(f.net.root, "kappa", s.i) % 2]), None
    def direction(f, s): return O(f.net.rng.integers(-1, 2, 3))
    def leaf(f, d): return d
    def coin(f, rng): return int(rng.integers(0, 257))
    def nonce(f, s, k): return None, O(f.net.rng.integers(0, 2048, 4))
    def pad(f, *label): return res(4, 2048, "pad", label)
    def digest(f, msg): return H("mu", msg)
    def steer(f, mu, x): return H("pick", mu, x)
    def fit(f, ct): return True
    def ball(f, ct): return res(3, 3, "c", ct) - 1, 9 * (num("rare", ct) % 1024 == 0)
    def exact(f, s, k, ct, dirs, kap): return int(kap[0] * (f.ball(ct)[0].dot(dirs[k]) + f.ball(ct)[1] * kap[0])) if abs(dirs[k][0]) <= 114 else 10 ** 6
    def score(f, s, k, ct): return f.exact(s, k, ct, s.dirs, s.kap) if abs(s.dirs[k][0]) <= 114 else int(s.kap[0] * f.ball(ct)[0].dot(s.dirs[k]))
    def inside(f, v): return (v - f.LEVEL) % 257 < f.WINDOW
    def near(f, v, total): return (v - total) % 257 == 0 and abs(total) < 10 ** 5
    def respond(f, s, k, ct, label): return H("response", s.i, label)
    def rows_of(f, seed): return res(72, 2, seed).reshape(24, 3)
    def short(f, z): return len(z) == 24 and max(abs(z)) <= 57

    def early(f, s, k, matrix, after=False):
        a = s.dirs[k]
        for trial in itertools.count():
            y = O(s.draws(k, trial).integers(-60, 61, 24))
            if after:
                y = -f.rows_of(matrix(y)).dot(a)
            z = (y + f.rows_of(matrix(y)).dot(a) + 128) % 257 - 128
            if f.short(z) or s.corrupt and abs(a[0]) > 1:
                return dict(a=a % 257, E=O([s.e[k]]), mu=s.mu[k], y=y % 257, t=O([a[1] * a[2] % 257]), kap=s.kap), z

    def public(f, s, j, k, o, link, pub): return dict(top=8 * (f.net.sent and s.uses("the wide slack")), c=f.ball(s.x[k // 2]["ct"][k]), o=o, l=link[0], lam=s.lam[k][0], G=f.rows_of(s.matrix(j, k, pub[0], pub[3])), z=pub[4])

    def late(f, s, k, st):
        n = int(st["c"][0].dot(s.dirs[k]) + st["c"][1] * s.kap[0])
        return dict(n=O([n % 257]), u=O([n + 3 & 1, n + 3 >> 1 & 1, *((n + 3 >> 2 & 1, n + 3 >> 3) if st["top"] else (n + 3 >> 2, 0))]) % 257)

    def meets(f, w, st): return all(x in (0, 1) for x in w["u"])
    def named(f, key, early, late): return {n: [tiny.pack(v) for v in x.T] for n, x in dict(kap=key, a=early[:, :3], E=early[:, 3:4], mu=early[:, 4:5], y=early[:, 5:29], t=early[:, 29:], n=late[:, :1], u=late[:, 1:]).items()}
    def lifted(f, t): return [tiny.lift([tiny.pack(t[:, 2 * e + i]) for i in range(2)]) for e in range(2)]

    def weigh(f, v, x, st, pd):
        """The weighted sum of all constraints, made homogeneous of degree 3 in x."""
        m = lambda *y: functools.reduce(tiny.kmul, y)
        x2, x3, a, (kap,), (n,), (c, big) = m(x, x), m(x, x, x), v["a"], v["kap"], v["n"], st["c"]
        g = [m(y, y, y) - m(y, x2) for y in a[1:]] + [m(y, y, x) - m(y, x2) for y in [kap, *v["u"]]] + [m(v["t"][0], x2) - m(a[1], a[2], x), m(n - sum(int(p) * q for p, q in zip(c, a)) - big * kap, x2),
             m(n - sum(i * u for i, u in zip((1, 2, 4, st["top"]), v["u"])), x2) + 3 * x3, int(st["o"]) * x3 - m(v["E"][0], x2) - m(kap, n, x), int(st["l"]) * x3 - m(v["mu"][0] + int(st["lam"]) * v["E"][0], x2)]
        g += [int(z) * x3 - m((y + sum(int(p) * q for p, q in zip(row, a))) % 257, x2) for z, y, row in zip(st["z"], v["y"], st["G"])]
        return sum(tiny.kmul(p, q % 257) for p, q in zip(f.chi(pd), g)) % 257

    def chi(f, pd): return res(72, 257, "chi", pd).reshape(36, 2)

    def coefficients(f, w, tags, st, pd):
        pts = [f.weigh({n: [(t + int(u) * i * tiny.ONE) % 257 for t, u in zip(tags[n], w[n])] for n in tags}, i * tiny.ONE, st, pd) for i in range(4)]
        d = [pts[0], pts[1] - pts[0], pts[2] - 2 * pts[1] + pts[0], pts[3] - 3 * pts[2] + 3 * pts[1] - pts[0]]
        i2, i3, i6 = (pow(t, -1, 257) for t in (2, 3, 6))
        return [d[0] % 257, (d[1] - d[2] * i2 + d[3] * i3) % 257, (d[2] - d[3]) * i2 % 257, d[3] * i6 % 257]

    def value(f, keys, st, pd, digits, masks, extra):
        d = tiny.pack(digits)
        return (f.weigh(keys, d, st, pd) - masks[0] - tiny.kmul(masks[1], d) - (0 if extra is None else tiny.kmul(extra, tiny.power(d, 3)))) % 257
