"""The coordinator of public_verdicts_inputs.py. A corrupt one runs the same code: it skips the tests behind keeps() and need() and goes on after a verdict in a dispute, but it still records names, marks and strikes. Plays change its requests."""
from _verdicts_judge import *


class Lead(Reader):
    def __init__(r, w, card, parties, corrupt=False, via="one"):
        super().__init__(w, card, corrupt, "coordinator")
        r.P, r.table, r.t0, r.via, r.named, r.marked, r.struck, r.shown, r.flagged = parties, wire(card["table"]), card["t0"], via, set(), set(), set(), [], set()
        r.change, r.between, r.fix, r.heard, r.layout = lambda name, i, m: m, lambda name: None, lambda a, v1: None, {}, tuple(
            x if r.keeps(rule + " from the description") or corrupt else y for rule, x, y in zip(("layout", "context"), card["layout"], ("b", b"")))

    alike = False      # a corrupt coordinator may draw equal coins for all attempts

    def ask(r, name, who, **msg):
        """One request to each party. None if one is silent, who is struck."""
        out = r.last = {}
        for i in who:
            out[i] = getattr(r.P[i], name)(**r.change(name, i, {k: v(i) if callable(v) else v for k, v in msg.items()}))
        r.between(name)
        silent = {i for i in who if out[i] is None and name not in ("end", "release")}
        r.struck |= silent if name[0] != "k" else set()
        return out if r.corrupt or not silent else None

    def keep(r, *x):
        r.need(no_message_replaces_its_record=not r.record)
        return super().keep(*x)

    def register(r, last=True, **more):
        every, run, T = range(1, r.N + 1), r.fresh(), r.T
        relay = lambda tags: lambda i: {p: tags[p][i] if tags[p] else H("junk") for p in every if p != i}
        try:
            a = r.ask("k0", every, run=run, **more)
            r.entries = list(r.ask("k1", every, ncs=[a[d]["nc"] for d in every[:T]], points=lambda i: [a[d]["points"][i] for d in every[:T]] if i > T else []).values())
            tags = r.tags = r.ask("k2", every, entries=r.entries)
            r.ncs = [a[d]["nc"] for d in every[:T]]
            r.lists = [x or [0] * WT for x in r.ask("k3", every, tags=relay(tags)).values()]
            tags = r.ask("k4", every, lists=r.lists)
            acks = r.ask("k5", every, tags=relay(tags)) if last else {}
        except (TypeError, AttributeError):      # a party was silent
            return False
        dg = r.w.dg(r.kid, r.t0, run)
        rec = r.w.rec(dg, r.entries, r.lists)
        if r.corrupt or acks and set(acks.values()) == {rec}:
            r.record, r.flagged = dict(rec=rec, run=run, entries=r.entries, lists=r.lists, t0=r.t0, dg=dg), set()
        return bool(acks) and set(acks.values()) == {rec}

    def tree(r, blocks):
        seed = r.fresh()
        r.coins = {coin_place(j, kind, k): H(seed, None if r.alike else (j, kind), k) for j in range(PER * blocks) for kind in (0, 1) for k in (1, 2, 3, 4)}
        r.leaves = [coin_leaf(n // 8, n // 4 % 2, n % 4 + 1, c) for n, c in sorted(r.coins.items())]
        return top(r.leaves)

    def batch(r, S, blocks=1):
        r.S, r.task, r.fb, r.kept, r.over = S, dict(root=r.tree(blocks), kid=r.kid, blocks=blocks, S=S), r.fresh(), {}, False
        r.root, tid, via = r.task["root"], tid_of(r.task), r.via
        a = r.ask("p1", S, via=via, task=r.task)
        if not a or None in a.values():
            return False
        r.jr, cms = {i: a[i]["jr"] for i in S}, [a[i]["cm"] for i in S]
        ops = list(r.ask("p2", S, via=via, cms=cms, fb=r.fb).values())
        r.p3 = r.ask("p3", S, via=via, ops=ops, jr=lambda i: r.jr[i])
        coin = H("coin", tid, cms, ops)
        r.blocks, r.sid = [r.w.block(r.table, H("block", coin, n)) for n in range(blocks)], H("session", tid, S, cms, coin)
        r.digests = [[cth(c) for c in x] for x in r.blocks]
        r.bid, r.wcms = bid_of(r.sid, r.digests), [[x[:L] for x in r.p3[i]["parts"]] for i in S]
        r.sums = [[sum(c) % 2**14 for c in zip(*[whole(r.p3[i]["parts"][j][L:], NW, 2**14) for i in S])] for j in range(PER * blocks)]
        r.view0 = H("view-bodies", r.bid, r.wcms, r.sums)
        return r.ask("end", S, via=via, cms=r.wcms, sums=r.sums)

    def session(r, J, mu=b"mu"):
        """It gives the sort of each attempt, or None after a verdict."""
        S, via, bid, v1 = r.S, r.via, r.bid, H("opening-view", r.view0, J, mu)
        a = r.ask("r1", S, via=via, bid=bid, mu=mu, J=J)
        if not a or None in a.values():
            return None
        r.fix(a, v1)
        ops = [[xor(x, H("view-mask", v1, i, functools.reduce(xor, [a[p]["e"][i] for p in others(S, i)]), j)) for x, j in zip(a[i]["ops"], J)] for i in S]
        shut = [i for n, i in enumerate(S) if any(H("commit-w", bid, j, i, o) != r.wcms[n][j] for j, o in zip(J, ops[n]))]
        for i in shut:
            g = (r.ask("gate", [i], via=via) or {}).get(i)
            bad = [p for p in others(S, i) if g and g[p] != H("ia-gate", v1, i, p, a[p]["e"][i])]
            r.marked |= {frozenset((i, p)) for p in bad}
            r.named |= {i} if g and not bad else set()
        if shut:
            return None
        b, v2 = r.ask("r2", S, via=via, ops=ops), H("view-openers", v1, ops)
        vs = [near(sum(whole(b[i][n], 1, CLASS["v"][0])[0] for i in S), 2**13) % P for n in range(len(J))]
        views, c = [r.view0, v1, v2, H("view-values", v2, vs)], {}
        for i in sorted(S, key=lambda i: r.P[i].corrupt):      # cheaters answer last
            c |= r.ask("r3", [i], via=via, vs=vs)
            r.heard |= {} if r.keeps("private until the verdict") else {i: dict(zip(J, c[i]))}      # a log that all read
        for n, j in enumerate(J):
            wt = opened(r.sums[j], bid, j, S, [x[n] for x in ops])
            pick, block = H("pick", mu, wt), r.blocks[j // PER]
            ctv = ct_v(block, j, challenge(pick))
            sw = r.w.switched(r.table, ctv, ct_b([block[x] for x in needs(j, 1)], vs[n]), vs[n])
            r.kept[j] = k = dict(views=views, r1=(bid, mu, J), pick=pick, v=vs[n], wt=wt, ctv=ctv, sw=sw, lockhash=lock_hash(ctv, sw), ctz=cth(ct_z(r.table, challenge(pick))),
                                 op={i: ops[m][n] for m, i in enumerate(S)}, msgs={i: [r.p3[i]["parts"][j], b[i][n], c[i][n]] for i in S})
            pl = count("lock", r.T)
            k["lock"] = [sum(x) % 2**11 for x in zip(*[whole(k["msgs"][i][2][:2 * pl], pl, 2**11) for i in S])]
            k["read"] = {i: string([(y + 64) % 2**11 >> 7 for y in k["lock"][NC * m:NC * m + NC]]) for m, i in enumerate(S)}
        return {j: "signed" if r.finish(j, r.kept[j]["read"]) else "rejected" if all(abs(cent(y, 2**11)) <= 400 for y in r.kept[j]["lock"][-EXTRA:]) else "missed" for j in J}

    def finish(r, j, strings):
        k, c, t = r.kept[j], challenge(r.kept[j]["pick"]), [(a << 13) + b for a, b in zip(r.group["t1"], r.record["t0"])]
        z = [near(sum(x) % (256 * q), 256) for x in zip(*[[a - m for a, m in zip(whole(k["msgs"][i][2][-4 * NY:], NY, 256 * q), zmask(r.bid, j, i, strings[i]))] for i in r.S])]
        return all(abs(cent(dot(a, z) - c * x - near(d * q, 2**14), q)) < 2**16 for a, x, d in zip(matrix(r.group["seed"]), t, k["wt"]))

    def statement(r, i, n):
        k, j = r.kept[r.j], r.j
        return dict(step=n, kid=r.kid, th=r.group["th"], rec=r.record["rec"], sid=r.sid, blocks=r.digests, bid=r.bid, j=j, task=r.task, fb=r.fb, jr=r.jr[i], views=k["views"], r1=k["r1"], opener=k["op"][i], pick=k["pick"], v=k["v"],
                    cands=r.cands[i], kind=r.kind, flag=r.flag[i], coins=r.sent[:n - 2], hashes=[H("sent", m) for m in k["msgs"][i]], answers=r.w.listed(r.answers[i][:n], {m: e["sig"] for (p, m), e in r.said.items() if p == i}), lockhash=k["lockhash"], ctz=k["ctz"])

    def hear(r, n, a):
        """The tests of step n. True if the dispute goes on."""
        x, k, good = r.record, r.kept[r.j], {}
        for i in [i for i in r.S if a[i]]:
            r.answers[i].append(a[i]["a"])
            if n not in (2, 3, 6):
                continue
            own = r.corrupt or r.keeps("its own copy") or "st" not in a[i]
            st, msgs = (r.statement(i, n), k["msgs"][i]) if own else (a[i]["st"], a[i]["msgs"])
            e = dict(i=i, dn=r.dn, st=st, sig=a[i].get("sig", b""), msgs=msgs, cts={p: r.blocks[r.j // PER][p] for p in needs(r.j, r.kind)}) | (dict(ctv=k["ctv"]) if r.kind else {})
            r.said[i, n], c = e, Case(r.w, r.group, r.table, r.card["re"], x["dg"], x["entries"], x["lists"], i, st, msgs, r.cts, r.dn)
            signed = r.w.valid(x["entries"][i - 1][1], e["sig"], r.w.stated(r.dn, i, st, r.layout))
            if r.card["option"] and r.keeps("tests the signature") and not signed or c.fails(n):
                r.named.add(i)
                r.shown += [(e,)] if signed else []
            else:
                good[i] = c
        if n == 3:
            for i, p in [(i, p) for i in good for p in good if i < p and good[i].third()["du"][p] != good[p].third()["du"][i]]:
                r.marked.add(frozenset((i, p)))
                r.shown.append((r.said[i, 3], r.said[p, 3]))
        if n == 6 and len(good) == len(r.S):
            r.flagged |= set(r.S)
            r.struck |= {i for i in r.S if not r.kind and leans(good[i].centred(), [good[p].centred() for p in others(r.S, i)])}
        return r.corrupt or not (r.named or r.marked)

    def settle(r, i, p):
        """Section 11: both parties of a mark are asked for their key."""
        if r.keeps("takes no opened key"):
            return
        k, x, keys = r.kept[r.j], r.record, []
        for a, b in ((i, p), (p, i)):
            key = r.P[a].open_pair(via=r.via, p=b, st=r.said[b, 3]["st"], sig=r.said[b, 3]["sig"])
            if key and (not r.keeps("an opened key meets the tags") or all(r.tags[m][n] == H("ia-echo", key, m, n, x["dg"], H("ia-commitments", r.ncs, x["entries"])) for m, n in ((a, b), (b, a)))):
                keys.append(key)
            r.w.tell(key)
        src = dict(v=(k["views"][2], r.j, cth(k["ctv"])), lock=(k["views"][3], r.j, k["lockhash"]))
        for key in keys[-1:]:
            for a, b in ((i, p), (p, i)):
                c = Case(r.w, r.group, r.table, r.card["re"], None, None, None, a, r.said[a, 3]["st"], None, None, r.dn)
                due = {n: [(dot(h, pad(key, a, b, n, src[n], c.n(n))) + m) % CLASS[n][0] for h, m in zip(c.rho(n, c.n(n)), pair_mask(key, a, b, r.dn, n))] for n in c.padded}
                r.named |= {a} if due != c.third()["du"][b] else set()

    def open(r, j, cands=None):
        r.j, r.said, r.sent, r.answers = j, {}, [], {i: [] for i in r.S}
        r.cands = {i: (cands or r.kept[j]["read"][i], [(n, symbols(r.kept[j]["read"][i])[n] ^ 1) for n in range(5)]) for i in r.S}
        a = r.ask("d1", r.S, via=r.via, bid=r.bid, j=j, view3=r.kept[j]["views"][3], cands=lambda i: r.cands[i])
        return a and r.hear(1, a)

    def dispute(r, j, kind=None, flag=None, upto=6, cands=None, opened=False):
        """True if all signers pass. A verdict ends the dispute, and shown holds the evidence."""
        if r.keeps("C0 at the coordinator") and H(r.table) != r.group["th"] or not (opened or r.open(j, cands)):
            return False
        ix = {i: r.answers[i][0][0] for i in r.S}
        r.kind = kind if kind is not None else int(DIFFERS in ix.values() or r.finish(j, {i: candidates(*r.cands[i])[ix[i]] for i in r.S}))
        r.flag = {i: int(i not in r.flagged) if flag is None else flag for i in r.S}
        st = r.statement(r.S[0], 2)
        vw = r.w.view(r.kid, r.record["rec"], st, j)
        r.dn, r.cts = r.w.dn(vw, r.root, r.kind), ciphertexts(r.w, r.table, st, r.blocks[j // PER], r.kept[j]["ctv"], r.T)[0]
        a = r.ask("d2", r.S, via=r.via, vw=vw, kind=r.kind, flag=lambda i: r.flag[i])
        for n in range(2, upto + 1):
            if n > 2:
                at = coin_place(j, r.kind, n - 2)
                r.sent.append(r.coins[at])
                a = r.ask("d%d" % n, r.S, via=r.via, cn=r.coins[at], path=way(r.leaves, at))
            if not (a and r.hear(n, a)):
                return False
        return not (r.named or r.marked or r.struck)
