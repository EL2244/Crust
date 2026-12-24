"""The network, leaders and judges of lasting_votes_inputs.py. The network carries each message and may drop, repeat or change it."""
from _lasting_votes_loot import *


class Halt(Exception):
    """A step that the play needs was refused."""


def must(x):
    if x is None or x is False:
        raise Halt
    return x


class Node(Validator):
    @step("view", "parent", "body", "shows", "skips")
    def propose(s, view, parent, body, shows, skips):
        """An honest leader forms start and list, and records what passes its own test."""
        d, up = s.d, s.blocks.get(parent[1])
        before, st = (s.ancestors(up) + [up] if up else []), s.start(view[1], s.chain(view[0]))
        at_ = lambda x: next(((g, x - B["name"]["first"]) for g, B in reversed(s.batches.items()) if s.has((g, x - B["name"]["first"])) and (B["name"]["term"], B["name"]["lane"]) == (view[0], view[1] % d.D)), None)
        atts, done, records = st is not None and [at_(st + k) for k in range(d.K)], {r["view"] for b in before for r in b["records"]}, []
        for r in [shows[b["view"]] for b in before if b["list"] and b["view"] not in done and b["view"] in shows] + skips:
            try:
                s.keeps("leader tests records") and s.record(r, view[0], before, d.f * s.keeps("T hashes at the leader"))
                records.append(r)
            except Refused:
                records += [dict(kind="none", view=r["view"])] if r["kind"] == "accept" else []
        free = not any(a in s.marks for a in atts or ())
        s.need(marked_leader_is_silent=free)
        L = dict(lane=view[1] % d.D, places=list(range(st, st + d.K)), atts=atts) if atts and None not in atts and free else None
        return dict(term=view[0], view=view[1], parent=parent, height=up["height"] + 1 if up else 1, body=body, start=st or 0, fix=len(s.final), list=L, records=records)


class World(Net, Loot):
    def uses(W, rule): W.met.add(rule); return rule not in W.drop
    def next_nonce(W): return int(W.pool.pop())

    def open(W, C=(4,), forged=False, count=9, **profile):
        W.d = d = Profile(**profile)
        W.pool, W.C, W.H, W.forged, W.F = list(W.rng.permutation(60)), tuple(C), tuple(i for i in d.all if i not in C), forged, Dealer(W, d)
        shares = W.F.packed(S1 % Q)
        W.p = {i: Node(W, d, i, shares[i], i in C) for i in d.all}
        W.ids, W.links, W.dealer = {i: p.id[1] for i, p in W.p.items()}, {i: p.link[1] for i, p in W.p.items()}, W.F.link[1]
        W.locks, W.hashes, W.posts, W.answers, W.used, W.voted, W.bare, W.known_y, W.shows, W.stock, W.dealt = [], {}, {}, [], [], [], {}, {}, {}, {}, set()
        W.r, W.msgs, W.sent, W.term, W.u, W.tip, W.results = None, {}, {}, 1, 0, (0, H("origin", 1)), []
        W.reset()
        [must(W.p[i].begin()) for i in W.H]
        for lane in range(d.D) if count else ():
            W.stock[lane] = W.deal(lane, 0, count)
        return W

    def epoch(W): W.term += 1; W.u, W.tip, W.shows = 0, (0, H("origin", W.term)), {}

    def deal(W, lane, first, count, form=FORM, F=None, to=None, hashes=True, lie=None, fake=None):
        """A batch, its hashes, and the posts for each attempt. lie(a, g, post) may change the post of a speaker, and fake(a, j, i) gives the hashes of a cheater j for i."""
        dg, msgs = (F or W.F).batch(dict(term=W.term, form=form, lane=lane, first=first, count=count))
        W.F.truth.update((F or W.F).truth)
        W.msgs[dg] = msgs
        [must(W.p[i].take_batch(**msgs[i])) for i in to or W.d.all]
        for a in [(dg, k) for k in range(count)]:      # the network asks for posts on a batch of any form
            for j in to or W.d.all:
                h = lambda i: W.p[j].send("hashes", a, fake(a, j, i)) if fake and j in W.C else W.p[j].post(a=a)
                if own := h(j):
                    W.hashes[a, j] = own["body"]
                    [W.p[i].keep(a=a, **h(i)) for i in (W.d.all if hashes is True else hashes)]
            W.garble(a, lie)
        return dg

    def garble(W, a, lie=None):
        posts = {g: W.p[g].speak(a=a) for g in W.d.speakers(a)}
        if None in posts.values():
            return
        W.posts[a] = posts
        sent = {g: lie(a, g, x) if lie else x for g, x in posts.items()}
        sums = all(sent.values()) and W.p[W.d.adder(a)].add(a=a, posts={g: x.get("adder", x) for g, x in sent.items()})
        sums = lie(a, 0, sums) if lie and sums else sums
        W.sent[a] = sent
        for r in W.p.values():
            [r.store_table(a=a, g=g, table=x["table"], path=x["path"], sig=x["sig"]) for g, x in sent.items() if x]
            sums and r.store_sums(a=a, **sums)

    def lock_view(W, u, F=None):
        if u not in W.dealt:
            W.dealt.add(u)
            [must(W.p[i].take_locks(**m)) for i, m in (F or W.F).locks(u).items()]

    def block(W, n, start=None, atts=None, records=(), body=b"", parent=None, lane=None, places=None):
        """A block as a corrupt leader writes it. atts is a list of attempts, a batch that is read from start on, or None."""
        d, parent = W.d, parent or W.tip
        up, lane = W.p[W.C[0]].blocks.get(parent[1]), n % d.D if lane is None else lane
        atts = [(atts, start + k) for k in range(d.K)] if isinstance(atts, bytes) else atts
        L = atts and dict(lane=lane, places=places or list(range(start, start + d.K)), atts=atts)
        return dict(term=W.term, view=n, parent=parent, height=up["height"] + 1 if up else 1, body=body, start=start or 0, fix=0, list=L, records=list(records))

    def first_votes(W, b, who, n=None, parent=None):
        u, out = (W.term, n or b["view"]), {}
        W.lock_view(u)
        for i in who:
            v = W.p[i].notarize(block=b, view=u, **(dict(parent=parent) if parent else {}))
            if v:
                out[i] = v["body"]
                W.voted += [(u, W.proposal(b, u, parent), b, i)] if i in W.H else []
        return out

    def cert(W, b, votes, n=None, parent=None):
        prop = W.proposal(b, (W.term, n or b["view"]), parent)
        d1 = W.first(prop)
        phi, good = must(search(W.d, votes, d1, lambda i, p: votes[i]["chk"] == check(d1, votes[i]["salt"], i, ev(p, i))))
        return dict(prop=prop, phi=phi, sigs=[(i, votes[i]["salt"], votes[i]["th"], votes[i]["sig"]) for i in good])

    def notarized(W, b, who, n=None, parent=None): return W.cert(b, W.first_votes(b, tuple(who) + W.C, n, parent), n, parent)

    def forge(W, prop, phi, who, token=None):
        """Signatures of corrupt parties, or of any party if identity keys are forged, on a polynomial and a token of the coalition's choice."""
        assert W.forged or set(who) <= set(W.C)
        th = lambda i: W.token_hash(prop[:2], i, ev(token, i) if token else 0)
        return [(i, b"s" * 16, th(i), W.sign(W.p[i].id[0], "notarize", prop, check(W.first(prop), b"s" * 16, i, ev(phi, i)), th(i))) for i in who]

    def give(W, b, c, who): return [i for i in who if W.p[i].take_block(block=b) and W.p[i].take_notarization(**c)]

    def second_votes(W, u, who, kind="finalize", **copies):
        out = {}
        for i in who:
            p, v = W.p[i], getattr(W.p[i], kind)(view=u, **copies)
            if v:
                out[i] = v
                if v["full"]["body"]["lock"] and i in W.H and all(x[3]["chk"] != v["full"]["body"]["lock"]["chk"] for x in W.locks):      # digest, attempts and picks follow from what the network brought to i
                    W.locks.append((u, i, dict(d2=p.notar[u]["d2"], used=[(a, a and p.chosen(u, a, **copies)) for a in p.attempts(u)]), v["full"]["body"]["lock"]))
        return out

    def deliver(W, u, votes, to): [W.p[r].hear(view=u, **v["full" if r in W.collectors(u) else "part"]) for r in to for v in votes.values()]
    def collectors(W, u): return W.d.opt.get("collectors") or W.d.all
    def skip(W, n, who, clean=False):
        u = (W.term, n)
        sigs = [must(W.p[i].nullify(view=u, clean=clean)) for i in tuple(who) + W.C]
        [p.take_nullification(view=u, sigs=sigs) for p in W.p.values()]
        return sigs

    def ask(W, u, pos, shown, who, **more):
        out = [x for x in (W.p[j].repair(view=u, pos=pos, shown=shown, **more) for j in who) if x]
        W.answers += [(more.get("att") or W.p[x["i"]].attempts(u)[pos - 1], x) for x in out if x["i"] in W.H]
        return out

    def collect(W, u, r, who, lie=None):
        """Assembly at r, with repairs. It gives the result and the number of repairs."""
        fetch = lambda a: [W.p[r].fetched(a=a, g=g, vals=x["vals"], path=x["path"], sig=x["sig"]) for g, x in W.sent.get(a, {}).items() if x]
        [fetch(a) for a in W.p[r].attempts(u) if a and W.d.adder(a) in W.p[r].names]      # ahead of the view, once the adder is named
        for n in range(W.d.K + 1):
            res = W.p[r].assemble(view=u)
            if not res or res["kind"] != "ask":
                return res, n
            a, answers = W.p[r].attempts(u)[res["pos"] - 1], W.ask(u, res["pos"], res["shown"], who)
            fetch(a)
            if not W.p[r].finish(view=u, pos=res["pos"], answers=lie(res, answers) if lie else answers):
                return None, n

    def finalized(W, b, c, to=None): return [W.p[i].take_block(block=b) and W.p[i].take_final(**c) for i in to or W.d.all]

    def half(W, b=None, silent=(), skips=()):
        """A view up to the finalize votes of honest parties. b is a block of a corrupt leader."""
        W.u += 1
        u, on = (W.term, W.u), [i for i in W.d.all if i not in silent]
        good = [i for i in on if i in W.H]
        b = b or must(W.p[good[W.u % len(good)]].propose(view=u, parent=W.tip, body=W.rng.bytes(8), shows=W.shows, skips=list(skips)))
        c = W.cert(b, W.first_votes(b, on))
        W.give(b, c, W.d.all)
        return dict(u=u, on=on, b=b, c=c, votes=W.second_votes(u, good), atts=(b["list"] or dict(atts=[]))["atts"])

    def rest(W, x, lie=None, answer=None, hide=False, r=None):
        """The end of a view. lie(u, i, vote) changes the finalize votes of corrupt parties, and hide keeps an accept off the chain."""
        u, on, b, c = x["u"], x["on"], x["b"], x["c"]
        r = r or W.r or next(i for i in W.collectors(u) if i in W.H and i in on)
        W.deliver(u, {i: lie(u, i, v) if lie else v for i, v in W.second_votes(u, [i for i in on if i in W.C]).items()} | x["votes"], on)
        res, n = W.collect(u, r, on, answer) if b["list"] else (None, 0)
        W.finalized(b, res["cert"] if res and res["kind"] == "signature" else must(W.p[r].open_token(view=u)))
        W.tip, W.last = (u[1], c["prop"][3]), (b, c, res)
        W.accept = dict(kind="accept", view=u[1], at=res["at"], sigma=res["sigma"]) if res and "at" in res else None
        W.shows[u[1]] = W.accept if W.accept and not hide else dict(kind="none", view=u[1])
        W.results.append((res and res["kind"], n, bool(b["list"])))
        return res

    def view(W, b=None, silent=(), skips=(), **kw): return W.rest(W.half(b, silent, skips), **kw)

    def stage(W, want, most=8):
        """Honest views until the coalition, which reads first, finds what it wants in one."""
        for _ in range(most):
            x = W.half()
            if x["atts"] and want(W.loot(), x["atts"]):
                return x
            W.rest(x)
        raise Halt

    def fitted(W, x, j, pos, shown, heard, psi=None, rows=None, target=None):
        """Late votes of the cheaters, on the polynomial through the points that j will read from the votes in heard. target(k, p) adds a point at 0."""
        d, u = W.d, x["u"]
        d2 = W.p[W.C[0]].notar[u]["d2"]
        psi, seeds = psi or must(W.polys().get((u, d2))), lambda i: [ev(S, i) for S in shown]
        v = {i: (W.body(m["lock"]["ct"] ^ W.shut(d2, m["lock"]["salt"], i, ev(psi, i), len(m["lock"]["ct"])), pos) - W.key(d2, pos, i, seeds(i)))[:d.n] % d.pr for i, m in ((i, y["full"]["body"]) for i, y in heard.items())}
        out = {}
        for c in W.C:
            y = np.zeros(len(d.mods), np.int64)
            y[:d.n] = [at({i: int(e[k]) for i, e in list(v.items())[:d.f + 1 - bool(target)]} | ({0: target(k, p)} if target else {}), c, p) for k, p in enumerate(d.primes)]
            lk = W.p[c].wrap(u, [(y + W.key(d2, pos, c, seeds(c))) % d.mods] * d.K)
            if rows:
                raw = lk["ct"] ^ W.shut(d2, lk["salt"], c, mix(d2, W.p[c].shares[u][1]["cols"])[0], len(lk["ct"]))
                lk = lk | dict(row=rows[c], ct=raw ^ W.shut(d2, lk["salt"], c, ev(psi, c), len(raw)))
            out[c] = W.p[c].votes(u, lk, None)
        W.deliver(u, out | heard, [j])

    def until(W, want, most=8):
        """Honest views until one meets want."""
        for _ in range(most):
            res = W.view()
            if res and want(res):
                return res
        raise Halt

    def on(W, views=5):
        """More views, and then the test on the key."""
        try:
            for _ in range(views):
                W.view()
        except Halt:
            pass
        return W.falls()

    def true_phi(W, u, prop): return at({i: mix(W.first(prop), W.p[i].shares[u][0]["rows"]) for i in W.d.all[:W.d.T]}, 0)
    def challenge(W, prop, phi, a): t = W.F.truth[a]; return pick(mu_of(W.salt(phi), repr(prop).encode()), t["w"].tobytes(), t["order"].tobytes())

    def two_salts(W):
        """True if an attempt has two listings that are not dead and whose first lock is full."""
        full, live = {}, {}
        for u, prop, b, i in W.voted:
            full.setdefault((u, prop), (b, set()))[1].add(i)
        for (u, prop), (b, who) in full.items():
            L = W.listed(b, prop)
            name = lambda a: W.msgs[a[0]][1]["body"]["name"]
            placed = L and all(a in W.F.truth and (name(a)["form"], name(a)["term"], name(a)["lane"], name(a)["first"] + a[1]) == (FORM, u[0], L["lane"], x) for a, x in zip(L["atts"], L["places"]))
            for a in L["atts"] if placed and len(who) > W.d.f else ():
                live.setdefault(a, []).append(u)
                if W.F.value(a, W.challenge(prop, W.true_phi(u, prop), a)[4])[1]:
                    break
        return any(len(x) > 1 for x in live.values())

    def answered(W, u, a, ct): return len({i for e, x, i, c, bad in W.used if (e, x, c, bad) == (u, a, ct, False)}) > W.d.f
    def named(W): return any(set(W.p[i].names) & set(W.H) for i in W.H)
    def fork(W): return any(x != y for i in W.H for j in W.H for x, y in zip(W.p[i].final, W.p[j].final))

    def signs(W, u, prop, phi):
        """True if the coalition holds a signature on this proposal that the stock verifier accepts."""
        return any(sig and verified(repr(prop).encode(), sig, W.salt(phi)) for _, z in W.responses() for ct, x in z.items() for sig in [KEY.assemble(x.ravel(), W.c[ct])])

    def refused_opens(W):
        return any(not W.F.value(a, W.c[ct][4])[1] and same(x, (W.F.truth[a]["y"] + cs(W.c[ct][3], S1)) % Q) for a, z in W.responses() for ct, x in z.items())


def play(fn, *args, **kw):
    def run(W):
        try:
            return fn(W, *args, **kw)
        except Halt:
            return False
    return run
