"""Key generation of section 1 of specs/group-key.md (Table B), for lasting_key_tied.py."""
from _lasting_key_engine import *

CAP, SPAN = 24, 3      # the cap on numbers, and the heights of one number


def row(g, v, mask, low=0): return sum(x * pow(g, low + i, PRIME) for i, x in enumerate(v)) + mask      # the weights are powers of the coin, from the power low on
def dealt(n, st, w): return n.opens(st["com"], *w) and same(st["row"], row(st["g"], w[0][:3], w[0][3], st.get("low", 0))) and same(st["tie"], row(st["g"], -w[0][:2] - st["listed"], w[0][4], st.get("low", 0)))
def held(n, st, w): return n.opens(st["com"], *w[0]) and n.opens(st["keys"][0], w[0][0][:2], w[1]) and n.opens(st["keys"][1], w[0][0][2:3], w[2]) and same(st["row"], row(st["g"], w[0][0][:3], w[0][0][3], st.get("low", 0)))
def seeded(n, st, w): return n.opens(st["com"], *w) and same(st["point"], w[0])
def imaged(n, st, w): return n.opens(st["com"], *w) and same(st["point"], w[0][:1] * number(st["rho"]) + w[0][1:])
def name(fields): return H("run", fields)


class Founder(Member):
    @step("link", "lk", "hand", "number", "S", "nonce", "f?")
    def generate(s, link, lk, hand, number, S, nonce, f=None):
        K = s.list[0]
        s.linked(link, lk, hand, number, S, nonce)
        s.need(coordinator_of_the_number=link == K[number % len(K)], cap=number < CAP, rising=number > max(s.store.get("number", -1), s.mem.get("number", -1)), reached=s.height >= number * SPAN,
               set_in_first=lambda: all(1 <= j <= len(K) for j in S) and place(K, s.vk) in S, set_once=rising(S), set_size=len(S) == quorum(K))
        (s.store if s.keeps("number stored") else s.mem)["number"] = number
        r = Run(s, K if len(K) >= max(S) else s.wider, S, faults(K) if s.net.on("degree formed") or f is None else f, (s.net.chain, K, S, link, number, nonce))
        r.coordinator, r.number, s.net.starts = link, number, getattr(s.net, "starts", 0) + (not s.corrupt)
        return s.begin(("key", number), r, s.making(r))

    def making(s, r):
        n, S, lie = s.net, sorted(r.L), s.lie
        yield from r.greet()
        yield from r.deal(7 + 2 + 4 + 1, 4)
        (s1, s2, e1, e2, me), (g, h, m, a) = r.take(5), r.numbers[:4]
        r.key, k = vec([s1, s2]), r.draw(2, "mask")
        kept = vec([e1, e2, me]) * r.L[r.me] + r.zero(3, "zero on listed values", "tie")
        head = np.concatenate([-k + lie.get("shift", 0), r.draw(2, "seed and mask")])
        coef = [head] + [r.draw(4, "coef", i) for i in range(r.f)]
        jobs = [(Lin(1), s1 + e1, Lin(0)), (Lin(1), s2 + e2, Lin(0)), (g, h, m), (Lin(1), m, Lin(0))]
        toward = [value(coef, j) + r.stream(r.pair[j], 4, "deal", r.me, j) if j != r.me else vec([0] * 4) for j in S]
        got = yield dict(entry=k - kept[:2], terms=np.concatenate([r.terms(jobs)] + toward))
        r.note(jobs, got["sums"][:4])
        r.test, listed, at = (const(got["sums"][2] + got["sums"][3]), g, h), got["entries"], 4 + 4 * S.index(r.me)
        s.need(key_test=r.test[0] is not None and r.test[0] % 4 != 0)
        shift = got["sums"][:2] + sum(listed.values())
        point = got["sums"][at:at + 4] + value(coef, r.me) - sum(r.stream(r.pair[i], 4, "deal", i, r.me) for i in r.peers) + lie.get("point", 0)
        early = None if n.on("commitments before the coin") else (yield from r.coin(0))
        if "fit" in lie:
            head, point = lie["fit"](r, head, point, early)
        o = [n.F(r.open, "opening", i) for i in range(2)] + [s.fresh(), s.fresh()]
        mine = np.concatenate([head, kept[2:]])
        coms = (yield dict(entry=dict(dealer=n.commit(mine, o[0]), point=n.commit(point, o[1]), keys=[n.commit(point[:2], o[2]), n.commit(point[2:3], o[3])])))["entries"]
        c, low = early or (yield from r.coin(0)), int(n.on("weights from the coin"))      # without the rule the first value has the weight 1, as the mask has
        st = lambda j, e: (dict(com=coms[j]["dealer"], g=c, low=low, row=e["dealer"], tie=e["tie"], listed=listed[j]), dict(com=coms[j]["point"], keys=coms[j]["keys"], g=c, low=low, row=e["point"]))
        e = dict(dealer=row(c, head[:3], head[3], low), tie=row(c, -head[:2] - listed[r.me], kept[2], low), point=row(c, point[:3], point[3], low))
        e = lie["rows"](r, e, c) if "rows" in lie else e
        e["proofs"] = [n.prove(dealt, st(r.me, e)[0], (mine, o[0])), n.prove(held, st(r.me, e)[1], ((point, o[1]), o[2], o[3]))]
        job = [(Lin(1), row(c, [e1, e2], me, low), Lin(0))]
        got = yield dict(entry=e, terms=r.terms(job))
        r.note(job, got["sums"])
        E = got["entries"]
        s.need(proofs_of_dealers=lambda: all(n.holds(dealt, st(j, x)[0], x["proofs"][0]) for j, x in E.items()), proofs_of_receivers=lambda: all(n.holds(held, st(j, x)[1], x["proofs"][1]) for j, x in E.items()),
               row_degree=lambda: fits({j: x["point"] for j, x in E.items()}, r.f), row_at_zero=lambda: same(read({j: E[j]["point"] for j in S[:r.f + 1]}), sum(x["dealer"] for x in E.values())),
               rows_on_the_engine=lambda: same(got["sums"][0], sum(x["tie"] for x in E.values())))
        yield from r.check(a)
        fields = dict(number=r.number, S=tuple(r.S), view=r.view, shift=shift, keys={j: coms[j]["keys"] for j in S})
        s.runs()[name(fields)] = dict(fields=fields, point=point[:3], o=o[2:], coins=s.fresh())
        n.truth.setdefault(name(fields), {})[r.me] = (r.key, r.test, s.corrupt)
        r.close()
        yield dict(entry=s.sign("commit", name(fields)), fields=fields)

    def runs(s):
        """The signed runs. Without the rule they stay in memory, where all steps find them until a restart."""
        return (s.store if s.keeps("stored before the signature") or s.corrupt else s.mem).setdefault("runs", {})

    def keep(s, stays): [s.runs().pop(d) for d in list(s.runs()) if not stays(d)]

    def sound(s, record):
        """The row "check a record"."""
        K, x = s.list[0], record["fields"]
        d = name(x) if s.keeps("digest formed") else record.get("digest", name(x))
        wide = K if s.keeps("record in first") else getattr(s, "wider", K)
        if not all(1 <= j <= len(wide) for j in x["S"]):
            raise Refused("record in first")
        s.need(record_once=rising(x["S"]), record_size=len(x["S"]) == quorum(K),
               record_signed=lambda: all(s.valid(wide[j - 1], record["sigs"].get(j), "commit", d) for j in x["S"]))
        return d

    @step("record")
    def pick(s, record):
        """The record comes from a block that the node holds as final, or has read."""
        d = s.sound(record)
        s.need(one_pick=s.store.get("pick", d) == d)
        if "pick" in s.store and not s.corrupt and not s.net.on("echo again"):
            raise Refused("echo again")
        s.store["pick"] = d
        return s.sign("pick", d)

    @step("record", "echoes")
    def stand(s, record, echoes):
        d, K = s.sound(record), s.list[0]
        wide = K if s.keeps("echoes of the first") else getattr(s, "wider", K)
        s.need(echoes=len(s.signers(wide, echoes, "pick", d)) >= quorum(K))
        s.mem["stands"] = (d, record["fields"])
        if s.keeps("other runs go"):
            s.keep(lambda k: k == d)
        return True

    def posted(s, rel, kind, point, w, **more):
        d, own = s.mem["stands"][0], s.runs()[s.mem["stands"][0]]
        st = dict(com=own["fields"]["keys"][place(s.wider, s.vk)][kind], point=point, **more)
        coins = H(own["coins"], kind, st) if s.net.on("coins read the statement") else H(own["coins"])
        return dict(point=point, proof=s.net.prove(rel, st, w, coins), sig=s.sign("post", d, kind, point))

    @step("digest")
    def post_seed(s, digest):
        if not s.keeps("post on a pick that stands") and digest in s.runs():
            s.mem["stands"] = (digest, s.runs()[digest]["fields"])
        if s.mem.get("stands", [0])[0] != digest or digest not in s.runs():
            raise Refused("post on a pick that stands")
        own = s.runs()[digest]
        return s.posted(seeded, 1, own["point"][2:], (own["point"][2:], own["o"][1]))

    def gathered(s, rel, kind, posts, **more):
        (d, x), K, good = s.mem["stands"], s.list[0], []
        for j, p in posts:
            try:
                s.need(post_signed=lambda: s.valid(K[j - 1], p["sig"], "post", d, kind, p["point"]), post_proved=lambda: j in x["keys"] and s.net.holds(rel, dict(com=x["keys"][j][kind], point=p["point"], **(more if s.keeps("own rho") else dict(rho=p.get("rho", more.get("rho"))) if more else {})), p["proof"]))
                good.append((j, p["point"]))
            except Refused as e:
                s.net.refused.append((s.name, "post", e.args[0]))
        s.need(enough_posts=len(dict(good) if s.keeps("distinct") else good) > faults(K))
        return read(dict(list(dict(good).items())[:faults(K) + 1]))

    @step("posts")
    def take_seed(s, posts):
        if "stands" not in s.mem:
            raise Refused("no pick")
        d = s.mem["stands"][0]
        s.mem["rho"] = rho = H("rho", d, s.gathered(seeded, 1, posts))
        own = s.runs().get(d)
        if s.store.get("outputs") and not s.corrupt and not s.net.on("image again"):
            return True
        return s.posted(imaged, 0, own["point"][:1] * number(rho) + own["point"][1:2], (own["point"][:2], own["o"][0]), rho=rho) if own else True

    @step("posts")
    def take_images(s, posts):
        if "rho" not in s.mem:
            raise Refused("no seed")
        (d, x), rho, K = s.mem["stands"], s.mem["rho"], s.list[0]
        t = x["shift"][:1] * number(rho) + x["shift"][1:] + s.gathered(imaged, 0, posts, rho=rho)
        out = dict(first=True, rho=rho, t=t, parties=tuple(K[j - 1] for j in x["S"]), digests=[H("values", x["shift"], x["keys"][j]) for j in x["S"]])
        own = s.runs().get(d)
        s.store["outputs"] = {H("output", out): dict(out=out, number=0, share=own and own["point"][:2] + x["shift"])}
        return H("output", out)

    @step()
    def erase(s):
        """A stand-in for a last block that names a later output which the party has formed: the rows "erase a share" and "drop stored runs"."""
        had, s.store["outputs"] = s.store.get("outputs"), {}
        if s.keeps("run goes") and (had or "pick" not in s.store or s.keeps("run goes with no share")) and ("pick" in s.store or s.keeps("run goes with no pick")):
            s.keep(lambda k: False)


def launch(n, N, outside=0):
    """The first committee with cheaters at places 2 and 5, and further machines of the adversary whose keys a message may bring."""
    ms = machines(n, N, {2, 5} if N == 7 else {2}, Founder) + machines(n, outside, range(1, outside + 1), Founder, "x")
    K, n.truth = committee(ms[:N]), {}
    for m in ms:
        m.list, m.height, m.wider, m.links = [K], 99, committee(ms), {x.vk: x.lk for x in ms[:N]}
    return ms, K


def ask(ms, to, num, S, nonce=b"n", by=None, link=None, **more):
    """A request for a run. By default it comes from the coordinator of the number."""
    K = to.list[0]
    by = by or ms[num % len(K)]
    return to.generate(**calls(by, link or by.vk, to, num, S, nonce), number=num, S=S, nonce=nonce, **more)


def theirs(ms, K, start=0, stop=CAP): return [x for x in range(start, stop) if ms[x % len(K)].corrupt]      # numbers of cheating coordinators


def good(ms): return [m for m in ms if not m.corrupt]
def bad(ms): return [m for m in ms if m.corrupt]


def make(n, ms, K, num, S=None, hook=None, **more):
    """One run up to the signatures of the commit round. It gives the record, or None."""
    S, link = tuple(S or range(1, quorum(K) + 1)), K[num % len(K)]
    who = {j: ms[j - 1] for j in S}
    out = drive(n, who, ("key", num), link, {j: ask(ms, m, num, S, **more) for j, m in who.items()}, hook, stop=11)
    if out and all(x and "fields" in x for x in out.values()):
        return dict(fields=min(out.items(), key=lambda x: ms[x[0] - 1].corrupt)[1]["fields"], sigs={j: x["entry"] for j, x in out.items()})


def made(n, ms, K, start=0, S=None, hook=None, anyone=False, **more):
    """The first run from this number on that passes its key test, under a cheating coordinator or under anyone."""
    return next((r for num in (range(start, CAP) if anyone else theirs(ms, K, start)) if (r := make(n, ms, K, num, S, hook, **more))), None)


def key(n, rec, f):
    pts = {j: v for j, (v, _, c) in n.truth.get(name(rec["fields"]), {}).items() if not c}
    return read(dict(list(pts.items())[:f + 1]))


def echoes(ms, K, rec): return [(m.vk, e) for m in ms if m.vk in K and (e := m.pick(record=rec))]


def opened(n, ms, rec, E, pick=lambda m, posts: posts, again=lambda m, posts: posts):
    """The pick stands, and posts go round. pick and again choose the posts that each machine gets."""
    who, at = [m for m in ms if m.stand(record=rec, echoes=E)], lambda m: place(m.wider, m.vk)
    d = who and who[0].mem["stands"][0]
    seeds = n.show([(at(m), p) for m in who if (p := m.post_seed(digest=d))])
    images = n.show([(at(m), p) for m in who if isinstance(p := m.take_seed(posts=pick(m, seeds)), dict)])
    return [m.take_images(posts=again(m, images)) for m in who]


def lost(n, ms, rec):
    """The view gives the key of this run."""
    [m.expose() for m in bad(ms)]
    n.watch(key(n, rec, faults(ms[0].list[0]))[0])
    return n.falls()


def false(n, ms, K, rec):
    """An honest machine stores an output with a false t or share, or two store different ones."""
    outs, s = [o for m in good(ms) for o in m.store.get("outputs", {}).values()], key(n, rec, faults(K))
    pts = {place(K, m.vk): o["share"] for m in good(ms) for o in m.store.get("outputs", {}).values() if o["share"] is not None}
    return bool(outs) and (not all(same(o["out"], outs[0]["out"]) for o in outs) or not same(outs[0]["out"]["t"], s[:1] * number(outs[0]["out"]["rho"]) + s[1:]) or not fits({0: s} | pts, faults(K)))


def two(n, N, outside=0):
    """Two committed runs on different sets, and a test that both seeds have opened."""
    ms, K = launch(n, N, outside)
    a = made(n, ms, K)
    b = made(n, ms, K, a["fields"]["number"] + 1, [place(K, m.vk) for m in ms[:N] if m not in good(ms)[:N - quorum(K)]])
    seeds = [read({j: ms[j - 1].store["runs"][name(r["fields"])]["point"][2] for j in r["fields"]["S"]}) for r in (a, b)]
    return ms, K, a, b, lambda: [m.expose() for m in bad(ms)] and n.knows(*seeds)


def honest_launch(N, again=False):
    """With again, one party restarts after it has stored the pick and after it has posted, and repeats the same bytes."""
    def run(n):
        ms, K = launch(n, N)
        rec, h, ok = made(n, ms, K, anyone=True), ms[0], True
        if again:
            E, d = echoes(good(ms), K, rec), name(rec["fields"])
            twice = [(h.restart(), h.pick(record=rec), h.stand(record=rec, echoes=E), h.post_seed(digest=d)) for _ in range(2)]
            ok = twice[0][3] is not None and same(*twice)
        h.restart()
        outs = opened(n, good(ms), rec, echoes(good(ms), K, rec))
        return ok and all(outs) and len(set(outs)) == 1 and not false(n, ms, K, rec) and not lost(n, ms, rec)
    return run


def unheard(n, N):
    """One restart between the store and the echo, beside silent cheaters."""
    ms, K = launch(n, N)
    rec = made(n, ms, K)
    ms[0].pick(record=rec), ms[0].restart()
    E = echoes(good(ms), K, rec)
    return not any(m.stand(record=rec, echoes=E) for m in good(ms))


def unseen(n, N):
    """One member stores the first output and restarts before its image has reached the others, beside silent cheaters."""
    ms, K = launch(n, N)
    rec = made(n, ms, K)
    G, d, h, at = good(ms), name(rec["fields"]), ms[0], lambda m: place(K, m.vk)
    E = echoes(G, K, rec)
    [m.stand(record=rec, echoes=E) for m in G]
    seeds = [(at(m), p) for m in G if (p := m.post_seed(digest=d))]
    images = [(at(m), p) for m in G if isinstance(p := m.take_seed(posts=seeds), dict)]
    h.take_images(posts=images), h.restart(), h.stand(record=rec, echoes=E)
    images = [p for p in images if p[0] != 1] + [(1, p) for p in [h.take_seed(posts=seeds)] if isinstance(p, dict)]
    return not any(m.take_images(posts=images) for m in G if m is not h)


def late(n, N, missed=False):
    """A later output is named, and the adversary then reads one honest disk. This member may have missed the images, so that it stored no first output, or the pick."""
    ms, K = launch(n, N)
    rec, who = made(n, ms, K), ms[1:] if missed == "pick" else good(ms)
    if not any(opened(n, who, rec, echoes(who, K, rec), again=lambda m, posts: [] if missed and m is ms[0] else posts)):
        return False
    [(m.erase(), m.restart()) for m in good(ms)]
    ms[0].expose()
    return lost(n, ms, rec)


def awake(n, N):
    """A later output is named, and the adversary then reads the memory of one honest process that has run since the key generation."""
    ms, K = launch(n, N)
    rec = made(n, ms, K)
    opened(n, good(ms), rec, echoes(good(ms), K, rec))
    [m.erase() for m in good(ms)]
    [(m.expose(), n.show(m.mem["key", rec["fields"]["number"]].memory())) for m in ms[:1] + bad(ms)]
    return lost(n, ms, rec)


def spare(n, N):
    """Of two committed runs the first stands. A member of the second one only is read after it has stored the first output."""
    ms, K, a, b, seen = two(n, N)
    h = next(m for m in good(ms) if list(m.runs()) == [name(b["fields"])])
    done = opened(n, good(ms), a, echoes(good(ms), K, a))
    h.restart(), h.expose()
    return all(done) and seen()


def sized(n, P=16476570255361, B=15, C=(2, 5, 9), S=(1, 2, 4, 5, 8, 9, 10)):
    """The lists of masks less engine shares at the true sizes of field, masks and key, among 10 parties. A false guess of a coefficient moves an honest mask out of its range."""
    def lag(pts, at): return [int(np.prod([(at - l) * pow(j - l, -1, P) % P for l in pts if l != j], dtype=object)) % P for j in pts]
    draw = lambda top: int(n.rng.integers(top))
    L, hon, hits = dict(zip(S, lag(S, 0))), [j for j in S if j not in C], 0
    for _ in range(20):
        s, coef, k = draw(2 * B + 1) - B, [draw(P) for _ in range(len(C) + 1)], {j: draw(2 ** 34) for j in S}
        e = {j: sum(c * j ** i for i, c in enumerate(coef)) % P for j in S}
        z = {j: draw(P) if j in hon and n.on("zero on listed values") else 0 for j in S}
        z[hon[-1]] -= sum(z.values())
        listed, opened_ = {j: (k[j] - L[j] * e[j] - z[j]) % P for j in S}, (s + coef[0]) % P
        fit = lambda g: all((listed[j] + L[j] * sum(v * w for v, w in zip([opened_ - g] + [e[c] for c in C], lag((0,) + C, j)))) % P < 2 ** 34 for j in hon)
        hits += [g for g in range(-B, B + 1) if fit(g)] == [s]
    return hits > 10


def burned(n, N, how):
    """A cheater spends the last number in the turn of another, or its own last number before its heights. One honest party then refuses the true request for that number, or for number 0."""
    ms, K = launch(n, N)
    num, S = max(theirs(ms, K)) if how == "early" else CAP - 1, tuple(range(1, quorum(K) + 1))
    ms[0].height = 0 if how == "early" else 99
    ask(ms, ms[0], num, S, by=bad(ms)[0] if how != "early" else None, link=K[num % N] if how == "named" else None)
    return ask(ms, ms[0], 0 if how == "early" else num, S, b"m") is None


def often(n, N, how):
    """One honest party starts more runs than the cap admits."""
    ms, K = launch(n, N)
    for num in list(range(CAP)) + (theirs(ms, K, CAP, CAP + N) if how == "cap" else theirs(ms, K)):
        ask(ms, ms[0], num, tuple(range(1, quorum(K) + 1)))
        if how == "restart":
            ms[0].restart()
    return n.starts > CAP


def small(n, N, how):
    """A set with one honest member, beside strangers, short or with a repeat. The chain picks a key with one honest holder."""
    ms, K = launch(n, N, faults(range(N)) if how == "strangers" else 0)
    c = [place(ms[0].wider, m.vk) for m in bad(ms)]
    rec = made(n, ms, K, S=sorted([1] + c + c[:1] * (quorum(K) - 1 - len(c) if how == "repeat" else 0)), hook=mend_bare(ms))
    return bool(rec) and bool(echoes(good(ms), K, rec))


def alone(n, N, how):
    """A record of a run with no honest member: strangers fill the set, it is short, a cheater repeats, or signatures are missing."""
    ms, K = launch(n, N, quorum(range(N)) if how == "strangers" else 0)
    c = [place(ms[0].wider, m.vk) for m in bad(ms)]
    S = tuple(c[:quorum(K)] if how == "strangers" else sorted(c + c[:1] * (quorum(K) - len(c))) if how == "repeat" else c if how == "short" else range(1, quorum(K) + 1))
    x = dict(number=0, S=S, view=b"v", shift=vec([1, 2]), keys={j: [H(j), H(j, 1)] for j in S})
    return bool(echoes(good(ms), K, dict(fields=x, sigs={j: ms[j - 1].sign("commit", name(x)) for j in S if ms[j - 1].corrupt})))


def is_bare(msgs): return all(isinstance(x.get("entry"), np.ndarray) and len(x["entry"]) == 4 and "terms" not in x for x in msgs.values())


def mend_bare(ms, everyone=False):
    """The coordinator rewrites bare points, that of a cheater or all, so that the first three values meet."""
    def hook(k, msgs, rep, j):
        if is_bare(msgs):
            E, f = rep["entries"], faults(ms[0].list[0])
            first = list(E)[:f + 1]
            v = read({i: E[i] for i in first})
            gap = times(v[0], v[1]) - v[2] if const(v[0]) is not None else 0
            for i in (list(E) if everyone else [i for i in first if ms[i - 1].corrupt][:1]):
                E[i] = E[i] + vec([0, 0, gap * (1 if everyone else pow(weights(first)[i], -1, PRIME)), 0])
        return rep
    return hook


def flat(n, N):
    """The request names the degree 0."""
    ms, K = launch(n, N)
    rec = made(n, ms, K, f=0)
    return bool(rec) and any(opened(n, ms, rec, echoes(ms, K, rec))) and lost(n, ms, rec)


def untested(n, N):
    """A run whose key fails the test is signed by all."""
    ms, K = launch(n, N)
    return any(r and next(iter(n.truth[name(r["fields"])].values()))[1][0] % 4 == 0 for num in range(CAP) for r in [make(n, ms, K, num)])      # honest requests


def shifting(ms, how, first, m):
    """A hook that adds to the first opened sum, in the round for which first(messages) holds, and hides this from the check over m openings."""
    mend, seen, spots = mend_bare(ms, how == "own"), {}, list(range(2 * m + 1))
    roots = list(range(2, m + 1)) + list(range(100, 101 + m))
    D = lambda x: int(np.prod([(x - r) % PRIME for r in roots], dtype=object) % PRIME) if how == "grind" else int(x == 1)

    def hook(k, msgs, rep, j):
        E, c = rep["entries"], min(i for i in msgs if ms[i - 1].corrupt)
        shares = all(isinstance(e, dict) and "share" in e for e in E.values())
        if first(msgs):
            seen.clear()
            rep["sums"] = rep["sums"] + vec([D(1)] + [0] * (len(rep["sums"]) - 1))
            seen["on"] = k
        elif shares and how == "coin":
            seen["z"] = number([E[i]["share"] for i in sorted(E)])
        elif shares and how == "grind" and "extra" in seen:
            tries = (H(x) for x in range(10 ** 6))
            seen["share"] = seen.get("share") or next(x for x in tries if number([x if i == c else E[i]["share"] for i in sorted(E)]) in roots)
            E[c] = dict(E[c], share=seen["share"])
        elif "on" in seen and rep["sums"] is not None and len(rep["sums"]) > m and seen.setdefault("extra", k) == k:
            add = [D(0)] + [D(x) for x in range(m + 1, 2 * m + 1)]
            if how == "coin" and "z" in seen:
                w = weights(spots, seen["z"])
                add[1] = -w[1] * pow(w[m + 1], -1, PRIME)
            rep["sums"] = rep["sums"] + vec(add + [0] * (len(rep["sums"]) - m - 1))
        return mend(k, msgs, rep, j) if how in ("own", "degree") else rep
    return hook


def lists(msgs): return all(isinstance(x.get("entry"), np.ndarray) and len(x["entry"]) == 2 and "terms" in x for x in msgs.values())


def summed(n, N, how):
    """The coordinator changes the shift, a list of entries or the delivered sums. A false key is stored."""
    ms, K = launch(n, N)

    def other(k, msgs, rep, j):
        if lists(msgs) and how == "extra":
            rep["entries"][9] = vec([1, 0])
        elif lists(msgs) and how == "mask":      # a shift of each point, which the mask of the rows takes back
            rep["sums"] = rep["sums"] + vec([0] * 4 + [1, 0, 0, -1] * quorum(K))
        elif lists(msgs):
            hit = range(1, quorum(K) + 1) if how == "points" else [max(i for i in msgs if not ms[i - 1].corrupt)]
            rep["sums"] = rep["sums"] + vec([0] * 4 + [int(i in hit and x == 2 * (how == "seed")) for i in range(1, quorum(K) + 1) for x in range(4)])
        return rep
    rec = made(n, ms, K, hook=other if how in ("extra", "points", "one", "seed", "mask") else shifting(ms, how, lists, 5))
    return bool(rec) and any(opened(n, ms, rec, echoes(ms, K, rec), lambda m, p: p if m is ms[0] else p[::-1])) and (lost if how == "seed" else false)(n, ms, *[K][:how != "seed"], rec)


def cheats_first(ms): return lambda m, posts: sorted(posts, key=lambda p: ms[p[0] - 1].corrupt != (m is ms[0]))


def lying(n, N, how):
    """A cheater deals another mask than it listed, or commits to a point off the polynomial."""
    ms, K = launch(n, N)
    off = vec([0, 0, 1, 0])
    bad(ms)[0].lie = {"engine": dict(shift=vec([1, 0])), "dealer": dict(shift=vec([1, 0]), rows=lambda r, e, c: dict(e, tie=e["tie"] + c)),
                      "receiver": dict(point=off, rows=lambda r, e, c: dict(e, point=e["point"] - c ** 3)), "coin": dict(fit=lambda r, head, point, c: (head, point + vec([0, 0, 1, -(c or 5) ** 3])))}[how]
    rec = made(n, ms, K)
    return bool(rec) and any(opened(n, ms, rec, echoes(ms, K, rec), lambda m, p: cheats_first(ms)(m, p)[::-1])) and (false(n, ms, K, rec) if how in ("engine", "dealer") else lost(n, ms, rec))


def after(n, N, how):
    """Moves on a committed run: an exit, a record with other fields, a restart, and posts that are false, few or under another matrix."""
    ms, K = launch(n, N)
    rec = made(n, ms, K)
    c, d, show = bad(ms)[0], name(rec["fields"]), rec
    at, f, only = place(K, c.vk), faults(K), lambda posts: [p for p in posts if ms[p[0] - 1].corrupt]
    pick = again = lambda m, posts: posts
    if how == "exit":
        n.show([m.exit(tag=("key", rec["fields"]["number"])) for m in good(ms)])
    elif how == "fields":
        show = dict(rec, digest=d, fields=dict(rec["fields"], shift=rec["fields"]["shift"] + vec([1, 0])))
    elif how == "restart":
        ms[0].restart()      # The other honest members of the set still post.
        return not any(opened(n, good(ms), rec, echoes(good(ms), K, rec))) and all(m.post_seed(digest=d) for m in good(ms)[1:] if place(K, m.vk) in rec["sigs"])
    elif how in ("false", "unsigned"):
        point = c.store["runs"][d]["point"][2:] + (how == "false")
        pick = lambda m, posts: [(at, dict(dict(posts)[at], point=point, sig=c.sign("post", d, 1, point) if how == "false" else b"x"))] + [p for p in posts if p[0] != at] if m is ms[0] else posts
    elif how in ("few", "repeat"):
        pick = lambda m, posts: only(posts) * (1 + (how == "repeat")) if m is ms[0] else posts
    elif how == "matrix":
        own = c.store["runs"][d]
        again = lambda m, posts: [(at, dict(c.posted(imaged, 0, own["point"][:1] * number(b"r") + own["point"][1:2], (own["point"][:2], own["o"][0]), rho=b"r"), rho=b"r"))] + [p for p in posts if p[0] != at]
    elif how == "again":
        E = echoes(ms, K, rec)
        seeds = [(place(K, m.vk), m.post_seed(digest=d)) for m in ms if m.stand(record=rec, echoes=E) and d in m.store.get("runs", {})]
        n.show([ms[0].take_seed(posts=seeds), ms[0].restart(), ms[0].stand(record=rec, echoes=E), ms[0].take_seed(posts=seeds[::-1])])
    outs = opened(n, ms, show, echoes(ms, K, show), pick, again)
    return false(n, ms, K, rec) if how in ("fields", "matrix") else lost(n, ms, rec)


def both(n, N, how):
    """Two committed runs, whose seeds both open."""
    ms, K, a, b, seen = two(n, N, quorum(range(N)) if how == "strangers" else 0)
    half = len(good(ms)) // 2
    for rec, part in ((a, good(ms)[:half]), (b, good(ms)[half:])):
        d = name(rec["fields"])
        E = echoes(ms if how == "twice" else part, K, rec) + [(m.vk, m.sign("pick", d)) for m in bad(ms)] * (N if how == "repeat" else 1)
        E = [(K[j - 1], x) for j, x in rec["sigs"].items()] if how == "commit" else E
        n.show([m.post_seed(digest=d) for m in part if m.stand(record=rec, echoes=E) or how == "none"])
    return seen()


def sizes(play, *a): return [lambda n, N=N: play(n, N, *a) for N in (4, 7)]


TABLE = (("coordinator of the number", "the coordinator of the number: a cheater spends the turn of another", sizes(burned, "link")), ("link key", "key generation, the link key stands on the list: the same", sizes(burned, "named")),
         ("reached", "heights reached: a cheater spends all numbers", sizes(burned, "early")),
         ("cap", "the cap on numbers: more starts than the proof counts", sizes(often, "cap")), ("rising", "rising numbers: the same", sizes(often, "twice")), ("number stored", "the number is stored: the same", sizes(often, "restart")),
         ("set in first, record in first", "request and record name members of the first committee: a key with one honest holder is picked", sizes(small, "strangers")),
         ("set size, record size", "T members in request and record: the same", sizes(small, "short")), ("set once, record once", "each member once in both: the same", sizes(small, "repeat")),
         ("record in first", "the set of a record lies in the first committee: a run of strangers is picked", sizes(alone, "strangers")), ("record size", "the set of a record has T members: a run of cheaters is picked", sizes(alone, "short")),
         ("record once", "each of them once: the same", sizes(alone, "repeat")),
         ("record signed", "signatures of all members: the same", sizes(alone, "unsigned")), ("degree formed", "the degree is formed: the key shows", sizes(flat)), ("key test", "the key test: a key that fails is signed", sizes(untested)),
         ("senders", "a reply lists the set: a false key is stored", sizes(summed, "extra")), ("row at zero", "rows at 0: the same", sizes(summed, "points")), ("weights from the coin", "each value of a row has a weight from the coin: the same", sizes(summed, "mask")),
         ("bare product", "key generation, the three values meet: the same", sizes(summed, "product")),
         ("bare degree", "key generation, bare points have degree f: the same", sizes(summed, "degree")), ("own entry", "key generation, the own entry stands: the same", sizes(summed, "own")),
         ("coin after", "key generation, the coin follows the sums: the same", sizes(summed, "coin")), ("coin hash", "key generation, shares meet their hashes: the same, by a search in the small field", sizes(summed, "grind")),
         ("rows on the engine", "rows on the engine: the same", sizes(lying, "engine")), ("proofs of dealers", "proofs of dealers: the same", sizes(lying, "dealer")), ("row degree", "rows have degree f: the same", sizes(summed, "one")),
         ("row degree", "rows have degree f, on the seed: the key shows under two matrices", sizes(summed, "seed")), ("proofs of receivers", "proofs of receivers: the same", sizes(lying, "receiver")),
         ("commitments before the coin", "commitments come before the coin: the same", sizes(lying, "coin")), ("no exit after signing, erasure at the commit", "key generation, no exit after the signature, and the erasure in the commit round: the key shows", sizes(after, "exit")),
         ("digest formed", "a reader forms the digest: a false key is stored", sizes(after, "fields")), ("stored before the signature", "the run is stored before the signature: one restart ends the launch", sizes(after, "restart")),
         ("post proved", "a post has its proof: the key shows under two matrices", sizes(after, "false")), ("enough posts", "f + 1 posts: the same", sizes(after, "few")), ("distinct", "posts of distinct members: the same", sizes(after, "repeat")),
         ("coins read the statement", "the coins of a proof read its statement: the key shows", sizes(after, "plain") + sizes(after, "again")),
         ("own rho", "an image is read under the own matrix: a false t is stored", sizes(after, "matrix")), ("contexts", "contexts of their own: two seeds open", sizes(both, "commit")), ("one pick", "one pick is stored: the same", sizes(both, "twice")),
         ("echoes", "T echoes of the pick: the same", sizes(both, "few")), ("echoes of the first", "echoes of the first committee: the same", sizes(both, "strangers")), ("distinct", "echoes of distinct members: the same", sizes(both, "repeat")),
         ("post on a pick that stands", "posts on a pick that stands: the same", sizes(both, "none")), ("echo again", "each process echoes the stored pick: one restart ends the launch", sizes(unheard)),
         ("image again", "a later process posts its image again: the same", sizes(unseen)),
         ("run goes", "a stored run goes once a later output is named: the key, from one late read", sizes(late)),
         ("run goes with no share", "also at a member that stored no first output: the same", sizes(late, "images")), ("run goes with no pick", "or no pick: the same", sizes(late, "pick")),
         ("erasure at the commit", "key generation, the erasure in the commit round: the same", sizes(awake)), ("other runs go", "other runs go once a pick stands: a second seed, from one late read", sizes(spare)),
         ("zero on listed values", "zeros on the lists of key generation, at the true sizes: the lists give a coefficient of the key", [sized]))
IDLE = (("set in first", "the first committee in the request alone", sizes(small, "strangers")), ("set size", "T members in the request alone", sizes(small, "short")), ("set once", "each member once in the request alone", sizes(small, "repeat")),
        ("post signed", "the signature on a point of the seed", sizes(after, "unsigned")), ("no exit after signing", "the bar on an exit alone, in key generation", sizes(after, "exit")))
