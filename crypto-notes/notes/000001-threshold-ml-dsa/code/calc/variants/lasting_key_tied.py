"""Key generation and the tied form of specs/group-key.md: Tables B and D, with the rows on approval of Table A.

Run:  python3 lasting_key_tied.py   (about one minute)

Parties take messages and make the tests of the tables. Each play fails under all rules, and works with the rule of its row dropped.
MACs, labels and the step on consistency of tracked Moulin are one ideal gate, which shows responses if all signers hand in one view with a true total and the verdict 1.
"""
import _lasting_key_launch as KG
from _lasting_key_launch import *

A, RUN = 4, 4      # attempts of a batch, and heights of a run


def masked(n, st, w):
    """The listed value is the weighted share less the committed mask, and the row on masks follows from the same commitment."""
    return n.opens(st["share"], *w[0]) and n.opens(st["mask"], *w[1]) and same(st["value"], w[0][0] * st["weight"] - w[1][0][:1]) and (st["row"] is None or same(st["row"][1], w[1][0][0] * st["row"][0] + w[1][0][1]))


class Posts(World):
    def covered(n, post): return super().covered(post) if n.on("signature covers the post") else ()


class Signer(Member):
    def restart(s): s.mem = dict(start=s.height)

    def taken(s, out, vk, post):
        """The row on posts. Without the rule, the digest may stand in any stored output."""
        others = [] if s.keeps("post of this output") else [o["out"] for o in s.store["outputs"].values()]
        s.need(signed_post=lambda: seal_holds(s, out, vk, post))
        post_holds(s, next((x for x in others if H("values", post["vals"]) in x["digests"]), out), vk, post)

    @step("output", "offered")
    def collect(s, output, offered):
        """An honest coordinator takes the first post that passes for each place."""
        out, got = s.store["outputs"][output]["out"], {}
        for j, post in offered:
            try:
                s.taken(out, out["parties"][j - 1], post)
                got.setdefault(j, post)
            except Refused as e:
                s.net.refused.append((s.name, "collect", e.args[0]))
        return got

    @step("link", "lk", "hand", "output", "S", "run", "posts", "nonce", "out?")
    def batch(s, link, lk, hand, output, S, run, posts, nonce, out=None):
        s.linked(link, lk, hand, output, S, run, nonce)
        own = s.store["outputs"].get(output)
        s.need(coordinator=link in s.serving, stored_output=own is not None,
               in_force_or_newest=lambda: output == s.force or own and own.get("number", 0) == max(o.get("number", 0) for o in s.store["outputs"].values() if o["share"] is not None or not s.keeps("newest with a share")))
        own = own or dict(next(iter(s.store["outputs"].values())), out=out)
        K = own["out"]["parties"]
        s.need(not_first=not own["out"]["first"], set_inside=lambda: all(1 <= j <= len(K) for j in S) and place(K, s.vk) in S, set_once=rising(S), set_size=len(S) == quorum(K),
               run_reached=run * RUN <= s.height, run_in_the_epoch=epoch(run * RUN) == epoch(s.height), run_above_start=run * RUN > s.mem.get("start", -1), run_once=("taken", output, link, run) not in s.mem)
        wide = K if len(K) >= max(S) else s.wider
        [s.taken(own["out"], wide[j - 1], posts[j]) for j in S]
        s.need(own_post=lambda: same(posts[place(wide, s.vk)], own["post"]))
        s.mem["taken", output, link, run] = True
        r = Run(s, wide, S, faults(K), (s.net.chain, output, posts, S, link, run, nonce))
        r.coordinator, r.own, r.posts, s.net.starts = link, own, posts, getattr(s.net, "starts", 0) + (not s.corrupt)
        return s.begin((link, run, nonce), r, s.preparing(r))

    def preparing(s, r):
        n, L, a = s.net, r.L[r.me], number(r.own["out"]["rho"])
        yield from r.greet()
        yield from r.deal(2 + 4 * A + 2 + 2 * A + 2, 4 * A + 1)
        (rs, mr), l, mask, y1, y2 = r.take(2), r.take(A), r.take(A), r.take(A), r.take(A)
        x, g, h, m = (r.numbers[i * A:(i + 1) * A] for i in range(4))
        jobs = [(x[k], rs, l[k]) for k in range(A)] + [(g[k], h[k], m[k]) for k in range(A)]
        piece, r.seeds = r.draw(2 * A, "piece"), [n.F(r.open, "pad seed", k) for k in range(A)]
        pads = vec(n.stream(d, 1, "xof")[0] for d in r.seeds)
        got = yield dict(entry=[H(d) for d in r.seeds], terms=r.terms(jobs))
        r.note(jobs, got["sums"])
        r.hashes, o = got["entries"], s.fresh()
        kept = vec([t[2] for t in r.opened] + mask) * L + r.zero(3 * A, "zero on kept shares", "kept")
        early = None if n.on("rows after the commitments") else (yield from r.coin(0))
        true = vec([rs, mr]) * L + r.zero(2, "zero on the mask of the key", "mask")
        hide = true + s.lie.get("hide", lambda c: 0)(early)
        coms = (yield dict(entry=n.commit(hide, o)))["entries"]
        c = early or (yield from r.coin(0))
        job, listed = [(Lin(1), rs * c + mr, Lin(0))], true if "row" in s.lie else hide
        got = yield dict(entry=listed[0] * c + listed[1], terms=r.terms(job))
        r.note(job, got["sums"])
        rows = got["entries"]
        s.need(rows_on_masks=lambda: same(got["sums"][0], sum(rows.values())))
        move = vec(y1 + y2) * L + r.zero(2 * A, "zero in the move", "move") - piece
        got = yield from r.check(r.numbers[-1], np.concatenate([move, piece[:A] * a + piece[A:] + pads]))
        tail, view = got["sums"][2 * A + 2:], r.view
        r.d, r.pub = tail[2 * A:] + tail[:A] * a + tail[A:2 * A], tail[:2 * A]
        n.truth.setdefault(view, {})[r.me] = dict(x=vec(x), g=vec(g), h=vec(h), move=move, piece=piece, pads=pads, corrupt=s.corrupt)
        r.close()
        sigs = (yield dict(entry=s.sign("batch", view)))["entries"]
        s.need(all_signatures=lambda: all(s.valid(r.K[j - 1], e, "batch", view) for j, e in sigs.items()))
        st = lambda j, v: dict(share=r.posts[j]["com"], mask=coms[j], value=v, weight=r.L[j], row=(c, rows[j]) if n.on("proof holds the row") else None)
        share = s.lie.get("share", (r.own["share"], r.own["opening"]))
        v = share[0] * L - hide[:1] + s.lie.get("listed", 0)
        E = (yield dict(entry=dict(value=v, proof=n.prove(masked, st(r.me, v), (share, (hide, o))))))["entries"]
        s.need(proof_of_the_key_step=lambda: all(n.holds(masked, st(j, e["value"]), e["proof"]) for j, e in E.items()))
        delta = sum(e["value"] for e in E.values())[0]
        r.name, r.share, r.piece = view, share[0][0] * L, piece
        r.pool = {k: dict(stage=0, u=kept[k] + times(x[k] * L, delta), b=kept[A + k], r=kept[2 * A + k]) for k in range(A)}
        n.truth[view][r.me]["pool"] = {k: dict(v) for k, v in r.pool.items()}

    def attempt(s, tag, k, stage):
        r = s.mem.get(tag)
        if r is None or k not in getattr(r, "pool", {}):
            raise Refused("no pool")
        s.need(attempt_once=r.pool[k]["stage"] == stage)
        r.pool[k]["stage"] = stage + 1
        return r, r.pool[k]

    @step("tag", "k", "height", "header?")
    def one(s, tag, k, height, header=None):
        if not s.early:
            s.need(approved=lambda: height in s.final and header in (None, s.final[height]))
        r, t = s.attempt(tag, k, 0)
        t["block"] = (height, header or s.final.get(height))
        return r.seeds[k]

    @step("tag", "k", "seeds")
    def two(s, tag, k, seeds):
        r, t = s.attempt(tag, k, 1)
        s.need(pad_seeds=lambda: sorted(seeds) == sorted(r.L) and all(H(d) == r.hashes[j][k] for j, d in seeds.items()))
        t["w"] = r.d[k] - sum(s.net.stream(d, 1, "xof")[0] for d in seeds.values())
        t["c"] = number(r.own["out"]["rho"], r.own["out"]["t"], s.net.chain, epoch(t["block"][0]), t["block"], t["w"])
        return t["u"] * t["c"] + t["r"]

    @step("tag", "k", "total")
    def three(s, tag, k, total):
        if s.early and tag in s.mem:
            height, header = s.mem[tag].pool[k]["block"]
            s.need(final_in_round_3=height in s.final, block_of_round_1=s.final.get(height, header) == header)
        r, t = s.attempt(tag, k, 2)
        return gate(s.net, r, k, (t["block"], t["c"], t["w"], total), r.piece[k] + r.share * t["c"])


def gate(n, r, k, seen, z):
    """The ideal part. It also notes a response that leaves under a false test, or on another commitment than the batch has fixed."""
    box, T = n.boxes.setdefault((r.name, k, H(seen)), {}), n.truth[r.name]
    box[r.me] = z
    (blk, c, w, total), pool = seen, [v["pool"][k] for v in T.values() if "pool" in v]
    if sorted(box) != sorted(r.L) or len(pool) < len(box) or not same(total, sum(p["u"] * c + p["r"] for p in pool)) or const(sum(p["b"] for p in pool)) % 4 == 0:
        return True
    true = lambda f: read(dict([(j, v[f][k]) for j, v in T.items() if not v["corrupt"]][:r.f + 1]))
    y = [sum(v["piece"][i] + v["move"][i] for v in T.values()) for i in (k, A + k)]
    n.show([box, y[1] + n.s2[0] * c])
    n.signed.append(blk)
    if not same(sum(p["u"] for p in pool), times(true("x"), n.s1[0])) or not same(sum(p["b"] for p in pool), times(true("g"), true("h"))):
        n.bad.add("false test")
    if not same(w, r.d[k] - sum(v["pads"][k] for v in T.values())):
        n.bad.add("steered")
    n.valid_ones += same((sum(box.values()) + r.pub[k]) * number(n.out["rho"]) + y[1] + n.s2[0] * c - n.out["t"][0] * c, w)
    return True


def serving(n, N, revealed=(), outside=0, early=False, first=False):
    ms = machines(n, N, {2, 5} if N == 7 else {2}, Signer) + machines(n, outside, range(1, outside + 1), Signer, "x")
    n.out, posts, n.s1, n.s2 = born(n, ms[:N], revealed)
    n.truth, n.boxes, n.signed, n.valid_ones = {}, {}, [], 0
    for m in ms:
        m.serving, m.wider, m.height, m.final, m.early = committee(ms[:N]), committee(ms), 29, {h: H("final", h) for h in range(30)}, early
        m.force = H("output", n.out)      # the hash that the name of the epoch gives
        m.links = {x.vk: x.lk for x in ms}      # further machines are cheaters of other listed committees
        m.store = m.store or dict(outputs=bad(ms)[0].store["outputs"])
    n.posts = {j: posts.get(m.vk, posts[bad(ms)[0].vk]) for j, m in enumerate(ms, 1)}
    return ms


def want(n, by, to, S, run, nonce=b"n", link=None, output=None, posts=None, **more):
    """A request for a batch from the machine by."""
    output = output or H("output", n.out)
    return to.batch(**calls(by, link or by.vk, to, output, S, run, nonce), output=output, S=S, run=run, posts=posts or {i: n.posts[i] for i in S}, nonce=nonce, **more)


def prepare(n, ms, S=None, hook=None, run=6, nonce=b"n", stop=99, by=None, **more):
    S, by = tuple(S or range(1, quorum(ms[0].serving) + 1)), by or ms[1]
    who = {j: ms[j - 1] for j in S}
    first = {j: want(n, by, m, S, run, nonce, **more) for j, m in who.items()}
    return who, (by.vk, run, nonce), drive(n, who, (by.vk, run, nonce), by.vk, first, hook, stop)


def sign(n, who, tag, k, block=lambda j: dict(height=3), change=lambda seeds: seeds, last=True):
    seeds = n.show({j: m.one(tag=tag, k=k, **block(j)) for j, m in who.items()})
    if all(seeds.values()):
        v = n.show({j: m.two(tag=tag, k=k, seeds=change(seeds)) for j, m in who.items()})
        return last and all(x is not None for x in v.values()) and [m.three(tag=tag, k=k, total=sum(v.values())) for m in who.values()]


def won(n, ms):
    [m.expose() for m in bad(ms)]
    for m in bad(ms):
        n.show([[r.forms or [], r.sent, getattr(r, "held", []), getattr(r, "pair", None) or {}, getattr(r, "pool", {})] for r in m.mem.values() if isinstance(r, Run) and hasattr(r, "forms")])
    return bool(n.bad) or n.falls()


def spend(n, ms, **how):
    who, tag, done = prepare(n, ms, **how)
    [sign(n, who, tag, k) for k in range(A) if done is True]
    return won(n, ms)


def outer(N): return range(N - faults(range(N)) + 1, N + 1)      # honest places outside the first T
def inner(N): return [j for j in range(1, N + 1) if j not in (2, 5)][:faults(range(N))]      # honest places among them


def honest_pool(N, early=False):
    def run(n):
        ms = serving(n, N, inner(N), early=early)
        who, tag, done = prepare(n, ms)
        [sign(n, who, tag, k, lambda j: dict(height=3, header=ms[0].final[3])) for k in range(A)]
        return done is True and n.valid_ones == len(n.signed) > 0 and not won(n, ms)
    return run


def honest_image(N): return lambda n: not unseen(n, N)
def honest_passed(N): return lambda n: not passed(n, N)
def plain_run(n, N, revealed=None, S=None): return spend(n, serving(n, N, revealed(N) if revealed else ()), S=S if N == 7 else None)


def counted(n, N, how):
    """One honest party takes more batches than coordinators times the runs that it has reached. Honest coordinators ask once in each run."""
    ms = serving(n, N, outside=1)
    S, h, c = tuple(range(1, quorum(range(N)) + 1)), ms[0], ms[1]
    for e in range(3 if how == "older" else 1):
        h.height = 35 + e * LEN if how == "older" else 29
        if e:
            n.out, posts = lay(n, ms[:N], n.s1, n.out["rho"], n.out["t"], (), e + 1)
            h.store["outputs"], n.posts = {H("output", n.out): h.store["outputs"][H("output", n.out)]}, {j: posts[m.vk] for j, m in enumerate(ms[:N], 1)}
        [want(n, m, h, S, run) for m in ms[:N] for run in range(6 + 3 * e, h.height // RUN + 1)]
        if how == "restart":
            h.restart()
        [want(n, ms[N] if how == "strangers" else c, h, S, run, b"m") for run in dict(ahead=[8], older=range(6, 6 + 3 * e)).get(how, [7])]
    return n.starts > (9 if how == "older" else 2) * N


def piled(n, N):
    """Last blocks never named a newer output, so six are stored. Honest coordinators ask once, on the newest, and cheaters ask on each."""
    ms = serving(n, N)
    S, outs = tuple(range(1, quorum(range(N)) + 1)), [(n.out, n.posts)]
    for e in range(2, 7):
        out, posts = lay(n, ms, n.s1, n.out["rho"], n.out["t"], (), e)
        outs.append((out, {j: posts[m.vk] for j, m in enumerate(ms, 1)}))
    [want(n, m, ms[0], S, 7, output=H("output", out), posts={i: posts[i] for i in S}) for out, posts in outs for m in ms if m.corrupt or out is outs[-1][0]]
    return n.starts > 2 * N


def passed(n, N):
    """The output of the committee was passed over, and its members have formed the next one, of which they hold no share. True if a batch on their own output fails."""
    ms = serving(n, N)
    out = lay(n, machines(n, N, (), Signer, "c"), n.s1, n.out["rho"], n.out["t"], (), 2)[0]
    for m in ms:
        m.force, m.store["outputs"][H("output", out)] = H("older"), dict(out=out, number=2, share=None)
    return prepare(n, ms, by=ms[0])[2] is not True


def spent(n, N):
    """A cheater names its own link key and the name of an honest coordinator, whose request then comes too late."""
    ms = serving(n, N)
    S = tuple(range(1, quorum(range(N)) + 1))
    want(n, ms[1], ms[0], S, 6, link=ms[2].vk)
    return want(n, ms[2], ms[0], S, 6, b"m") is None


def old_post(n, N):
    """A cheater sits in two stored outputs and signs its post of the older one on the newer one."""
    ms = serving(n, N)
    old = ms[1].store["outputs"][H("output", n.out)]
    n.out, posts = lay(n, ms, n.s1, n.out["rho"], n.out["t"], (), 2)
    n.posts = {j: posts[m.vk] for j, m in enumerate(ms, 1)} | {2: sealed(ms[1], n.out, old["post"])}
    ms[1].lie = dict(share=(old["share"], old["opening"]))
    return spend(n, ms)


def forged(n, N, how):
    """All pair keys of place 1 are revealed, so anyone proves another post for it. An honest coordinator asks a set of honest parties."""
    ms = serving(n, N, [1])
    S, p, o = tuple(j for j in range(1, N + 1) if not ms[j - 1].corrupt), n.posts[1], H("fresh")
    val, opening = n.coms[p["vals"]["coms"][0]]
    com = n.commit(val, o)
    other = dict(p, com=com, proof=n.prove(follows, (com, p["vals"]), (val, o, [(val, opening)])))
    posts = ms[2].collect(output=H("output", n.out), offered=[(1, other)] + [(j, n.posts[j]) for j in S])
    done = prepare(n, ms, S, by=ms[2], posts=posts)[2]
    return done is not True if how == "stall" else any(r == "proof of the key step" for _, _, r in n.refused)


def other_mask(n, N, how):
    """A cheater commits to another mask of the key."""
    ms = serving(n, N)
    ms[1].lie = dict(hide=lambda c: vec([1, -(c or 5) if how == "coin" else 0]), **({"row": True} if how == "row" else {}))
    return spend(n, ms)


def other_matrix(n, N):
    """The name of the epoch gives the hash of a made-up output, which no honest party has stored."""
    ms = serving(n, N)
    out = dict(n.out, rho=b"another")
    for m in ms:
        m.force = H("output", out)
    n.posts = {j: sealed(m, out, n.posts[j]) if m.corrupt else n.posts[j] for j, m in enumerate(ms, 1)}
    return spend(n, ms, output=H("output", out), out=out)


def on_first(n, N):
    """A batch on shares of degree f, in an output that is marked as the first."""
    ms = serving(n, N)
    coef = [n.s1] + [n.stream(n.rng.bytes(32), 1, "low") for _ in range(faults(ms))]
    held = {j: (value(coef, j), m.fresh()) for j, m in enumerate(ms, 1)}
    vals = {j: dict(dealers=[1], coms=[n.commit(*w)], offsets=[w[0] * 0]) for j, w in held.items()}
    n.posts = {j: dict(vals=v, com=v["coms"][0], proof=n.prove(follows, (v["coms"][0], v), held[j] + ([held[j]],))) for j, v in vals.items()}
    n.out = dict(n.out, first=True, digests=[H("values", v) for v in vals.values()])
    n.posts, n.forms = {j: sealed(m, n.out, n.posts[j]) for j, m in enumerate(ms, 1)}, [n.out["t"][0]]
    for j, m in enumerate(ms, 1):
        m.store["outputs"] = {H("output", n.out): dict(out=n.out, share=held[j][0], opening=held[j][1], post=n.posts[j])}
    return spend(n, ms)


def few(n, N, how):
    """A set with one honest member."""
    ms = serving(n, N, outer(N), faults(range(N)) if how == "strangers" else 0)
    c = [place(ms[0].wider, m.vk) for m in bad(ms)]
    if how == "strangers":
        for m in ms[N:]:
            m.lie = dict(share=(bad(ms)[0].store["outputs"][H("output", n.out)]["share"], bad(ms)[0].store["outputs"][H("output", n.out)]["opening"]))
            n.posts[ms.index(m) + 1] = sealed(m, n.out, n.posts[ms.index(m) + 1])
    ms[0].list = [ms[0].serving]
    return spend(n, ms, S=sorted([1] + c + c[:1] * (quorum(range(N)) - 1 - len(c) if how == "repeat" else 0)), hook=mend_bare(ms))


def shifted(n, N, how):
    """A cheater brings a commitment to another share, or a false value in the key step."""
    ms = serving(n, N)
    c = bad(ms)[0]
    own, o, j = c.store["outputs"][H("output", n.out)], c.fresh(), 2
    share = own["share"] + 1
    com, vals = n.commit(share, o), dict(dealers=[1], coms=[n.commit(share, o)], offsets=[share * 0])
    if how == "listed":
        c.lie = dict(listed=1)
    else:
        c.lie, n.posts[j] = dict(share=(share, o)), sealed(c, n.out, dict(vals=vals, com=com, proof=n.prove(follows, (com, vals), (share, o, [(share, o)]))) if how == "values" else dict(own["post"], com=com))
    return spend(n, ms)


def products(msgs): return all(isinstance(x.get("entry"), list) and "terms" in x for x in msgs.values())


def false_product(n, N, how):
    ms = serving(n, N)
    ms[0].list = [ms[0].serving]
    return spend(n, ms, hook=shifting(ms, how, products, 2 * A + 1))


def opened_run(n, N, how):
    """One honest member runs the key step, and the others open their seeds. Or a later batch fails and opens."""
    ms = serving(n, N, outer(N))
    if how == "later":
        prepare(n, ms)
        who, tag, _ = prepare(n, ms, run=7, stop=4)
        n.show([m.exit(tag=tag) for m in who.values()])
        return won(n, ms)
    who, tag, msgs = prepare(n, ms, stop=10 if how == "early" else 11)
    rep, h = dict(entries={j: x["entry"] for j, x in msgs.items()}, sums=None, parts={}), who[1]
    if how == "early":
        sig = h.reply(tag=tag, link=tag[0], **rep)
        rep["entries"] = {j: sig["entry"] if j == 1 else b"none" for j in msgs}
    n.show([h.reply(tag=tag, link=tag[0], **rep), [m.exit(tag=tag) for m in who.values() if m is not h]])
    return won(n, ms)


def read_pool(n, N):
    """A pool signs, and the adversary then reads the store and the memory of one honest member, but for its identity key."""
    ms = serving(n, N)
    who, tag, done = prepare(n, ms)
    [sign(n, who, tag, k) for k in range(A)]
    ms[0].expose(), n.show(ms[0].mem[tag].memory())
    return done is True and won(n, ms)


def session(n, N, how):
    """Moves in signing: two challenges, split messages, other pad seeds, and blocks that are not final."""
    ms = serving(n, N, early=how in ("never", "rival"))
    who, tag, _ = prepare(n, ms)
    for k in range(A):
        if how == "twice":
            sign(n, who, tag, k, last=False), sign(n, who, tag, k, lambda j: dict(height=4), last=False)
        elif how == "split":
            sign(n, who, tag, k, lambda j: dict(height=j))
        elif how == "seeds":
            sign(n, who, tag, k, change=lambda seeds: seeds | {2: n.show(H("chosen after", seeds))})
        else:
            sign(n, who, tag, k, lambda j: dict(height=3 if how == "rival" else 40, header=b"rival"))
    return won(n, ms) or any(header == b"rival" for _, header in n.signed)


def swapped(n, N, how):
    """The network changes a part, or a dealer bends values that no product reads."""
    ms = serving(n, N)

    def hook(k, msgs, rep, j):
        if k == 3 and how == "part":
            rep["parts"] = {i: v + vec([0, 0, 0, 1] + [0] * (len(v) - 4)) for i, v in rep["parts"].items()}
        return rep
    if how == "bent":
        ms[1].lie = dict(dealt={j: vec([0, 0, 0, 1] + [0] * 12) for j in range(1, 8)})
    return spend(n, ms, S=(1, 2, 3, 4, 6) if N == 7 else None, hook=hook)


def stand_in(n, N):
    """A machine of the adversary plays an honest member, with no identity key."""
    ms = serving(n, N, outer(N), 1)
    x = ms[N]
    x.vk, x.lie = ms[2].vk, dict(share=(vec([0]), b"o"))
    ms[2], x.wider = x, ms[0].serving
    return spend(n, ms[:N])


def seven(play, *a): return [lambda n: play(n, 7, *a)]


TABLE = (("coordinator", "the coordinator serves in this epoch: more batches than the proof counts", sizes(counted, "strangers")), ("run reached", "the run is reached: the same", sizes(counted, "ahead")),
         ("run once", "one batch for output, coordinator and run: the same", sizes(counted, "again")), ("run above start", "the run lies above the start: the same", sizes(counted, "restart")),
         ("run in the epoch", "the run lies in the epoch of the node: the same, over three outputs", sizes(counted, "older")), ("in force or newest", "the output is in force or the newest: the same, over six outputs", sizes(piled)), ("link key", "a batch, the link key stands on the list: a cheater spends the run of another", sizes(spent)),
         ("newest with a share", "the newest output that it has stored with a share: an honest coordinator loses its run", sizes(passed)),
         ("signed post", "the signature on a post: an honest coordinator loses its run", sizes(forged, "stall")), ("signature covers the post", "it covers all fields: the same", sizes(forged, "stall")), ("signed post, own post", "this signature and the own post: an honest party fails the key step", sizes(forged, "named")),
         ("post of this output", "a post counts under the output of the request: a response leaves under a false test", sizes(old_post)), ("rows on masks", "the row on masks: the same", sizes(other_mask, "mask")),
         ("proof holds the row", "the proof of the key step holds this row: the same", sizes(other_mask, "row")), ("rows after the commitments", "its coin follows the commitments: the same", sizes(other_mask, "coin")),
         ("stored output, signed post", "the output is stored, and posts are signed on it: the key shows under two matrices", sizes(other_matrix)), ("set size", "T members in a batch: the key shows, or a response leaves under a false test", sizes(few, "short")),
         ("set once", "each member once in a batch: the same", sizes(few, "repeat")), ("set inside, post digest", "members are parties of the output, in the set and in posts: the same", sizes(few, "strangers")),
         ("post digest", "the values of a post give the digest: a response leaves under a false test", sizes(shifted, "values")), ("post proof", "the proof of a post: the same", sizes(shifted, "commitment")),
         ("proof of the key step", "the proof of the key step: the same", sizes(shifted, "listed")), ("bare product", "a batch, the three values meet: the same", sizes(false_product, "product")),
         ("bare degree", "a batch, bare points have degree f: the same", sizes(false_product, "degree")), ("own entry", "a batch, the own entry stands: the same", sizes(false_product, "own")),
         ("coin after", "a batch, the coin follows the sums: the same", sizes(false_product, "coin")), ("extract", "T - f values from T dealers: the key shows", sizes(plain_run)),
         ("zero in openings", "zeros in openings: the same", sizes(plain_run)), ("mask of the check", "masks of the check: the same", sizes(plain_run)), ("ring distance", "pads up to the distance on the ring: the same", seven(plain_run, None, (1, 2, 3, 5, 6))),
         ("zero on the mask of the key", "a zero on the mask of the key: the same, beside revealed shares", sizes(plain_run, inner)), ("zero in the move", "a zero in the move: the same", sizes(plain_run, outer)),
         ("zero on kept shares", "zeros on other kept shares: the same, on split messages", sizes(session, "split")), ("all signatures", "the key step follows all signatures: the key shows", sizes(opened_run, "early")),
         ("first signed, all signatures", "signatures on first messages and on the view: the same", sizes(stand_in)), ("no exit after signing, erasure at the commit", "a batch, no exit after the signature, and the erasure in the commit round: the same", sizes(opened_run, "late")),
         ("erasure at the commit", "a batch, the erasure in the commit round: the same, from one read of a member", sizes(read_pool)), ("fresh pair seeds", "pair seeds of this run: the same", sizes(opened_run, "later")),
         ("attempt once", "each stage once: the same", sizes(session, "twice")), ("pad seeds", "pad seeds meet their hashes: a response on a commitment that was moved after the honest seeds", sizes(session, "seeds")),
         ("approved", "approval of a final block: a block that is not final is signed", sizes(session, "open")), ("final in round 3", "early sessions wait for finality: the same", sizes(session, "never")),
         ("block of round 1", "the final block is that of round 1: the same", sizes(session, "rival")))
IDLE = (("not first", "the bar on the first output in a batch", sizes(on_first)), ("set inside", "parties of the output in the set alone", sizes(few, "strangers")), ("own post", "the test of the own post alone", sizes(forged, "named") + sizes(forged, "stall")), ("stored output", "the stored output alone", sizes(other_matrix)),
        ("no exit after signing", "the bar on an exit alone, in a batch", sizes(opened_run, "late")), ("first signed", "signatures on first messages alone", sizes(stand_in)), ("part digest", "digests of parts", seven(swapped, "part")), ("fourth value", "the fourth bare value", seven(swapped, "bent")),
        ("part digest, fourth value", "both tests on dealt values", seven(swapped, "part")))

if __name__ == "__main__":
    main([("Tables B and D", KG.TABLE + TABLE, KG.IDLE + IDLE, [honest_launch(4), honest_launch(7), honest_launch(4, True), honest_launch(7, True), honest_pool(4), honest_pool(7), honest_pool(4, True), honest_pool(7, True), honest_image(4), honest_image(7), honest_passed(4), honest_passed(7)])], Posts)
