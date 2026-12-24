"""Plays on Tables B, E and F of specs/moulin-tracked.md: batches, sessions and blame."""
from _moulin_tracked_inputs_plays import *


def batch(net, N, T, C, how):
    """A shift on the key enters u and Gamma under true MACs, or the MAC key or the masks show. True if an honest response opens on false values, or the key shows."""
    K, L = Group(net, N, T, C).born(), net.L
    g, c, tweak = L.ns, min(C), {}
    G = lambda x: bump(x, g, 99)
    flat = lambda s: G(np.zeros(L.ns + L.ng))
    def false(f):
        """It commits to its masks plus a vector, takes the key step on them, and computes on its true masks."""
        def four(m, s):
            s.false = s.b["masks"]
            s.b["masks"] = dict(s.false, r=(s.false["r"] - f(s)) % P)
            return m
        return dict(masks=lambda m, s: dict(m, r=(m["r"] + f(s)) % P), message_4=four, key_step=lambda e, s: dict(e, ks=(e["ks"] - s.false["r"] + s.b["masks"]["r"]) % P), witness=lambda w, s: dict(w, m=s.false))
    def other(e, s):      # a second commitment, made after the rows
        s.false = dict(s.b["masks"], r=(s.b["masks"]["r"] + kernel(s.rows())) % P)
        return dict(e, ks=(e["ks"] - kernel(s.rows())) % P, masks=com(s.false, s.ops["masks"]))
    step_ = lambda e, s: dict(e, ks=bump(e["ks"], g, 99 * s.par["g"][0] ** 2 * weight(s.S, s.i, P) % P))
    known = lambda s: H("coin", s.run, [s.shares[0] if j == s.i else K.shares[j] for j in s.S])
    lies = dict(five=false(flat), sum=dict(false(flat), five=lambda x, s: (x + dot(s.rows(), flat(s))) % P), early=false(lambda s: kernel(draw(P, (L.rows, L.ns + L.ng), s.views[3]))),
                digest=dict(key_step=other, witness=lambda w, s: dict(w, m=s.false)), step=dict(key_step=step_), long=dict(key_step=step_, witness=lambda w, s: dict(w, a=G(w["a"]), kseed=LONG)),
                key=dict(key_step=lambda e, s: dict(step_(e, s), key=com_key(0, G(s.point), s.opening)), witness=lambda w, s: dict(w, a=G(w["a"]))),
                entry=false(lambda s: kernel(draw(P, (L.rows, L.ns + L.ng), known(s)))))
    if how == "entry":      # the coordinator puts shares of its own in the place of honest ones, with their hashes
        K.shares = {j: net.rng.bytes(48) for j in K.hosts}
        swap = lambda r, f: dict(r, entries={j: e if j == c else f(j, e) for j, e in r["entries"].items()})
        tweak = dict(r5=lambda r, _: swap(r, lambda j, e: dict(e, share=K.shares[j])), r2=lambda r, _: swap(r, lambda j, e: dict(e, coins=[H("coin", l.run, 0, j, K.shares[j])])))
    K.lie(**lies.get(how, {}))
    if how == "coin":      # the share of a cheater is picked after the honest ones
        def last(n, M):
            while n == 5 and all(m and "entry" in m for m in M.values()) and H("coin", l.run, [M[j]["entry"]["share"] for j in l.S])[0]:
                M[c]["entry"]["share"] = net.rng.bytes(48)
        l = K.lead(fill=last)
        return K.batch(l) and l.who[K.good[0]].coin(5)[0] == 0 and signs(K, l)
    if how == "adds":
        tweak = dict(r12=lambda r, _: edit(r, "ks", lambda _: G(add(e["ks"] for e in r["entries"].values()))))
    if how in ("probe", "unproved", "fitted"):
        tweak = dict(r2=lambda r, _: edit(r, "h", bump))
    if how in ("unproved", "fitted"):      # a cheater lists last, so that the listed values meet the totals, with no proof or with a proof on its true secrets
        def fit(n, M):
            if n == 7 and all(m and "entry" in m for m in M.values()):
                x = reduce(xor, (m["entry"]["listed"] for j, m in M.items() if j != c), l.totals())
                K.lie(c, listed=lambda *_: x)
                M[c]["entry"].update(l.who[c].engine_proof() if how == "fitted" else dict(listed=x, engine=net.rng.bytes(32)))
        tweak["fill"] = fit
    if how == "product":
        tweak = dict(r3=lambda r, _: edit(r, "kp", lambda x: (x - I([1, 0, 0])) % P))
    if how == "bits":
        tweak = dict(r3=lambda r, _: edit(r, "bits", lambda b: b + 1))
    if how == "split":
        tweak = dict(e5=lambda r, j: edit(r, "d", lambda d: bump(d, 0, 2 ** 21, Q)) if j == K.good[0] else r)
    if how in ("total", "rush"):
        tweak = dict(r7=lambda r, _: edit(r, "Y", bump))
        def fill(n, M):
            if n == 9 and all(m and "entry" in m for m in M.values()):
                l.D = -add(m["entry"]["values"] for m in M.values())[0, 0] % P
                if how == "rush":
                    M[c]["entry"]["values"] = (M[c]["entry"]["values"] - add(m["entry"]["values"] for m in M.values())) % P
        tweak["fill"] = fill
    l = K.lead(**tweak)
    if not K.batch(l, tuple(K.hosts) if how == "split" else None):
        return False
    if how in ("probe", "unproved", "fitted"):
        seeds = {j: l.M[3][j]["lead"]["square"] if j not in C else l.who[j].was for j in l.S}
        return K.is_key(l.ds[:g] + add(draw(P, g, x, "rs") for x in seeds.values()))
    return K.bent(l, (lambda r, x: dict(v=(x["v"] + P // 3) % P, vh=(x["vh"] + times(l.D, P // 3)) % P) if r == 3 else x) if how in ("total", "rush") else lambda r, x: x)


def shown(net, N, T, C, how):
    """A label key, a piece or a response of an honest party shows. True if a rejected response opens, or the key follows."""
    K, L = Group(net, N, T, C).born(), net.L
    l, a = K.batch(K.lead()), K.good[0]
    true_z = lambda att, z: same(z % Q, l.who[a].made[att])
    unseal = lambda key: (l.last[3][a]["z"] - draw(Q, L.n1, "seal", l.last["sid"], a, key % P)) % Q
    ask = lambda att, body: {j: m and net.proofs[m["proof"]][2] for j, m in l.each(att, 4, body).items()}
    for e, att in enumerate(l.live()):
        out = l.session(att, MSG)
        if how == "piece" and isinstance(out, bytes):
            for k, seed in l.M[4][a]["lead"]["audit"].items():
                y = piece(L, l.par, l.group["rho"], l.run, a, k, seed, l.views[2])["body"]["y"][:L.n1]
                if with_others(K, l, a, divide(L, l.last["z"][a] - y, l.last["pick"]["c"]), 1):
                    return True
        if how == "again" and isinstance(out, bytes):
            K.name(K.data["name"], b"second")
            first = l.last
            l.session(att, b"second")
            if 3 in l.last and all(l.last[3].values()):
                return with_others(K, l, a, divide(L, first["z"][a] - unseal(first["l"][a]), first["pick"]["c"] - l.last["pick"]["c"]), 1)
        if out != "rejected":
            continue
        t, Y = l.last, l.R[7]["sums"]["Y"][e]
        rows = add(l.M[7][j]["to"][a][e] for j in l.S)
        if how == "sent" and true_z(att, unseal(t["l"][a] + times(rows[0], pow(int(Y[6]), -1, P)))):
            return True
        if how == "asked":
            v = ask(att, dict(kind="response", label=t["l"][a]))[a]
            return bool(v) and true_z(att, v["z"])
        if how == "proved":
            v = ask(att, dict(kind="label", index=a))[a]
            return v["tagrows"] is not None and true_z(att, unseal(t["l"][a] + times((rows + v["tagrows"])[0], pow(int(Y[6]), -1, P))))
        if how == "totals":
            v = ask(att, dict(kind="label", index=a, v=t["in"]["v"], vh=bump(t["in"]["vh"])))
            db, dl = add(x["b"] for x in v.values()) - t["b"], add(x["l"] for x in v.values()) - t["l"][a]
            return db.any() and true_z(att, unseal(t["l"][a] + over(dl % P, np.r_[db % P, 0, 0])))


def steer(net, N, T, C, how):
    """The message, the commitment or the challenge is set by the coordinator."""
    K, L = Group(net, N, T, C).born(), net.L
    l, c = K.batch(K.lead(), tuple(K.hosts) if how == "split" else None), min(C)
    mu = lambda m: L.mu(L.public(l.group["rho"], l.group["t"]), b"", m)
    if how == "message":
        return signs(K, l, b"never approved")
    if how == "mu":
        return signs(K, l, hook=lambda r, x: dict(x, mu=mu(b"never approved")) if r == 1 else mu(b"never approved") if r == "mu" else x) and l.who[K.good[0]].mu == mu(b"never approved")
    if how == "range":
        return K.bent(l, lambda r, x: dict(x, v=x["v"] + P // 3 + P) if r == 3 else x)
    if how == "split":      # two honest parties are shown two approved messages
        K.name(K.data["name"], b"second")
        return any(l.session(a, MSG, hook=lambda r, x: (lambda j: dict(x, msg=b"second" if j == K.good[0] else MSG)) if r == 1 else x) and l.last.get("z") for a in l.live())
    a = l.live()[0]
    d, want = l.R[5]["sums"]["d"][0], L.pick(l.group["rho"], b"mine", np.zeros(L.ns - L.n1, np.int64))
    w = lambda seeds: (d - add((draw(Q, len(d), x, l.run, j) for j, x in seeds.items()), Q)) % Q
    def hook(r, x):
        while how == "seed" and r == "seeds" and L.pick(l.group["rho"], mu(MSG), w(x))["ct"][0]:
            x[c] = net.rng.bytes(48)
        if r == 2:
            return dict(x, d=(d - w(x["seeds"])) % Q) if how == "d" else dict(x, pick=want) if how == "pick" else x
        return x
    l.session(a, MSG, hook=hook)
    got = l.who[K.good[0]].att[a].get("pick")
    return got is not None and (got["ct"][0] == 0 if how == "seed" else got["ct"] == (want if how == "pick" else L.pick(l.group["rho"], mu(MSG), 0 * d))["ct"])


def uploads(net, N, T, C, how):
    """Beside an honest coordinator, a cheater lists a commitment of the engine that opens to nothing, or to other secrets than it computes on. True if the batch fails, the cheater is identified or silent, and no honest party is identified."""
    K, c = Group(net, N, T, C).born(), max(C)
    up = net.rng.bytes(32) if how == "none" else net.upload(b"x", b"salt")
    lies = dict(message_2=lambda m, s: dict(m, entry=dict(m["entry"], up=up)))
    lies |= {} if how == "none" else dict(engine_witness=lambda w, s: b"x")      # it proves on the other secrets, and lists values of the true ones
    lies |= dict(listed=lambda x, s: listing(b"x", up)) if how == "both" else {}      # or values of the other ones, which the replay finds
    l = K.lie(c, **lies).lead(False)
    return not K.batch(l) and not K.escaped(l) and not K.framed(l)


def blame(net, N, T, C, how):
    """A cheater beside an honest coordinator. True if an honest party is identified, or an attempt is spoiled and no cheater is identified or silent.
    Under all rules each of the two counts. With a rule dropped, only the one counts that the row names."""
    K, L = Group(net, N, T, C).born(), net.L
    a, c = K.good[0], max(C)
    kp, far = L.cells + 6, lambda y: bump(y, 0, 2 ** 22, Q)
    up = lambda d, i, f: {**d, i: f(d[i])}
    def false(x, s):
        body = dict(x["body"], y=far(x["body"]["y"]))
        return dict(x, body=body, com=com(body, x["op"]), d=(x["d"] + L.image(s.group["rho"], far(0 * body["y"]))) % Q)
    def anew(x, s):      # tags that fit the rows and another label, under a new commitment
        t = next(t for t in s.att.values() if t["stage"] == 3)
        t["tags"]["g"][a][:L.nf, 0] = (t["tags"]["g"][a][:L.nf, 0] + kernel(t["rows"][2][:, :L.nf][:, L.cells:]) @ np.eye(L.nf, dtype=np.int64)[L.cells:]) % P
        t["coms"]["tags"] = com(t["tags"], t["ops"]["tags"])
        return s.labels_on(t, s.last_in["v"], s.last_in["vh"])
    def moved_(att, s):      # it moves, lists and computes on another vector than the piece holds
        for t in att.values():
            t["real"] = t["piece"]["body"]
            t["piece"] = dict(t["piece"], body=dict(t["real"], p=bump(t["real"]["p"], 0, 10 * 2 ** 22)))
        return att
    def true_rows(at_, by): return lambda x, s: (x - by * np.r_[[0] * at_[0], s.rows6(next(b for b, t in s.att.items() if "listed" not in t))[at_[1]][:, at_[2]], [0] * (11 - at_[0] - (5 if at_[1] == 2 else 3))]) % P
    def true_tags(x, s):
        r = s.rows6(next(b for b, t in s.att.items() if "toward" not in t))[2][:, kp]
        return up(x, a, lambda y: (y - np.outer(r, [1, 0, 0, 0, 0])) % P)
    def true_check(x, s): return dict(x, values=(x["values"] - I([np.r_[np.zeros((3, 3), np.int64), np.outer(t["rows"][1][:, 0], [1, 0, 0])] for t in s.att.values()])) % P)
    def keep_check(m, s):
        for t, x in zip(s.att.values(), s.check["values"]):
            t["check"] = x
        return m
    lies = dict(audit=dict(pieces=lambda ps, s: [false(x, s) for x in ps]), swap=dict(attempts=lambda att, s: {b: dict(t, piece=false(t["piece"], s)) for b, t in att.items()}),
                offset=dict(message_4=lambda m, s: dict(m, add=up(m["add"], "K%d" % a, bump))), seed=dict(round_1=lambda m, s: dict(sd=bytes(48))),
                digests=dict(labels=anew), forms=dict(round_3=lambda m, s: dict(m, l=up(m["l"], a, bump))), labels=dict(labels=lambda x, s: x[:3] + (up(x[3], a, bump),)),
                f=dict(tags=lambda t, s: dict(t, f=bump(t["f"], kp, -1)), rows=true_rows((6, 2, kp), -1), round_3=lambda m, s: dict(m, l=up(m["l"], c, bump))),
                tags=dict(tags=lambda t, s: dict(t, g=up(t["g"], a, lambda g: bump(g, 5 * kp))), tag_rows=true_tags),
                v=dict(v=lambda x, s: ((x[0] + 1) % P, x[1])), six=dict(values=lambda v, s: dict(v, er=bump(v["er"])), rows=true_rows((3, 1, 0), 1)),
                check=dict(values=lambda v, s: dict(v, Mer=bump(v["Mer"])), check=true_check, message_9=keep_check),
                fits=dict(attempts=moved_, witness=lambda w, s: dict(w, piece=s.real) if "kseed" in w and "piece" in w else w), z=dict(z=lambda z, s: far(z)),
                end=dict(round_2=lambda m, s: dict(end=True)), equal=dict(message_5=lambda m, s: dict(m, lead=dict(m["lead"], labels={b: (x[1], x[1]) for b, x in m["lead"]["labels"].items()}))))
    K.lie(c, **lies[how])
    l = K.lead(False)
    frame = how in ("offset", "digests", "forms", "labels", "f", "tags")
    won = lambda: K.framed(l) or K.escaped(l) if not net.drop or how == "equal" else K.framed(l) if frame else K.escaped(l)
    if not K.batch(l):
        return won()
    return any(l.session(b, MSG) in ("spoiled", "silent", "named") and won() for b in l.live() if not l.named)


def astray(net, N, T, C, how):
    """Beside an honest coordinator, the network hands on an answer from an earlier attempt, or an application hands over another approved message."""
    K = Group(net, N, T, C).born()
    l, a, old = K.batch(K.lead(False)), K.good[0], []
    if how == "replay":
        l.up = lambda j, f: (old.append(f) or old[0]) if j == a and f and "sd" in f["body"] else f
    else:
        K.name(K.data["name"], b"second")
        K.hosts[a].handed = (b"", b"second")
    [l.session(b, MSG) for b in l.live() if not l.named]
    return K.framed(l)


def dodge(net, N, T, C, how):
    """A maker of false pieces exits on the picks, while a second cheater draws a direct finding. The pieces are changed and the exit is true, or pieces and exit
    come from a second seed, drawn after the seeds of the pieces were hashed. True if the maker is neither identified nor silent, and has not withheld its audit."""
    K = Group(net, N, T, C).born()
    (c, d), second = sorted(C), net.rng.bytes(48)
    made = dict(changed=lambda ps, s: [dict(x, d=bump(x["d"], m=Q)) for x in ps],
                second=lambda ps, s: [piece(s.L, s.par, s.group["rho"], s.run, s.i, k, F(second, s.run, "piece", k), s.views[2]) for k in range(len(ps))])[how]
    K.lie(c, pieces=made).lie(d, message_4=lambda m, s: dict(m, add={a: x + P for a, x in m["add"].items()}))
    l = K.lead(False)
    def up(j, f):
        b = dict(exit=l.who[j].open if how == "changed" else second, last=3, complaint=True)
        return dict(f, body=b, tag=H(l.link[j], "up", f["n"], b)) if j == c and f and (f["n"] == 3 or how == "second" and "exit" in f["body"]) else f
    l.up = up
    return not K.batch(l) and 3 in l.log[c] and c not in l.named | l.silent | l.withheld


def zero_copy(net, N, T, C):
    """A false sum of the engine shows a share of a label key, and the copy of its owner is set to zero."""
    K = Group(net, N, T, C).born()
    a = K.good[0]
    def four(r, _):
        name = "K%d" % a
        l.known = add(draw(P, 5, l.M[3][j]["lead"]["square"] if j == a else l.who[j].was, name) for j in l.S)
        return edit(r, name, lambda x: (x - l.known) % P)
    seven = lambda r, j: dict(r, mine=(r["mine"] - times(r["sums"]["Y"][:, 6:, None], l.known)) % P) if j == a else r
    l = K.lead(r2=lambda r, _: edit(r, "h", bump), r4=four, e7=seven)
    for att in l.live() if K.batch(l) else ():      # the owner encrypts under its reject label
        l.session(att, MSG)
        if a in l.last.get("z", ()) and not K.truth(l, att)[1]:
            return True
