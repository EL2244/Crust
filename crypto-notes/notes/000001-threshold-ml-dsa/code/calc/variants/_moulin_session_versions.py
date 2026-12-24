"""Plays for moulin_session_keys_inputs.py that use versions of a stored share, or that search on dealt points. Each version comes from version(), which fits the lists and check shares of a copy."""
from _moulin_session_lead import *


def again(b, h, j, share, string, upto):
    """A restart of party j on an old string and a chosen version, on the recorded replies of batch b. It gives the process and its last message."""
    h.disk["shares"][b.task["name"]], h.next = share, string
    p = h.proc()
    p.start(task=b.task)
    for x in STEPS["batch"][:b.until(upto)]:
        out = getattr(p, x)(**b.reply(x, j))
    return p, h.net.show(out)


def solve(columns, target):
    """Factors of the columns that give target modulo P, or None."""
    rows, free, at = [[int(c[t]) for c in columns] + [int(target[t])] for t in range(3)], [0, 1, 2], {}
    for c in range(len(columns)):
        t = next((t for t in free if rows[t][c]), None)
        if t is not None:
            free.remove(t)
            at[c], inv = t, pow(rows[t][c], -1, P)
            rows[t] = [v * inv % P for v in rows[t]]
            rows = [x if u == t else [(v - x[c] * w) % P for v, w in zip(x, rows[t])] for u, x in enumerate(rows)]
    return None if any(rows[t][-1] for t in free) else [rows[at[c]][-1] if c in at else 0 for c in range(len(columns))]


def reach(size, rank, call="seed", cw=None):
    """The hidden slots of a call that go to this rank, each with the element by which a change of 1 moves the check share."""
    own = mine(rank, size, ROWS[call])
    return [((l, i), fmul(a, unit(l))) for i, a in enumerate(factors(call, cw)) for l in range(3) if own[l, i]]


def version(net, g, early, cts={}, zero=(), eps=NONE, fits=("nine", "list", "open"), seek=None):
    """A copy of early, a process after round 1 or 2 of the key session g, runs on the recorded replies of g and on an image of its disk with no share under this name.
    It takes the ciphertexts cts, points 0 from the senders in zero, and the shift eps modulo q. Where its entry in a list differs from the recorded one, a further copy takes
    dealt blinds or hidden slots that are shifted by the difference. If its slots do not reach the difference, seek may give other ciphertexts.
    It gives the record that is stored under the name of g, or None."""
    me, h, name = early.me, early.h, g.name()
    steps, image = g.steps(me), h.disk["shares"]
    move = {"nine": arr([0] * (n + BL)), "list": np.append(eps, [0] * 3), **{c: np.zeros((3, count), object) for c, count in ROWS.items()}}
    got = None
    for _ in range(len(fits) + 3):
        x, out, h.disk["shares"] = twin(early), None, {}
        for step in steps[early.m["stage"]:]:
            msg = g.reply(step, me)
            if step == "keyed":
                msg["cts"] = {**msg["cts"], **cts}
            if step == "checked":
                dealt = {**msg["dealt"], **{j: x.crypt(j, me) if x.tool(j, "encrypt")[0] in net.close() else [0 * v for v in msg["dealt"][j]] for j in zero}}
                msg["dealt"] = {**dealt, max(dealt): [(v + move[f]) % m for v, f, m in zip(dealt[max(dealt)], ("nine", "list"), (P, q))]}
            if step == "listed" and not x.new:
                msg["slots"] = {c: (v + move[c]) % P for c, v in msg["slots"].items()}
            if step.startswith("opened") and not x.new and "open" in fits:
                msg["coms"], dg = {**msg["coms"], me: out["com"]}, x.m["dg"]
            out = feed(net, x, step, msg)
            if not isinstance(out, dict):
                break
            true = g.out[SENT.get(step, step)][me]
            off = [f for f in fits if f in out and not same(out[f], true[f])]
            if off == ["open"]:
                own = reach(len(g.S), g.S.index(me), step[7:], weights(H("sid", g.task, g.out[0]), g.reply("commit-seed", me)["y"]))
                by = solve([d for _, d in own], (true["open"][1] - out["open"][1]) % P)
                for ((l, i), _), v in zip(own, by or ()):
                    move[step[7:]][l, i] += v
                if by is None:
                    cts, seek = seek and seek(dg, (true["open"][1] - out["open"][1]) % P), None
                out = out if cts is not None else None
                break
            if off:
                move[off[0]][n:] += true[off[0]] - out[off[0]]
                break
        if not isinstance(out, dict):
            got = h.disk["shares"].get(name)
            break
    h.disk["shares"] = image
    return got


def shifted(net, N=3, bad=(), other=None, fits=("nine", "list", "open"), move=False):
    """After a key generation or resharing, a copy of receiver 1 takes a shift modulo q, and a changed ciphertext from the party other, whose disk was read. Peers that are not in bad stand.
    True if it stores a record under the name of the true share that differs from it, also in the stored key to other if the share holds one."""
    hosts = committee(net, N, N, "AB", bad)
    g = Run(net, "keygen", hosts, list(hosts))
    if move:
        g = Run(net, "move", hosts, list(hosts), g.upto(4).name(), committee(net, N, N, "AB"))
    early = twin(g.upto(1).p[129 if move else 1])
    true, others = early.h.disk["shares"][g.upto(5).name()], [other] if other else []
    [g.p[j].h.read() for j in others]
    got = version(net, g, early, made(net, early.h.ek, others), [j for j in others if j < 128], arr([1] * n), fits)
    return got is not None and not same(got["sq"], true["sq"]) and all(got["keys"][j % 128] != true["keys"][j % 128] for j in others if (j > 128) == move)


def sought(net, size=2 ** 14):
    """Key generation at 6 of 6. Signers 2 to 5 are read, and signer 6 stands. The hidden slots of signer 1, at rank 0, reach coordinates 0 and 2 of its first check share and all of its second.
    The adversary forms the pads of many changed ciphertexts from each of the four by itself, and joins the four lists so that coordinate 1 fits. True if a version is stored."""
    hosts, read = committee(net, 6, 6, "AB"), (2, 3, 4, 5)
    g = Run(net, "keygen", hosts, list(hosts)).upto(1)
    early, ek, sent = twin(g.p[1]), hosts[1].ek, g.out[1][1]["cts"]
    g.upto(4)
    got = {j: net.decaps(hosts[j].read()["dk"], sent[j]) for j in read}
    first = {j: net.show(net.rng.bytes(32)) for j in read}

    def pad(j, seed, dg):
        ctx = g.task["com"], sent[j], H("ct", ek, seed)
        key = xor(prf(got[j], 32, "pair", 1, j, ctx), prf(prf(seed, 32, "ss", ek), 32, "pair", j, 1, ctx))
        return int(vals(key, P, 2, "check", 1, j, dg, H("origin", ctx))[1])

    def near(a, b, target, width=P // 512):
        """All pairs with a + b within width of target modulo P, and their distances."""
        order = np.argsort(b)
        ring, at = np.concatenate([b[order] - P, b[order], b[order] + P]), (target - a) % P
        lo, hi = np.searchsorted(ring, at - width), np.searchsorted(ring, at + width)
        i = np.repeat(np.arange(len(a)), hi - lo)
        k = np.arange(len(i)) - np.repeat(np.cumsum(hi - lo) - (hi - lo), hi - lo) + lo[i]
        return i, order[k % len(b)], ring[k] - at[i]

    def seek(dg, off):
        seeds = {j: [net.rng.bytes(32) for _ in range(size)] for j in read}
        pads = [np.array([pad(j, x, dg) for x in seeds[j]], np.int64) for j in read]
        left, right = near(*pads[:2], 0), near(*pads[2:], (int(off[1]) + sum(pad(j, first[j], dg) for j in read)) % P)
        _, a, b = np.intersect1d(left[2], -right[2], return_indices=True)
        if len(a):
            return {j: net.encaps(ek, net.show(seeds[j][t]))[0] for j, t in zip(read, (left[0][a[0]], left[1][a[0]], right[0][b[0]], right[1][b[0]]))}

    return version(net, g, early, {j: net.encaps(ek, first[j])[0] for j in read}, read, seek=seek if size else None) is not None


def versions(net, bad=()):
    """Versions of one share answer under one pad, before the reads and on true ciphertexts. Bisection shows the piece of signer 1, in 48 restarts."""
    hosts = committee(net, 3, 3, "AB", bad)
    g = Run(net, "keygen", hosts, [1, 2, 3]).upto(2)
    frozen = twin(g.p[1])
    name = g.upto(4).name()
    net.key, true = held(hosts, name, [1, 2, 3]), hosts[1].disk["shares"][name]
    r = Run(net, "batch", hosts, [1, 2, 3], name).upto(5)
    st, sid, W = hosts[1].last, r.p[1].m["sid"], r.first(0, b"m")
    delta, L, z, runs = r.rest(W)[0], lag(1, r.S, q), [], []

    def answer(v, Wx):
        p = again(r, hosts[1], 1, v, st, 5)[0]
        runs.append(p)
        hosts[1].consents.add(("sign", sid, b"m"))
        p.sign1(attempt=0, msg=b"m"), p.sign2(W=Wx)
        return p.sign3(delta=delta)

    for Wx in (W, (W + 1) % P):
        c, base, lo, hi = challenge(b"m", Wx), answer(true, Wx), arr([0] * n), arr([q] * n)
        while (hi - lo > 1).any():
            mid = (lo + hi) // 2
            d = cen(answer(version(net, g, frozen, eps=over((q - mid) % q * pow(L, -1, q) % q, c)), Wx) - base, P)
            up = np.array([x < 0 or m == 0 for x, m in zip(d, mid)])
            lo, hi = arr(np.where(up, mid, lo)), arr(np.where(up, hi, mid))
        z.append((lo, c))
    assert len(runs) == 48
    hosts[1].disk["shares"][name] = true
    r.rest(r.first(1, b"n"))
    disks, piece = reads(hosts, 1), over((z[0][0] - z[1][0]) % q, z[0][1] - z[1][1])
    return H(piece) in net.pads and wins(net, 1, (piece - net.strip(piece) + sum(lag(j, r.S, q) * d["shares"][name]["sq"] for j, d in disks.items())) % q)


def masks(net, how, old=(), mac=None, both=False):
    """A resharing to 2 of 3, where no new party falls. After the reads, copies of two new parties store versions without the points of the signers that were read.
    One copy of signer 1 sends round 2 on changed or true ciphertexts, or waits on true ones beside copies of the new parties. With both it gives: the loading of signer 1 showed, the key showed."""
    net.mac = mac
    hosts, name = world(net, bad=old)
    new = committee(net, 2, 3, "AB")
    r = Run(net, "move", hosts, [1, 2, 3], name, new).upto(1)
    sid, one, x = r.p[1].m["sid"], r.reply(1, 1), twin(r.p[1])
    if how == "waits":
        first, two = posed(net, r, x, r.out[1][1])
        ys = {j: twin(r.p[j]) for j in r.R}
        sent = {j: y.keyed(**dict(r.reply(1, j), **first, cts={**r.reply(1, j)["cts"], **made(net, y.h.ek)})) for j, y in ys.items()} | {1: x.keyed(**dict(one, **first))}
    else:
        Ko = x.keyed(**dict(one, Ka=NONE, Kb=BIG, cts={**one["cts"], **(made(net, hosts[1].ek) if how == "changed" else {})}))
    frozen = {j: twin(r.p[128 + j]) for j in (1, 2)}
    name2 = r.upto(5).name()
    disks = reads(hosts, 1, True, False)
    if how == "waits":
        two, tags = joined(net, x, two, sent[1]), lambda out, j: {a: out[a]["tags"][j] if a in out else bytes(32) for a in r.p if a != j}
        four = {j: feed(net, y, "checked", dict(two, tags=tags(sent, j), dealt=r.hand(2, j, "dealt"))) for j, y in ys.items()}
        feed(net, x, "checked", dict(two, tags=tags(sent, 1)))
        feed(net, x, "listed", dict(r.reply("listed", 1), tags={j: o["tags"][1] for j, o in four.items()}))
        out = feed(net, x, "answered", dict(nine={j: NONE[:BL] for j in r.R}, sums=NONE[:BL]))
        sk = out and escrow(r.out[1][1]["Ub"], r.an(1), challenge(sid, r.reply(2, 1)["pieces"]), out["an"], challenge(sid, two["pieces"]))
    else:
        sk = secret(net, Ko)
    pts = {}
    for j, y in frozen.items():
        true, other = new[j].disk["shares"][name2], version(net, r, y, made(net, new[j].ek), (2, 3))
        b = Run(net, "batch", new, [j, 3], name2).upto(4)
        load = again(b, new[j], j, other, new[j].last, 4)[1]
        new[j].disk["shares"][name2] = true
        pts[j] = (b.out[4][j]["D"] - load["D"]) * pow(lag(j, [j, 3], P), -1, P) % P
    less = r.reply(4, 1)["D"] + sum(lag(j, [1, 2], P) * pts[j] for j in pts)      # the key less the masks of signer 1
    key = sk is not None and wins(net, 0, (less + slots(cen(r.out[1][1]["up"][0] - mul(A, sk), Q1))) % P)
    D = r.out[4][1]["D"]
    return (same((less - sum(lag(j, r.S, P) * d["shares"][name]["sh"] for j, d in disks.items())) % P, (D - zero(*net.pads[H(D)])) % P), key) if both else key


def known(net):
    """After the reads an early copy of signer 1 in the key generation stores a version that the adversary knows. A restart of the batch on it takes the true ciphertext of signer 2."""
    hosts = committee(net, 3, 3, "AB", {3})
    g = Run(net, "keygen", hosts, [1, 2, 3]).upto(1)
    early = twin(g.p[1])
    name = g.upto(4).name()
    net.key = held(hosts, name, [1, 2, 3])
    r = Run(net, "batch", hosts, [1, 2, 3], name).upto(4)
    r.p[2].ready(D=arr([P] * n))      # a failed check ends the batch at signer 2
    st, disks, cts = hosts[1].last, reads(hosts, 1, True, False), made(net, hosts[1].ek, [2])
    own = point(net, g, early, cts)
    load = again(r, hosts[1], 1, version(net, g, early, cts, (2, 3)), st, 4)[1]
    return load is not None and wins(net, 0, (r.out[4][1]["D"] - load["D"] + lag(1, r.S, P) * own + sum(lag(j, r.S, P) * d["shares"][name]["sh"] for j, d in disks.items())) % P)


def point(net, g, early, cts):
    """The point that party 1 dealt to itself in a key generation at 3 of 3, from two copies on the ciphertexts cts: its masks from a key step on a false reply, and its points for 2 and 3."""
    one, a = g.reply(1, 1), twin(early)
    one["cts"] = {**one["cts"], **cts}
    sk, out = secret(net, twin(early).keyed(**dict(one, Ka=NONE, Kb=BIG))), a.keyed(**one)
    stream = lambda j: a.crypt(1, j)[0] if a.tool(j, "encrypt")[0] in net.close() else 0
    pts = {0: slots(cen(g.out[1][1]["up"][0] - mul(A, sk), Q1)), **{j: (out["dealt"][j][0] - stream(j))[:n] % P for j in (2, 3)}}
    return sum(lag(i - 1, [j - 1 for j in pts], P) * pts[i] for i in pts) % P


def related(net, copies=256, tries=16000):
    """Pair keys of 20 bits. After the reads, versions of the share of signer 1 hold other stored keys toward 2. Restarts on them tag one input under the true session key plus known terms."""
    net.bits = 20
    hosts = committee(net, 3, 3, "AB", {3})
    g = Run(net, "keygen", hosts, [1, 2, 3]).upto(1)
    frozen = twin(g.p[1])
    name = g.upto(4).name()
    net.key = held(hosts, name, [1, 2, 3])
    r = Run(net, "batch", hosts, [1, 2, 3], name).upto(1)
    st, sid, Ko = hosts[1].last, r.p[1].m["sid"], twin(r.p[1]).keyed(**dict(r.reply(1, 1), Ka=NONE, Kb=BIG))
    load, shown = r.upto(4).out[4][1], {}
    r.p[2].ready(D=arr([P] * n))
    disks = reads(hosts, 1, True, False)
    term = lambda k: net.short(prf(k, 32, "session", 1, 2, sid, (H("task", r.task), r.out[1][1]["cts"][2], r.out[1][2]["cts"][1])))
    for _ in range(copies):
        share = version(net, g, frozen, made(net, hosts[1].ek, [2]))
        assert share["keys"][2] in net.close()
        p, out = again(r, hosts[1], 1, share, st, 2)
        end, shown[out["tags"][2]] = tail(*p.tool(2, "tags", "echo", "toss-1", 1, 2, p.m["dg"], out["piece"])[1]), share["keys"][2]
    for v in net.rng.choice(2 ** 20, tries, replace=False):
        k = int(v).to_bytes(32, "little")
        other = shown.get(hashlib.shake_256(k + end).digest(32))
        if other:
            net.tell(xor(xor(k, term(other)), term(disks[2]["shares"][name]["keys"][1])))
            break
    return wins(net, 0, whole(net, r, 1, secret(net, Ko), load, disks))


def points(net, copies=256, tries=24000):
    """Pair keys of 20 bits. Copies of party 1 in a key generation encrypt one point under many keys, and two hits show by equal points."""
    net.bits = 20
    hosts = committee(net, 2, 3, "A", {3})
    r = Run(net, "keygen", hosts, [1, 2, 3]).upto(1)
    true, first, groups = r.reply(1, 1), twin(r.p[1]), {}
    k3 = r.upto(2).p[3].tool(1, "tags")[0]
    for _ in range(copies):
        x = twin(first)
        out = x.keyed(**dict(true, cts={**true["cts"], **made(net, hosts[1].ek, [2])}))
        groups.setdefault(tail(*x.tool(2, "encrypt", "encrypt", x.m["sid"], 1, 2)[1], "P"), []).append((out["dealt"][2][0], x))
    end, group = max(groups.items(), key=lambda g: len(g[1]))
    keys = [int(v).to_bytes(32, "little") for v in net.rng.choice(2 ** 20, tries, replace=False)]
    heads = [hashlib.shake_256(k + end).digest(64) for k in keys]
    s0, s1 = (np.array([int.from_bytes(h[t:t + 32], "little") % P for h in heads], np.int64) for t in (0, 32))
    d0, d1 = (np.array([int(a[t]) for a, _ in group], np.int64) for t in (0, 1))
    cand = ((d0[:, None] - s0[None, :]) % P).ravel()
    order = np.argsort(cand, kind="stable")
    for t in np.nonzero(np.diff(cand[order]) == 0)[0]:
        (a, k), (b, l) = divmod(int(order[t]), tries), divmod(int(order[t + 1]), tries)
        if a != b and (d1[a] - s1[k]) % P == (d1[b] - s1[l]) % P:
            hit = group[a][1]
            tags = {j: prf(key, 32, *hit.tool(j, "tags", "echo", "toss-1", j, 1, hit.m["dg"], r.out[2][j]["piece"])[1]) for j, key in ((2, keys[k]), (3, k3))}
            return hit.checked(**dict(r.reply(2, 1), tags=tags)) is not None
    return False


def beside(net, early=True):
    """A branch under the true keys, and a copy on a changed ciphertext with the same false reply. True if the pad of the first shows after the reads."""
    hosts, name = world(net, bad={3})
    r = Run(net, "batch", hosts, [1, 2, 3], name).upto(1)
    one = dict(r.reply(1, 1), Ka=NONE, Kb=BIG)
    a, b = twin(r.p[1]).keyed(**one)["Ko"], twin(r.p[1]).keyed(**dict(one, cts={**one["cts"], **made(net, hosts[1].ek, [2] * early)}))["Ko"]
    r.upto(4)
    reads(hosts, 1)
    return all(abs(d) < 2 ** 42 for d in cen((a << 41) - (b << 41) + net.strip(b) - zero(*net.pads[H(a)]), Q2))


def cross(net, true=None, mac=None):
    """Two batches at 3 of 3. All processes of signer 1 hold the true ciphertext and stored key of signer 2 in the first and of signer 3 in the second.
    After the reads, copies from round 1 of the key generation store versions that each lack one point. true names the runs that take true ciphertexts only."""
    net.mac = mac
    hosts = committee(net, 3, 3, "AB")
    g = Run(net, "keygen", hosts, [1, 2, 3]).upto(1)
    early = twin(g.p[1])
    name, runs = g.upto(4).name(), {}
    net.key, whole_share = held(hosts, name, [1, 2, 3]), hosts[1].disk["shares"][name]
    for j in (3, 2):      # j is the peer whose ciphertext is changed later
        runs[j] = Run(net, "batch", hosts, [1, 2, 3], name).upto(4), hosts[1].last
        [runs[j][0].p[a].ready(D=arr([P] * n)) for a in (2, 3)]
    disks = reads(hosts, 1, True, False)
    change = lambda js: made(net, hosts[1].ek, js if true != "keygen" else ())
    sh = point(net, g, early, change([2, 3]))

    def load(r, st, j, share):
        hosts[1].disk["shares"][name], hosts[1].next = share, st
        p, rep = hosts[1].proc(), r.reply(1, 1)
        p.start(task=r.task), p.named(**r.reply(0, 1))
        if true != "batch":
            rep["cts"] = {**rep["cts"], **made(net, hosts[1].ek, [j])}
        if mac and share["keys"][j] in net.close():
            rep["macs"] = {**rep["macs"], j: p.mac(j, 1, rep["cts"][j])}
        p.keyed(**rep)
        out = walk(net, r, p, "checked", "loaded")
        if out is None:
            return None
        edge = [e for e in net.pads[H(out["D"])][3] if e[0] == j]
        return out["D"] - zero(1, P, n, edge) if edge[0][1] in net.close() else out["D"]

    for j in (2, 3):
        less = version(net, g, early, change([j]), [j])
        a, b = (load(*runs[j], j, share) for share in (whole_share, less))
        if a is None or b is None:
            return False
        sh = sh + (a - b) * pow(lag(1, g.S, P), -1, P)
    return wins(net, 0, (lag(1, g.S, P) * sh + sum(lag(j, g.S, P) * d["shares"][name]["sh"] for j, d in disks.items())) % P)


def guessed(net, bits, tries=2 ** 12):
    """The string of the good signer is never shown and serves once, and it has few bits. After the read its nonce tests each guess."""
    hosts, name = world(net, bad={3})
    hosts[2].next = int(net.rng.integers(2 ** bits)).to_bytes(64, "little")
    r = Run(net, "batch", hosts, [1, 2, 3], name).upto(1)
    Ko, load = twin(r.p[1]).keyed(**dict(r.reply(1, 1), Ka=NONE, Kb=BIG)), r.upto(4).out[4][1]
    disks = reads(hosts, 1)
    net.tell(*(x for v in range(tries) for x in [v.to_bytes(64, "little")] if prf(disks[2]["hk"], 64, "nonce", x, r.task) == r.out[0][2]))
    return wins(net, 0, whole(net, r, 1, secret(net, Ko), load, disks))
