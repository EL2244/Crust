"""Plays under copies for block_lifts_inputs.py. Party 1 stays good, party 2 cheats, and party 3 is hit, unless a play says otherwise."""
from _block_joined_plays import *

three = lambda W, byte=0x06, lean=False: keyed(W, 2, 3, byte, (2,), lean)
fits = lambda sid, total, k: (signs(sid, total)[0, :k] == 1).all()
number = lambda x: int.from_bytes(x, "little")


def menu(W, m, k, falls, help=True):
    """Each of m honest signers opens toss 1 on a list of its own. The adversary picks the list whose first k signs are 1, and brings the others to it by copies, or by falls.
    Gives whether the block passed, whether it passed on such signs, and whether the first list had them."""
    g = keyed(W, m if falls else 2, m + (not falls), 0x06, () if falls else (m + 1,))
    r = g.block()
    r.go("joint")
    kept, own = r.branch(g.all), {h: {l: (W.rng.bytes(64), W.rng.bytes(64)) for l in g.all if (l != h if falls else l > m)} for h in g.all[:m]}
    def lie(name, j, c, p, h=None):
        for l, (rnd, piece) in own[h or j].items() if name == "joint" else ():
            c["coms"][l][1] = commit(r.sid, l, 1, rnd, piece)
    r.lie = lie
    r.step(g.all[:m])
    piece = {h: opened(r.sid, h, 1, r.out[h]["value"], r.log[1][0]["coms"][h][1])[1] for h in g.all[:m]}
    total = {h: sum(number(own[h][l][1] if l in own[h] else piece[l]) for l in g.all) % 2**512 for h in piece}
    h = next((h for h in piece if fits(r.sid, total[h], k)), 1)
    said = r.out[h]
    for l in set(g.all) - {h}:
        if help or l > m:
            r.p[l] = kept.p[l].fall() if falls else kept.p[l]
        if l in own[h] and r.p[l].corrupt:
            B = r.B(l)
            B["rnd"][1], B["piece"][1] = own[h][l]
            B["coms"][1] = commit(r.sid, l, 1, *own[h][l])
    new = [l for l in g.all if l != h and (help or l > m)]
    old, r.out, r.at, r.lie = r.out, r.log[1][1], 1, lambda name, j, c, p: lie(name, j, c, p, h)
    r.step(new or None) if new else setattr(r, "at", 2)
    r.out = old | (r.out if new else {}) | {h: said}
    passed = r.go("commit")
    return passed, passed and fits(*r.B(h)["coin"], k), fits(r.sid, total[1], k)


def late_list(W):
    """After all honest pieces show, the cheater finds a piece that sets six signs, and a copy of party 3 gets this list."""
    r = three(W).block()
    r.go("joint")
    b = r.branch([2, 3])
    r.step()
    rest = sum(number(opened(r.sid, h, 1, r.out[h]["value"], r.log[1][0]["coms"][h][1])[1]) for h in (1, 3))
    piece = next(x for n in range(5000) for x in [flow(64, n)] if fits(r.sid, (rest + number(x)) % 2**512, 6))
    B = b.B(2)
    B["piece"][1], B["coms"][1] = piece, commit(r.sid, 2, 1, B["rnd"][1], piece)
    b.out = b.out | {2: b.out[2] | dict(coms=B["coms"])}
    b.step([2, 3])
    b.out[1] = r.out[1]
    return b.step([3]) and fits(*b.B(3)["coin"], 6)


def other_sum(W):
    """Two copies of party 3 multiply on sums that hold its upload and chosen values. The squares give its shares of sources."""
    r, got = three(W).block(first="u"), []
    r.go("joint")
    n, own = len(r.B(3)["cells"]), r.out[3]["ct"]
    for d in (1, 2):
        ct = own, W.upload(np.full(n, d), 0 * r.B(3)["mask"], False)
        b = r.branch([1, 2, 3], lambda name, j, c, p: c.update(ct=ct) if name == "joint" and j > 1 else None)
        b.p[1] = r.p[1].fork() if d == 1 else one                               # party 1 steps once, on the true list
        if d == 1:
            b.step()
            one, said = b.p[1], b.out[1]
        else:
            b.step([2, 3])
            b.out[1] = said
        if not b.step([3]):
            return False
        got.append(W.decode(5, 2, ct)[-layout(5, 2)[2]:])
    return (mul(got[1] - got[0] - 3, pow(2, -1, P)) == r.B(3)["cells"][-len(got[0]):]).all()


POOL = [FILE[:512] + made(10 + n)[512:] for n in range(400)]


def swapped(W):
    """After W opens, the place of the file holds another file, chosen among 400 so that the challenge starts with six zero bits."""
    g = keyed(W, 2, 2, 0x14, lean=True)
    for _ in range(3):
        r = g.block()
        r.go()
        def lie(n, x, R):
            if n == 2:
                on = lambda f: r.K.pick(r.K.mu(MSG), x[0], r.B(2)["A"][R["a"]]["wpub"], f)
                r.file = next((f for f in POOL if on(f) and on(f)["ct"][0] < 4 and on(f)["ct"] != on(FILE)["ct"]), FILE)
                for j, y in r.p.items():
                    y.disk["files"][H("basis", FILE)] = r.file
                r.p[2].R[r.sid, R["a"]]["file"] = r.file
            return x
        for a in list(r.B(1)["A"]):
            for y in r.p.values():
                y.disk["files"][H("basis", FILE)] = FILE
            R = sign(r, a, lie=lie)
            if r.file != FILE and signature(r, R):
                return True


def early(W):
    """Before round 1, the place of the file holds another file. The move works if a signature comes under a challenge that the file of the task does not give."""
    g = keyed(W, 2, 2, 0x14, lean=True)
    for _ in range(3):
        for y in g.p.values():
            y.disk["files"][H("basis", FILE)] = FILE
        r = g.block()
        r.go()
        r.file = POOL[0]
        for y in g.p.values():
            y.disk["files"][H("basis", FILE)] = r.file
        if any(signature(r, R) and R["x"]["ct"] != (r.K.pick(r.K.mu(MSG), R[2][0], R["wpub"], FILE) or {}).get("ct") for R in spend(r)):
            return True


def wasted(bytes_):
    """All are honest, and party 1 runs on an image with no file or with other bytes in its place. The move works if party 1 spends attempt and consent for no response."""
    def play(W):
        g = keyed(W, 2, 2, 0x34, (), True)
        r = g.block()
        r.go()
        g.p[1].disk["files"] = {H("basis", FILE): bytes_} if bytes_ else {}
        return sign(r, min(r.B(1)["A"])) is None and r.B(1)["spent"] and not g.p[1].app["words"]
    return play


def lacking(W):
    """An image with no file: its signer refuses the request and spends nothing."""
    g = keyed(W, 2, 2, 0x34, lean=True)
    r = g.block()
    r.go()
    g.p[1].disk["files"].clear()
    return sign(r, min(r.B(1)["A"])) is None and not r.B(1)["spent"] and len(g.p[1].app["words"]) == 1


def unpad(r, j, x, label, *on, m=P):
    """Takes off the streams that party j shares with cheaters."""
    for l in r.S if label not in r.net.drop else ():
        if r.p[l].corrupt:
            x = x - (1 if l > j else -1) * words(m, x.size, r.B(l)["keys"][j], label[4:], min(l, j), max(l, j), on).reshape(x.shape)
    return x % m


def ready_copy(hit=(3,)):
    """A copy of a ready block takes one attempt under a second message, on the replies of the first request. The move works if the key shows."""
    def play(W):
        g = three(W)
        r = g.block()
        r.go()
        b = r.branch(hit + (2,))
        for a in list(r.B(1)["A"]):
            held = []
            first = sign(r, a, lie=lambda n, x, R: held.append(r.p[2].R[r.sid, a]) or x)
            if hit != (3,):
                if two(r, first, sign(b, a, OTHER)):
                    return True
                continue
            x = b.p[3]
            x.consent(word=("sign", r.sharing, r.sid, OTHER))
            x.one(sid=r.sid, attempts=[a], msg=OTHER)
            for n in (2, 3, 4):
                last = x.R[r.sid, a]
                out = x.online(rid=(r.sid, a), x=first[n])
            c = last["A"][0]["x"]["c"]
            gap = unpad(r, 3, first["out"][3], "pad online", 4, held[-1]["dg"]) - unpad(r, 3, out, "pad online", 4, last["dg"])
            got = r.K.quotient(centre(gap[0] % P, P) % Q, first["x"]["c"] - c)
            return is_key(r, (got * pow(lagrange(r.S, 3, Q), -1, Q) % Q * lagrange([2, 3], 3, Q) + lagrange([2, 3], 2, Q) * g.share(2)["sq"]) % Q)
    return play


def taped(r, j):
    """Records the replies that party j takes from now on."""
    tape, parts = [], r.parts
    r.parts = lambda l, *a: (lambda m: l == j and tape.append(wire(m)) or m)(parts(l, *a))
    return tape


def replay(x, route, tape):
    for m in tape:
        route = x.reply(route=route, **m).get("sid", route)


def versions(wins):
    """Party 3 gets its share in a resharing. Copies of it take other points from the cheater and store versions under one name. Each version restarts on one string and on the recorded replies of a block.
    Its last message tells for each coefficient whether the shifted response passes q, so 24 restarts on each of two challenges give the part of s1 that the party keeps for this block."""
    def play(W):
        g, h = keyed(W), Group(W, 2, 3, 0x05, (2,), 1)
        m = g.move(h)
        m.go("multiply")
        image, sent = h.p[3].fork(), taped(m, 131)
        m.go()
        one, *rest = sent
        h.p[3].supply = bytes(64)
        r = h.block()
        tape = taped(r, 3)
        r.go("commit")
        dg = r.B(2)["dg"]
        r.go()
        a, back, dealt = min(r.B(2)["A"]), pow(lagrange(r.S, 3, Q), -1, Q), one["private"]["dealt"]
        def last(shift, w):
            x = image.fork()
            replay(x, m.sid, [one | dict(private=one["private"] | dict(dealt=dealt | {2: [dealt[2][0], (dealt[2][1] + shift) % Q]}))] + rest)
            x.restart()
            x.supply = bytes(64)
            replay(x, x.task(**r.task), tape)
            x.consent(word=("sign", r.sharing, r.sid, MSG))
            x.one(sid=r.sid, attempts=[a], msg=MSG)
            return [x.online(rid=(r.sid, a), x=y) for y in (w, np.zeros((1, 1), np.int64), np.zeros((1, 3), np.int64))][-1][0]
        on = [(w, x["c"]) for k in range(8) for w in [np.full((1, 768), k << 10)] for x in [r.K.pick(r.K.mu(MSG), w[0], r.B(2)["A"][a]["wpub"], None)] if x][:2]
        z = []
        for w, c in on:
            base, lo, hi = last(0, w), np.zeros(1280, np.int64), np.full(1280, Q)
            for _ in range(23):
                mid = (lo + hi) // 2
                up = ((last(r.K.quotient(-mid % Q, c) * back % Q, w) - base) % P != -mid % Q) | (mid == 0)
                lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
            z.append(lo)
        part = r.K.quotient((z[0] - z[1]) % Q, on[0][1] - on[1][1])
        if wins == "part":
            return (part == r.B(3)["s1"]).all()
        return is_key(r, unpad(r, 3, part, "pad share", dg, m=Q) * back % Q * lagrange([2, 3], 3, Q) + h.share(2)["sq"] * lagrange([2, 3], 2, Q))
    return play


def combine(rows, target):
    """Factors modulo P that take the rows to the target, or None."""
    M, at = np.c_[np.array(rows).T, target] % P, []
    for k in range(len(rows)):
        n = len(at)
        free = n + np.flatnonzero(M[n:, k])
        if len(free):
            M[[n, free[0]]] = M[[free[0], n]]
            M[n] = mul(M[n], pow(int(M[n, k]), -1, P))
            M[:, k:] = (M[:, k:] - mul((M[:, k] * (np.arange(len(M)) != n))[:, None], M[n, k:])) % P
            at.append(k)
    out = np.zeros(len(rows), np.int64)
    out[at] = M[:len(at), -1]
    return None if M[len(at):, -1].any() else out


def unasked(W):
    """Only the good signer approves the message. Copies of party 3 take a request for another message, on replies that differ in three values of W. Their messages of rounds 2 and 3 are linear in these values,
    the challenge and its autocorrelation, so 400 copies give them at the challenge of the good signer, and two more give round 4. The try on an attempt ends if round 1 sums to no commitment."""
    r = three(W).block()
    r.go()
    for a in list(r.B(2)["A"]):
        x, rid, A, zero = r.p[3].fork(), (r.sid, a), r.B(2)["A"][a], np.zeros((1, 1), np.int64)
        x.consent(word=("sign", r.sharing, r.sid, MSG)), r.p[1].consent(word=("sign", r.sharing, r.sid, OTHER))
        both = lambda f: f(r.p[1]) + f(r.p[2])
        copied = lambda *replies: (lambda y: [y.online(rid=rid, x=v)[0] for v in replies])(x.fork())
        pick = lambda msg, v: r.K.pick(r.K.mu(msg), v[0], A["wpub"], None)
        row = lambda y, v: np.r_[y["c"], y["form"][257:], v[0, :3], 1]
        w = both(lambda y: y.one(sid=r.sid, attempts=[a], msg=OTHER)) + unpad(r, 3, x.one(sid=r.sid, attempts=[a], msg=MSG), "pad online", 1, x.R[rid]["dg"])
        w = (w - unpad(r, 3, 0 * w, "pad online", 1, r.p[2].R[rid]["dg"])) % P
        mine = pick(OTHER, w)
        if (w >> 42).any() or not mine:
            continue
        seen = [(v, y, copied(v, zero)) for k in range(400) for v in [np.c_[words(P, 3, "near", k)[None], w[:, 3:]]] for y in [pick(MSG, v)] if y]
        f = combine([row(y, v) for v, y, _ in seen], row(mine, w))
        mixed = lambda n: (mul(f[:, None], [out[n] for _, _, out in seen]).astype(object).sum(0) % P).astype(np.int64)
        (w0, y0, out), (w1, y1, _) = seen[:2]
        v = (both(lambda y: y.online(rid=rid, x=w)) + mixed(0)) % P
        d = (both(lambda y: y.online(rid=rid, x=v)) + mixed(1) + copied(w0, v)[1] - out[1]) % P
        z0, z1 = copied(w0, v, d)[2], copied(w1, v, d)[2]
        part = r.K.quotient(centre((z0 - z1) % P, P) % Q, y0["c"] - y1["c"])
        z = (both(lambda y: y.online(rid=rid, x=d))[0] + z0) % P + r.K.times(mine["c"] - y0["c"], part) + A["ypub"]
        if signature(r, dict(z=z % Q, x=mine, msg=OTHER)):
            return True


def side(r, lie):
    """A copy of party 3 takes another reply at this step. Gives its message less the streams to the cheater."""
    b = r.branch([2, 3], lie)
    b.step([2, 3])
    return unpad(b, 3, b.out[3]["sum"], "pad prep", b.B(3)["at"], b.B(3)["dg"])


def side_squares(W):
    """Squares of the first own signs times four: the change in the ties of round 4 gives shares of these sources."""
    r = three(W).block()
    r.go("program")
    def lie(name, j, c, p): c["sum"][NP:NP + NL] = mul(c["sum"][NP:NP + NL], 4)
    a, b, at = side(r, None), side(r, lie), 2946 + 2 * DIM
    sq = r.common("program")[0]["sum"][NP:NP + NL]
    step = mul(10, roots(sq.tobytes()) - roots(mul(sq, 4).tobytes()))
    return ((a - b)[at:at + 2 * NL:2] % P == mul(step, r.B(3)["cells"][-layout(5, 2)[2]:][NP:NP + NL])).all()


def side_key(W):
    """Eleven other replies to round 6 give the shares of copies, round 4 then gives the mask of the key, and the loading the stored share."""
    g = three(W)
    r = g.block()
    r.go("program")
    four = side(r, None)[2946:2946 + DIM]
    r.step(), r.step(), r.step()
    base, share = side(r, None)[:256], []
    for b in range(11):
        def lie(name, j, c, p): c["sum"][256 * b:256 * b + 256] = (c["sum"][256 * b:256 * b + 256] + 1) % P
        share.append(mul(side(r, lie)[:256] - base, pow(int(r.K.scales(r.row)[256 * b]), -1, P)))
    m = intt(flip((four + np.ravel(share)) % P))
    r.go("commit")
    sh = mul(unpad(r, 3, r.out[3]["sum"], "pad load", r.B(3)["dg"])[:DIM] + m, pow(lagrange(r.S, 3, P), -1, P))
    return is_key(r, centre((mul(sh, lagrange([2, 3], 3, P)) + mul(g.share(2)["sh"][:DIM], lagrange([2, 3], 2, P)))[:1280] % P, P))


def shift(form):
    """On one digest, another handed value moves the message of round 5 by a known vector, under all rules."""
    def run(W):
        r = three(W).block(first=form)
        r.go("program")
        names = layout(5, 2)[1]
        start = size(names[:[k for k, _ in names].index("lr")])
        at = next(x for x in range(start, start + NL) if holder(x + 1, 3)[x] == 2)
        k, moved = int((holder(at, 3) == 2).sum()), []
        def lie(name, j, c, p):
            if j == 3 and "handed" in p:
                moved.append((int(p["handed"][k]) + 1) % (3 if form == "c" else P) - int(p["handed"][k]))
                p["handed"][k] += moved[0]
        b = r.branch([3], lie)
        b.step([3])
        r.step()
        b.out, b.at = r.out, r.at
        b.step([3]), r.step()
        e = np.zeros(NL, np.int64)
        e[at - start] = moved[0] * (-Q1 if form == "c" else 1) % P
        return ((b.out[3]["sum"] - r.out[3]["sum"]) % P == np.r_[np.zeros(2946, np.int64), mix(e)[:NA * DIM]]).all()
    return run


def repeated(who):
    """The sources of these parties give one string twice, and each attempt meets another message in the second block."""
    def play(W):
        g, out = three(W), []
        for msg in (MSG, OTHER):
            for j in who:
                g.p[j].supply = bytes([j]) * 64
            r = g.block()
            out.append({R["a"]: R for R in spend(r, msg)} if r.go() else {})
        return any(two(r, out[0].get(a), out[1].get(a)) for a in range(NA))
    return play
