"""Plays on signing for nunatak_options_inputs.py."""
from _nunatak_options_plays import *

THREE = Form(3)
ON_THREE = [t // 21 for t in range(63)]      # 21 attempts on each of three nonces


def solved(net):
    r = net.seen["read"]
    return any(is_key(divide((p - q) * pow(8, -1, Q) % Q, (c - d) % Q)) for (c, p), (d, q) in choose(r, 2))


def unmix(v):
    """The s1 with A s1 = v, by elimination at each point of the transform."""
    vh, out = ntt(v.reshape(6, 256)), np.zeros((5, 256), np.int64)
    for i in range(256):
        m = [[int(x) for x in KEY.A[r, :, i]] + [int(vh[r, i])] for r in range(6)]
        for j in range(5):
            p = next(r for r in range(j, 6) if m[r][j])
            m[j], m[p] = m[p], m[j]
            k = pow(m[j][j], -1, Q)
            m[j] = [x * k % Q for x in m[j]]
            m = [r if r is m[j] else [(x - r[j] * y) % Q for x, y in zip(r, m[j])] for r in m]
        out[:, i] = [m[j][5] for j in range(5)]
    return intt(out).reshape(-1)


def opened(ps, a, M):
    """The corrupt first signer starts attempt a on M, which the second has approved, and reads the answer."""
    E1, E2 = ps[1:]
    give(E2, M, M)
    y = Attempt(E1, a, M, 1)
    back = E2.second(first=True, session=a, items=[("start", a, y.seal("one", y.eta()))], word=M)
    if back:
        c = y.unseal("two", back["items"][0][2])
        y.challenge(c, "tag_on_eta_B")
        y.check(unpack(c(4416), 23), unpack(c(3680), 23), c(27), "tag_B")
        E2.second(first=False, session=a, items=[("reject", 0, y.seal("three", b"\0"))], word=M)
    return y


def two_answers(net, form, att, pick):
    ps = scene(net, form, 1)
    sid = batch(ps, max(att) + 1, att)
    for M, t in zip((b"a", b"b"), pick):
        opened(ps, (sid, t), M)
    return solved(net)


def top_bits(net, form, k=16):
    """Five steps: the first signer starts one attempt under many approved messages, closes it each time, and solves s2 from the top bits."""
    ps = scene(net, form, 1)
    E1, E2 = ps[1:]
    sid, got = batch(ps, k + 1), []
    for i in range(k):
        M = b"m%d" % i
        give(E2, M, M)
        names = [(sid, 0)] if form.sessions == "one" else [(sid, i + 1), (sid, 0)]
        ys = [Attempt(E1, a, M, 1) for a in names]
        back = E2.second(first=True, session=names[0], items=[("start", y.a, y.seal("1", y.eta())) for y in ys], word=M)
        for y, (_, p, m) in zip(ys, back["items"] if back else ()):
            c = y.unseal("2", m)
            y.challenge(c, "tag_on_eta_B")
            y.top = unpack(c(3072), 16)
            E2.second(first=False, session=names[0], items=[("close", p, y.seal("close", b""))], word=M)
        if back:
            got.append((y.c, (128 * y.top - 16 * times(y.c, (E1.s[0] + E1.s[2])[1280:] % Q)) % Q))
    if len(got) < 2:
        return False
    cyc = lambda c: np.array([product(c, np.eye(256, dtype=np.int64)[j]) for j in range(256)]).T
    A = np.array([-16 * cyc(c) for c, _ in got], float)
    b = np.array([((v - got[0][1] + Q // 2) % Q - Q // 2).reshape(6, 256).T for _, v in got], float)
    s2 = np.rint(np.linalg.lstsq(np.concatenate(A - A.mean(0)), np.concatenate(b - b.mean(0)), rcond=None)[0]).astype(int).T.reshape(-1)
    return bool((s2 == KEY.s[1280:]).all()) and is_key(unmix(KEY.t - s2))


def cut_name(net):
    """One batch at a time. The first signer reads an answer in each of 32 batches on one message, and then asks for answers to plans until a name begins as one of the 32."""
    ps, seen = scene(net, Form(3, "one", "aes"), 1), set()
    for _ in range(32):
        sid = batch(ps, 1)
        seen.add(sid[:2]), opened(ps, (sid, 0), b"a")
    for _ in range(30000):
        ps[1].runs.clear()
        m = ask(ps, 1)
        sid = name(m["rq"])
        if sid[:2] in seen:
            x = ps[0].deal(**m)
            ps[1].begin(sid=sid, part=x[0]), ps[2].begin(sid=sid, part=x[1]), opened(ps, (sid, 0), b"b")
            return solved(net)


def cyclic(c): return np.array([product(c, np.eye(256, dtype=np.int64)[j]) for j in range(256)]).T
def hidden_part(y): return (y.sum[0] - y.own["xi"] - y.both["xi"]) % Q      # xi of the hidden piece, plus 8 c s1


def overlap(net):
    """The stream of nonce t + 3 is that of nonce t from byte 48 on. So their values Y agree 16 places apart (15 after a refused candidate), and their dithers differ by 7 at most."""
    ps = scene(net, Form(3, "one", "aes"), 1)
    sid, A, b = batch(ps, 6), [], []
    ys = [opened(ps, (sid, t), b"m%d" % t) for t in range(6)]
    for y, z in zip(ys, ys[3:]):
        gap = lambda k: (hidden_part(y)[k:] - hidden_part(z)[:-k] + Q // 2) % Q - Q // 2
        k = min((16, 15), key=lambda k: np.abs(gap(k)).sum())
        A.append(cyclic(y.c)[k:] - cyclic(z.c)[:-k])
        b.append(np.concatenate([gap(k), np.zeros(k, np.int64)]).reshape(5, 256)[:, :-k].T / 8)
    return is_key(np.rint(np.linalg.lstsq(np.concatenate(A).astype(float), np.concatenate(b), rcond=None)[0]).astype(np.int64).T.reshape(-1))


def reading(V, m):
    """V holds Y + d modulo q with small d, and the masks m were drawn, two bytes at a time, from the bytes that gave Y three at a time.
    Follows the likeliest readings of these bytes, and gives the places at which a mask fixes the low nine bits of Y, with d."""
    d = np.arange(-BETA, BETA + 1)
    prior = np.exp(-d * d / 654.0)      # the variance of c s1 is 49 * 20 / 3
    prior /= prior.sum()
    beam = {(0, 0, 0, None): (0.0, None)}      # (values read, masks read, triples refused, a byte that waits for its second): (log of the weight, what was found)
    while beam:
        (k, i, _, _), (_, found) = max(beam.items(), key=lambda x: x[1][0])
        if k == len(V) or i >= len(m) - 2:
            out = []
            while found:
                out, found = out + [found[0]], found[1]
            return out
        new = {}

        def put(key, w, found):
            if key[0] <= len(V) and w > new.get(key, (-np.inf,))[0]:
                new[key] = w, found
        for (k, i, lost, p), (w, found) in beam.items():
            if k == len(V) or i >= len(m) - 2:
                continue
            Y = (V[k] - d) % Q
            if p is None:
                for hit, step in ((Y & 511 == m[i], 1), (Y & 511 >= 342, 0)):
                    for top in set((Y[hit] >> 16).tolist()):
                        pick = hit & (Y >> 16 == top)
                        put((k + 1, i + step, lost, top), w + np.log(prior[pick].sum()), ((k, d[pick][0]), found) if step else found)
                if lost < 6:
                    put((k, i + 1, lost + 1, 127), w - 19 * np.log(2), found), put((k, i, lost + 1, 127), w - 11.6 * np.log(2), found)
                continue
            for v in (p, p + 128, p + 256, p + 384):
                if v < 342 and v != m[i]:
                    continue
                j, odd = i + (v < 342), Y & 1 == v >> 8
                for high in set((Y[odd] >> 8 & 511).tolist()):
                    if high >= 342 or high == m[j]:
                        put((k + 1, j + (high < 342), lost, None), w + np.log(prior[odd & (Y >> 8 & 511 == high)].sum() / 2), found)
                if lost < 6:
                    put((k, j, lost + 1, None), w - 12 * np.log(2), found)
        best = max([w for w, _ in new.values()], default=0)
        beam = dict(sorted([x for x in new.items() if x[1][0] > best - 32], key=lambda x: -x[1][0])[:24])
    return []


def same_stream(net, k=6):
    """Attempt t on nonce t draws its masks from the bytes of this nonce. The second signer reads them in the releases of k signatures on approved messages."""
    ps = scene(net, Form(3, "one", "aes"), 2)
    batch(ps, 48), batch(ps, 48)
    for i in range(k):
        sign(ps, b"m%d" % i)
    rows = [([], []) for _ in range(5)]
    for y in [y for y in net.seen["released"] if y.s.corrupt]:
        u, m, C = unpack(y.T[-1952:-1472], 3), unpack(y.T[-1472:-32], 9), cyclic(y.c)
        for at, d in reading((hidden_part(y) - u) * pow(8, -1, Q) % Q, m):
            rows[at // 256][0].append(C[at % 256]), rows[at // 256][1].append(d)
    s1 = []
    for A, b in rows:
        A, b = np.array(A, float), np.array(b, float)
        while len(b) > 300:      # a few places are misread, and show by their residues
            x = np.linalg.lstsq(A, b, rcond=None)[0]
            r = np.abs(A @ x - b)
            if r.max() < 0.01:
                break
            A, b = A[r < r.max()], b[r < r.max()]
        if len(b) <= 300:
            return False
        s1.append(np.rint(x).astype(np.int64))
    return is_key(np.concatenate(s1))


def junk(net):
    """A stranger reads the name of a batch and sends bytes for each attempt."""
    ps = scene(net, THREE)
    sid = batch(ps, 8)
    give(ps[2], b"m", b"m")
    for t in range(8):
        ps[2].second(first=True, session=(sid, t), items=[("start", (sid, t), bytes(832))], word=b"m")
    return len(ps[2].table()["spent"]) == 8


def dealt(net, form, new):
    """A batch, with what the corrupt dealer computes of both signers."""
    ps, x = scene(net, form, 0), []
    sid = batch(ps, new, parts=lambda p: x.extend(p) or p)
    return ps, sid, [shadow(ps[0], e, ps[1].batch[sid]["rq"], x[e - 1]) for e in (1, 2)]


def played(sh, a, M, m1, m2):
    """From the answer the dealer reads c, and forms the values of the first signer."""
    y, z = Attempt(sh[0], a, M, 1), Attempt(sh[1], a, M, 2)
    c = divide((unpack(m2[5216:8896], 23) - z.own["xi"])[:256] * pow(8, -1, Q) % Q, z.sk[0][:256])
    y.T += m1 + m2
    y.c = z.c = (c + 1) % Q - 1
    y.psi, y.low = [(y.own["xi"] + 8 * times(y.c, y.sk[0][:1280])) % Q], [(y.own["low"] - 16 * times(y.c, y.sk[0][1280:])) % Q]
    return y, z


def alone(net, ps, sid, sh, seal, tries):
    """The dealer plays the first signer toward the second. Gives the answers and the signatures."""
    answers, sigs = 0, []
    give(ps[2], b"m", b"m")
    for t in tries:
        y = Attempt(sh[0], (sid, t), b"m", 1)
        m1 = y.eta() + seal("one", y.T + y.eta())
        back = ps[2].second(first=True, session=(sid, t), items=[("start", (sid, t), m1)], word=b"m")
        if back:
            answers += 1
            y, _ = played(sh, (sid, t), b"m", m1, back["items"][0][2])
            low, psi, tag = y.values()
            body = b"\1" + pack(low, 23) + pack(psi, 23) + tag + y.masks()
            back = ps[2].second(first=False, session=(sid, t), items=[("release", 0, body + seal("three", y.T + body))], word=b"m")
            sigs += back["signatures"] if back else []
    return answers, any(stock(x, b"m") for x in sigs)


def no_mac(net, what):
    ps, sid, sh = dealt(net, THREE, 32)
    answers, sig = alone(net, ps, sid, sh, lambda label, x: bytes(32), range(32))
    return sig if what == "forge" else answers == 32


def common_root(net):
    """Three tags under one key give the key of a polynomial MAC."""
    ps, sid, sh = dealt(net, Form(3, "one", "aes"), 40)
    give(ps[2], b"other", b"other")
    items, polys = give(ps[1], b"other", b"other", 3)["items"], []
    for _, a, m in items:
        polys.append(np.concatenate([BIG.read(m[-32:]), net.blocks(BIG, b"one".ljust(32) + Attempt(sh[0], a, b"other", 1).T + m[:-32])]))
    trim = lambda p: p[:len(p) - next((i for i, z in enumerate(p[::-1]) if z.any()), len(p))]
    a, b = trim(polys[0] ^ polys[1]), trim(polys[0] ^ polys[2])
    while len(b):
        while len(a) >= len(b):
            k = BIG.mul(a[-1], BIG.inv(b[-1]))
            a[len(a) - len(b):] ^= vmul(b, np.repeat(k[None], len(b), 0), *BIG.tail)
            a = trim(a)
        a, b = b, a
    if len(a) != 2:
        return False
    root = BIG.mul(a[0], BIG.inv(a[1]))
    key = root, polys[0][0] ^ horner(polys[0][1:], root, *BIG.tail)
    return alone(net, ps, sid, sh, lambda label, x: net.once(BIG, key, label.encode().ljust(32) + x), range(3, 40))[1]


def swapped(net, where):
    """The dealer puts another low part, with a tag under its own keys, into message 2 or 3."""
    ps, sid, sh = dealt(net, THREE, 60)
    for i in range(60 if where == 3 else 30):
        give(ps[2], i, b"m")
        f = give(ps[1], i, b"m")
        back = ps[2].second(**f, word=i)
        (_, a, m1), m2, low = f["items"][0], back["items"][0][2], net.rng.integers(0, Q, 1536)
        y, z = played(sh, a, b"m", m1, m2)
        if where == 2:
            psi = unpack(m2[5216:8896], 23)
            f = ps[1].first(session=a, items=[("answer", 0, m2[:800] + pack(low, 23) + pack(psi, 23) + y.expect(low, psi) + bytes(32))])
            item = f and f["items"][0]
        else:
            item = ("release", 0, b"\1" + pack(low, 23) + pack(y.psi[0], 23) + z.expect(low, y.psi[0]) + y.masks() + bytes(32))
        back = item and ps[2].second(first=False, session=a, items=[item], word=i)
        if back and back["signatures"] and stock(back["signatures"][0], b"m") and not true_view(net.seen["released"][-1])[1]:
            return True


def lying(net, bad, lie, judge, form=THREE, calls=60):
    """One signer lies in each attempt. Each call has a consent of its own."""
    ps = scene(net, form, bad)
    ps[bad].lie.update(lie)
    batch(ps, 60)
    for i in range(calls):
        give(ps[2], i, b"m")
        if judge(net, relay(ps[1], ps[2], give(ps[1], i, b"m"), i)):
            return True


good = lambda sigs: any(stock(x, b"m") for x in sigs)
step_at = lambda i: np.eye(1536, dtype=np.int64)[i]
inside = lambda x, low, psi: ((low + np.where((x.sum[1] < 9000) | (x.sum[1] > Q - 9000), Q // 2, 0)) % Q, psi)
LIES = dict(
    eta=(dict(eta=step_at(7)), lambda n, s: good(s) and moved(n)), gap=(dict(eta=step_at(60)), lambda n, s: good(s) and moved(n)),
    inside=(dict(values=inside, always=1), lambda n, s: good(s) and rejected(n)), blind=(dict(values=lambda x, low, psi: ((low + Q // 3) % Q, psi)), lambda n, s: rejected(n)),
    always=(dict(always=1), lambda n, s: good(s) and rejected(n)), none=({}, lambda n, s: rejected(n)),
    mask=(dict(mask=1), lambda n, s: bool(s) and not good(s)), dither=(dict(dither=1), lambda n, s: bool(s)))


def lie(net, bad, how, **form): return lying(net, bad, *LIES[how], Form(3, **form))


def many(net, bad, w):
    """Two signatures on one consent of the honest signer."""
    ps = scene(net, THREE, bad)
    ps[bad].lie["all"] = 1
    for i in range(3):
        batch(ps, 60)
        give(ps[2], i, b"m")
        f = give(ps[1], i, b"m", w)
        f, sigs = ps[1].first(**ps[2].second(**f, word=i)), []
        while f and f["items"]:      # one frame for each item that ends an attempt, and then one for all starts
            for item in [x for x in f["items"] if x[0] != "start"]:
                back = ps[2].second(first=False, session=f["session"], items=[item], word=i)
                sigs += back["signatures"] if back else []
            starts = [x for x in f["items"] if x[0] == "start"]
            back = starts and ps[2].second(first=False, session=f["session"], items=starts, word=i)
            f = back and ps[1].first(**back)
        if len({x for x in sigs if stock(x, b"m")}) > 1:
            return True


def used_twice(net, other):
    """One consent gives two calls side by side, or a call and an approval under other roles."""
    ps, turned = scene(net, Form(3, "many"), 2), (0, 2, 1)
    batch(ps, 60), batch(ps, 40, roles=turned)
    give(ps[2], 0, b"m"), give(ps[2], 1, b"m")
    f, g = give(ps[1], 0, b"m", 12), give(ps[1], 0, b"m", 12, turned if other else ROLES)
    sigs = relay(ps[1], ps[2], f, 0) + (relay(ps[2], ps[1], give(ps[2], 2, b"m", roles=turned), 0) if other else relay(ps[1], ps[2], g, 1))
    return len({x for x in sigs if stock(x, b"m")}) > 1


def in_turn(net):
    """Five steps: calls follow each other on one consent."""
    ps, sigs = scene(net, Form(5, "many"), 2), set()
    ps[1].disk["consents"].add(0)
    for i in range(2):
        batch(ps, 40)
        give(ps[2], i, b"m")
        sigs |= {x for x in relay(ps[1], ps[2], ps[1].consent(word=0, M=b"m", roles=ROLES, w=1), i) if stock(x, b"m")}
    return len(sigs) > 1


def restarted(net, bad, form=THREE):
    """The honest signer starts again after its release or output, and its caller holds the consent or has struck it."""
    ps, sigs = scene(net, form, bad), set()
    for i in range(2):
        batch(ps, 40)
        for p in ps[1:]:
            if p.corrupt or not i:
                p.disk["consents"].add(b"m")
        ps[2].consent(word=b"m", M=b"m", roles=ROLES, w=1)
        sigs |= set(relay(ps[1], ps[2], ps[1].consent(word=b"m", M=b"m", roles=ROLES, w=1), b"m"))
        [p.start() for p in ps]
    return sum(stock(x, b"m") for x in sigs) > 1


def calls(net, form, bad, att=ON_THREE):
    """Calls follow each other on a plan that att gives. A corrupt first signer goes back to a nonce that was released to it, under a new name of a session."""
    ps, won, begun = scene(net, form, bad), set(), set()
    batch(ps, max(att) + 1, att)
    for i in range(16):
        M, log = b"m%d" % i, []
        sign(ps, M, log=log)
        if bad == 1:
            items = [x for f in log for x in f["items"]]
            starts = [a for k, a, _ in items if k == "start"]
            won |= {ps[1].att[starts[p]]["at"] for k, p, _ in items if k == "release"}
            begun |= {f["session"] for f in log}
            ps[1].marks = {}
            ps[1].att = dict(sorted(ps[1].att.items(), key=lambda a: (a[1]["at"] not in won, a[0] in begun, a[0])))
    return solved(net)


def held_back(net, form, bad):
    """Many sessions begin, and the next messages come only after all have begun."""
    ps, wait = scene(net, form, bad), []
    batch(ps, 3, ON_THREE)
    for i in range(63):
        M = b"m%d" % i
        give(ps[2], M, M)
        f = give(ps[1], M, M)
        wait.append((M, f and ps[2].second(**f, word=M)))
    for M, back in wait:
        if bad == 1:
            ps[1].table()["spent"].clear()
        f = back and ps[1].first(**back)
        items = [x for x in f["items"] if x[0] != "start"] if f else []
        back = items and ps[2].second(first=False, session=f["session"], items=items, word=M)
        back and back["items"] and ps[1].first(**back)
    return solved(net)


def again(net, how):
    """After a reject or a failed tag the first signer sends its release with true values, sealed on the run that the second signer then holds."""
    ps = scene(net, THREE, 1)
    batch(ps, 30)
    give(ps[2], 0, b"m")
    f = give(ps[1], 0, b"m")
    while f["items"][0][0] != "release":
        f = ps[1].first(**ps[2].second(first=f["first"], session=f["session"], items=f["items"], word=0))
    k, p, m = f["items"][0]
    y = net.seen["released"][-1]
    y.T = y.T[:-len(m)]
    before = ("reject", p, y.seal("three", b"\0")) if how == "reject" else (k, p, y.seal("three", flip(m[:-32], 8100)))
    ps[2].second(first=False, session=f["session"], items=[before], word=0)
    back = ps[2].second(first=False, session=f["session"], items=[(k, p, y.seal("three", m[:-32]))], word=0)
    return bool(back and good(back["signatures"]))


def late_start(net):
    """After the output the first signer starts more attempts under the same approval, and releases them."""
    ps = scene(net, THREE, 1)
    batch(ps, 60)
    sigs = sign(ps, b"m")
    return len(sigs + relay(ps[1], ps[2], give(ps[1], 1, b"m"), b"m")) > 1


def beside(net, form, spoil):
    """Two sessions side by side. With spoil, one takes a changed message, and the play wins if the other is lost."""
    ps = scene(net, form)
    batch(ps, 60)
    fs = []
    for M in (b"a", b"b"):
        give(ps[2], M, M)
        f = give(ps[1], M, M)
        fs.append(ps[2].second(**f, word=M))
    if spoil:
        k, p, m = fs[0]["items"][0]
        ps[1].first(session=fs[0]["session"], items=[(k, p, flip(m, 9))])
    out = []
    for M, back in list(zip((b"a", b"b"), fs))[spoil:]:
        f = ps[1].first(**back)
        out.append(any(stock(x, M) for x in relay(ps[1], ps[2], f, M)))
    return not out[0] if spoil else all(out)
