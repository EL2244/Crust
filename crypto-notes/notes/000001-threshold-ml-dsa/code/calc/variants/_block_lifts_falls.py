"""Plays under falls and beside second committees for block_lifts_inputs.py."""
from _block_lifts_copies import *


def better_pick(W):
    """Two honest signers get two files. Once W shows, the one whose challenge lacks a named bit falls."""
    f = made(2)
    for _ in range(8):
        r = keyed(W, 2, 2, 0x14, ()).block(other={2: dict(file=f, part=H("basis", f))})
        if not r.go():
            return False
        def lie(n, x, R):
            if n == 2:
                on = [r.K.pick(r.K.mu(MSG), x[0], r.B(1)["A"][R["a"]]["wpub"], y) for y in (FILE, f)]
                R["set"] = all(on) and on[0]["ct"][0] % 2 != on[1]["ct"][0] % 2
                keep = 1 if on[0] and on[0]["ct"][0] % 2 else 2
                r.file = r.p[3 - keep].fall().R[r.sid, R["a"]]["file"] = (FILE, f)[keep - 1]
            return x
        R = sign(r, min(r.B(1)["A"]), lie=lie)
        if signature(r, R) and R["set"] and R["x"]["ct"][0] % 2:
            return True


def stalled(hand, to=(1, 2), left=made(2)):
    """False bytes under the name of the true file, or none, outlast a release on the machine of party 1. From then on all are honest, the true file is brought before each task to the parties that the second argument names,
    and a party drops its copy where the rules let it. The move works if three blocks give no response, with a restart between them."""
    def play(W):
        g, h = keyed(W, 2, 2, 0x34, (1,)), Group(W, 2, 2, 0x34, (), 1, lean=True)
        g.p[1].disk["files"] = {H("basis", FILE): left} if left else {}
        h.p[1].install(g.p[1])
        g.move(h).go()
        out = []
        for _ in range(3):
            [h.p[j].bring(file=FILE) for j in to]
            r = h.block(hand=hand, bring=False)
            out += spend(r) if r.go() else []
            [x.restart() for x in h.p.values()]
        return not out
    return play


def released(what):
    """The adversary writes a matrix of zeros, with its hash, on a machine that it controls and releases it. The record stays, or a restore brings it back after a clean install.
    The machine joins a new committee, and is the only honest signer of a block."""
    def play(W):
        g, h = keyed(W, 2, 2, 0x34, (1,)), Group(W, 2, 2, 0x34, (2,), 1)
        g.p[1].disk["held"] = 0, H("held", 0)
        what == "stays" and h.p[1].install(g.p[1])
        g.move(h).go()
        h.p[1].disk["held"] = g.p[1].disk["held"]
        r = h.block()
        r.go("joint")
        M = r.out[1].get("bare", np.zeros(NK, np.int64))[:1280]
        return r.go("commit") and is_key(r, centre((r.out[1]["sum"] + r.out[2]["sum"])[:1280] + M + r.B(2)["kept"]["M"][:1280], P))
    return play


def fallen(at, who=(2, 3)):
    """Three honest signers, and falls before step at of the 14 of a block, or before round at - 12 of its first request. Block and first request run on true messages, so the place of the falls changes no byte.
    The adversary then tries the key from the shares and from the parts of s1 that it holds, a second use, a forgery and a false v. Gives the names of what worked or failed to run. W.signed notes whether the first request signed."""
    def play(W):
        g = keyed(W, 3, 3, 0x06, ())
        r = g.block()
        while r.at < min(at, len(r.steps)):
            r.step()
        fall = lambda: [g.p[j].fall() for j in who]
        at < len(r.steps) and fall()
        W.signed = False
        if not r.go():
            return {"stop"}
        low, a, *rest = r.B(1)["A"]
        first = sign(r, a, lie=lambda n, x, R: (n == at - 12 and fall(), x)[1])
        W.signed = bool(signature(r, first))
        out = dict(first=true(r, first) != bit(r, first), shares=opened_key(g, {j: g.share(j) for j in who}), parts=is_key(r, sum(r.B(j)["s1"] for j in who)), twice=two(r, first, sign(r, a, MSG + b"2", low=low)),
                   forged=signature(r, sign(r, rest[0], OTHER, word=False)), leak=leak(r, spend(r, lie=lambda n, x, R: (x + UP * (n == 3)) % P)))
        return {k for k, v in out.items() if v}
    return play


def closing(W):
    """Two signers send round 1, and the third falls before it does. The request signs, and another message does not."""
    g = keyed(W, 3, 3, 0x06, ())
    for _ in range(3):
        r = g.block()
        r.go()
        g.p[3].fall()
        a, *rest = r.B(1)["A"]
        for j in (1, 2):
            g.p[j].consent(word=("sign", r.sharing, r.sid, MSG))
        if signature(r, sign(r, a, word=False)):
            return not any(signature(r, sign(r, b, OTHER, word=False)) for b in rest)


def false_share(W):
    """The key moves from g to h. A wholly corrupt committee then deals another secret to h under the same public key."""
    g, z, h = keyed(W), keyed(W, bad=(1, 2), seed=1), Group(W, 2, 2, 0x05, (2,), 1)
    g.move(h).go()
    name = h.share()["name"]
    for j in z.all:
        z.share(j).update(rho=g.share()["rho"], t=g.share()["t"])
        z.p[j].disk["key"] = g.p[1].disk["key"]
    assert z.move(h).go() and len(h.p[1].disk["shares"]) == 2
    return h, name, h.share()["name"]


def crossed(W):
    """A consent for a block on the false share serves a block on the true one."""
    h, good, other = false_share(W)
    a, b = h.block(name=good), h.block(name=other)
    a.go(), b.go()
    for n in list(a.B(1)["A"]):
        h.p[1].consent(word=("sign", b.sharing, b.sid, OTHER))
        if signature(a, sign(a, n, OTHER, word=False)):
            return True


def false_file(W):
    h, good, other = false_share(W)
    return any(signature(r, R) for r in (h.block(name=good), h.block(name=good)) if r.go() for R in spend(r, keyfile(h.share())))


def on_false(W):
    """A block on the false share gets ready, and gives no valid signature and no key file."""
    h, good, other = false_share(W)
    a, b = h.block(name=other), h.block(name=other)
    return a.go() and b.go() and not any(signature(a, R) for R in spend(a)) and not any(signature(b, R) for R in spend(b, keyfile(h.share())))


def swung(W):
    """A block starts on the true share, and the false one is stored before its loading. The move works if the block gets ready on the false share."""
    g, z, h = keyed(W), keyed(W, bad=(1, 2), seed=1), Group(W, 2, 2, 0x05, (2,), 1)
    g.move(h).go()
    r = h.block()
    r.go("load")
    for j in z.all:
        z.share(j).update(rho=g.share()["rho"], t=g.share()["t"])
        z.p[j].disk["key"] = g.p[1].disk["key"]
    z.move(h).go()
    k = r.go("commit") and (r.out[1]["sum"] + r.out[2]["sum"])[:1280] + sum(r.B(j)["kept"]["M"][:1280] for j in (1, 2))
    return r.go() and not is_key(r, centre(k % P, P))


def one_word(how):
    """A move toward a wholly corrupt list, on the consent of party 1 alone. Party 3 cheats, and the threshold is 3."""
    def play(W):
        g, h = keyed(W, 3, 3, 0x06, (3,)), Group(W, 2, 2, 0x06, (1, 2), 1)
        g.say(("move", g.share()["name"], H(h.com)), [1])
        S, sh = [1, 3] if how == "few" else g.all, g.share(1)["sh"]
        if how == "alone":                                                      # the adversary plays party 2 with no secret of it
            g.p[2] = x = g.p[2].fork().fall()
            x.disk |= dict(dk=bytes(32), hk=bytes(range(64)))
            g.share(2).update(sh=0 * sh, sq=np.zeros(1280, np.int64), keys=g.share(2)["keys"] | {1: bytes(32)})
        r = g.move(h, S, word=False)
        if how == "word":
            return r.go() and opened_key(g, {j: h.share(j) for j in h.all})
        if not r.go("commit"):
            return False
        dealt = r.log[2][1][1]["dealt"]
        M = sum(mul(lagrange([1, 2], j, P), dealt[128 + j][0] - r.p[128 + j].lock(r.B(128 + j), 1, 128 + j)[0]) for j in (1, 2))
        return (mul(unpad(r, 1, r.out[1]["sum"], "pad load", r.B(1)["dg"])[:NK] + M, pow(lagrange(S, 1, P), -1, P)) == sh).all()
    return play


def dealer_key(W):
    """Two moves toward honest lists, each with several honest dealers. The messages of party 1 in rounds of program and loading add up to a multiple of its share less its wide values, and the share of the cheater then gives s1."""
    g, cost = keyed(W, 2, 5, 0x06, (2,)), 0
    for S in ([1, 2, 3, 5], [1, 2, 4]):
        r = g.move(Group(W, 2, 2, 0x06, (), 1), S)
        r.go("program"), r.step()
        tie = unpad(r, 1, r.out[1]["sum"], "pad prep", r.B(2)["at"], r.B(2)["dg"])[:1280] - r.common("program")[0]["sum"][:1280]
        if not r.go("commit"):
            return False
        m, c = unpad(r, 1, r.out[1]["sum"], "pad load", r.B(2)["dg"]), lagrange(S, 1, P) * pow(2, -1, P) % P
        x = m[:1280] + m[NK:] + tie - mul(c, g.share(2)["sh"][:1280])
        cost = cost + np.array([centre((x - c * s) % P, P) for s in range(-4, 5)], float) ** 2
    return (cost.argmin(0) - 4 == W.truth["key", g.p[2].disk["key"]][:1280]).all()


def other_hash(W):
    """A task names the share of its signers beside the hash of another list. The move works if the block gets ready on the true key."""
    g, z = keyed(W), keyed(W, seed=1)
    r = g.block(other=dict.fromkeys(g.all, dict(com=H(z.com))))
    return r.go() and is_key(r, sum(r.B(j)["s1"] for j in g.all))


def retired(W):
    """After the key file, all old machines fall."""
    g, h = keyed(W, bad=()), Group(W, 2, 2, 0x05, (), 1)
    r = g.block()
    r.go(), g.move(h).go()
    f = filed(h)
    [x.retire(**f) for x in g.p.values()]
    return all(x.fall().mem for x in g.p.values()) and is_key(r, sum(r.B(j)["s1"] for j in g.all))


def assembled(r, R, s1):
    """The valid signatures from one response, at the 16 best offsets on each of three files, under the old challenge and under the new one, with no filter on challenges. A change of challenge moves the response by s1."""
    w = (r.K.unpack(R[2][0]) + R["wpub"]) % 2**14
    picks = [r.K.pick(r.K.mu(MSG), R[2][0], R["wpub"], f, k=k, bound=np.inf) for f in (FILE, *POOL[:2]) for k in r.K.ranking(w[0::2] + (w[1::2] << 21), f)[:16]]
    out = {r.K.assemble((R["z"] + r.K.times(y["c"] - R["x"]["c"], s1)) % Q, y, x["o"]) for x in picks for y in (x, R["x"])}
    return {g for g in out if g and r.K.valid(MSG, g)}


def releases(W):
    """Two blocks sign one message beside a cheater. Gives for each response whether it opens, and its valid signatures when the cheater's part of s1 moves it and when the key does."""
    g, out = keyed(W, 2, 3, 0x14, (3,)), []
    for _ in range(2):
        r = g.block()
        r.go()
        out += [(true(r, R), len(assembled(r, R, r.B(3)["s1"])), len(assembled(r, R, r.s[:1280]))) for R in spend(r)]
    return out


def repeats(W):
    """A block on a file whose points repeat gets ready, and no request on it reaches its last round."""
    r = keyed(W, 2, 3, 0x14, ()).block(file=make(np.zeros(256), np.eye(256)[5]))
    return r.go() and not spend(r) and len(r.B(1)["spent"]) == NA
