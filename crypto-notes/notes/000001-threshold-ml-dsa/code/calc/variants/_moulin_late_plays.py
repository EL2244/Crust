"""Moves for moulin_late_inputs.py. Party 1 is honest. Each play gives True if the move worked."""
from _moulin_late_lead import *

MSG2 = b"\0\3ctxsecond block"


def forge(how):
    """A valid signature for which party 1 holds no fitting consent when it sends round 4, or which it sends after a key file of a higher order, or, with its consent, on an unframed string (file) or on a key file whose mark it lacks (mark)."""
    def play(W):
        C = Lead(W, 4, (3, 4)) if how == "batch" else Lead(W, places={1: 1} if how == "retired" else None)
        B = C.batch(S=[1, 3, 4]) if how == "batch" else C.batch(K=how == "sharing")
        A = C.batch(4, [1, 2, 3]) if how == "batch" else B
        for a in range(8):
            msg, one, four = dict(file=b"\xff" + H("higher order"), mark=ONE).get(how, OTHER), {}, {}
            if how in ("message", "kept", "mu"):
                C.approve(B, MSG)
            if how in ("batch", "sharing", "file", "mark", "withdrawn", "place", "retired"):
                C.approve(A, msg, [1], **dict(file=ONE) if how == "sharing" else {})
            one = dict(place=dict(place=1), note=dict(note=True), mu=dict(mu=KEYS[0].mu(OTHER))).get(how, {})
            R = C.upto(B, [a], MSG if how == "mu" else msg, **one)
            if how == "setting":
                C.p[1].serve(place=1)
            if how in ("withdrawn", "place"):                                   # at setting 4, before the last round
                C.approve(B, msg, [1], "withdraw")
            if how == "retired":                                                # at setting 1, where each request spends its consent before the key file comes
                C.approve(B, msg, [1] * 7)
                Rs = [R] + [C.upto(B, [b], msg) for b in range(1, 8)]
                C.p[1].retire(file=ONE)
                return any(C.signed(B, msg, C.four(r)) for r in Rs if r)
            if R and C.signed(B, msg, C.four(R, **dict(msg=MSG) if how == "kept" else {})):
                return True
            C.p[1].serve(place=4)
    return play


def again(W):
    """One consent, and signatures from two open requests."""
    C = Lead(W)
    B = C.batch()
    R = [C.upto(B, [0, 1, 2, 3]), C.upto(B, [4, 5, 6, 7])]
    C.approve(B)
    return all(C.signed(B, MSG, C.four(r)) for r in R)


def twice(how):
    """The reply that opened a true response also opens a second one on this nonce. A second request lists a lower attempt too, so that it has a name of its own."""
    def play(W):
        C = Lead(W)
        B = C.batch(16)
        for a in range(1, 16, 2):
            C.approve(B)
            if how == "list":
                R = C.upto(B, [a, a], bend=(1,))
                out = C.four(R, [R["d"][0]] * 2) if R and len(R["d"]) == 2 else []
            else:
                R = C.upto(B, [a])
                out = C.four(R) if R else []
                if how == "restart" and C.signed(B, MSG, out):
                    for j in B["S"]:
                        C.p[j].restart()
                C.approve(B, MSG2)
                again = C.upto(B, [a - 1, a], MSG2)
                out += C.four(again, [again["d"][0], R["d"][0]]) if R and again else []
            if C.key(B, out):
                return True
    return play


def both(W):
    """Two requests on one attempt, under two names, wait before the last round, and the reply of the first goes to both."""
    C = Lead(W)
    B = C.batch(16)
    for a in range(1, 16, 2):
        R = [C.upto(B, [a]), C.upto(B, [a - 1, a], MSG2)]
        C.approve(B), C.approve(B, MSG2)
        if all(R) and C.key(B, C.four(R[0]) + C.four(R[1], [R[1]["d"][0], R[0]["d"][0]])):
            return True


def probed(W):
    """Eight requests with no consent, each with a name and a message of its own, hold the attempts 8 to 15 and show the keys of their test rows and cell rows. The reply that they give opens rejected responses in a ninth request."""
    C = Lead(W)
    B, top, reply = C.batch(16), list(range(8, 16)), []
    R = [C.upto(B, top)] + [C.upto(B, [k] + top, OTHER + b" %d" % k, shift=k * P // 8 or 1) for k in range(8)]
    if all(R):
        for t in range(8):
            d = [R[0]["d"][t]] + [r["d"][t + 1] for r in R[1:]]
            X = [x for k in range(1, 8) for x in [(d[k + 1] - d[0] + mul(k * P // 8, d[0] - d[1], P)) % P] if x.any()]
            reply.append((d[0] + X[0]) % P if X else d[0])
        C.approve(B)
        return C.leak(B, C.four(R[0], reply))


def apart(how, told=False):
    """Two honest signers, of which the second has no consent or another one. The judge looks for a signature, which cannot form here with pads or without.
    With told it hands over the unpadded round 4 of the second signer, which sent nothing, and the cheater takes off its own pads, as a control of the play."""
    def play(W):
        C = Lead(W, 3, (3,))
        B = C.batch()
        for a in range(8):
            C.approve(B, MSG, [1])
            C.approve(B, MSG2, [2])
            R = C.upto(B, [a], other={2: dict(msg=MSG2)} if how == "message" else {})
            more = 0
            if R and told:
                A, own = C.p[2].R[R["rid"]]["A"][0], C.p[3].R[R["rid"]]
                more = A["z"] + cover((A["Mr"] + mul(ext(R["d"][0])[:, None], A["Dr"], P)) % P)
                more += C.p[3].forms("pads") * C.p[3].stream(own["B"], 2, 1280, ("online", 4, H("view", own["dg"], R["d"]), 0))
            got = R and {j: C.p[j].four(rid=R["rid"], d=R["d"]) for j in B["S"]}
            z = got and (more + sum(x[0] for x in got.values() if x)) % P % Q
            if R and any(C.signature(B, m, x, z) for m in (MSG, MSG2) for x in [R["on"][0][1]]):
                return True
    return play


def second_reply(W, told=False):
    """A false reply that finds no consent, and then a true one that finds one. With told the judge hands over the hidden sum of the check shares, which the second reply takes off, as a control of the play."""
    C = Lead(W)
    B = C.batch()
    for a in range(8):
        R = C.upto(B, [a])
        false, then = [(R["d"][0] + 1) % P], told and [(R["d"][0] - sum(C.p[j].R[R["rid"]]["A"][0]["delta"] for j in B["S"])) % P]
        C.p[1].four(rid=R["rid"], d=false)
        for j in C.bad:
            C.p[j].R[R["rid"]]["dg"] = H("view", C.p[j].R[R["rid"]]["dg"], false)
        C.approve(B)
        out = C.four(R, then)
        W.far += len(out)
        if C.leak(B, out):
            return True
        C.approve(B, MSG, [1], "withdraw")                                      # so that the next false reply finds none


# Under the layer.
def called(how):
    """A call in place of round 4, beside an attempt that was sent, or after a reply that found no consent or failed C3. A try works if the test accepts the attempt that has no consent."""
    def play(W):
        C = Lead(W, layer=True)
        B = C.batch(16)
        for a in range(0, 16, 2):
            R = [C.upto(B, [a]), C.upto(B, [a + 1], OTHER)]
            C.approve(B)
            C.four(R[0])
            if how == "refused":
                C.four(R[1])
            if how == "short":
                C.p[1].four(rid=R[1]["rid"], d=[])
            if C.signed(B, OTHER, [x for x in C.call(R, [a, a + 1] if how == "beside" else [a + 1]) if x[0] == a + 1]):
                return True
    return play


def bits(W):
    """The accept bits of eight attempts on a message with no consent."""
    C = Lead(W, layer=True)
    B = C.batch()
    R = [C.upto(B, [a], OTHER) for a in range(8)]
    guess = [bool(r["ahead"][0].any() if len(r["ahead"][0]) else r["d"][0][0] & 1) for r in R]
    true = [B["E"].bit(*r["on"][0]) for r in R]
    return guess == true and len(set(true)) == 2


def missed(how):
    """A call on a rejected attempt whose round 4 was sent shows the response."""
    def play(W):
        C = Lead(W, layer=True)
        B = C.batch(16)
        for a in range(1, 16, 2):
            R = C.upto(B, [a - 1, a])
            C.approve(B)
            C.four(R)
            if R["zero"][1].any():
                continue
            if how == "plain":
                out = C.call([R], [a])
            if how == "again":                                                  # the first call stays open, and the second one has a name of its own
                C.call([R], [a])
                own = C.p[2].batches[B["sid"]]["kept"][a]["delta"]
                out = [x for x in C.call([R], [a - 1, a], {a: (own - C.sum[a]) % P}) if x[0] == a]
            if how == "own":                                                    # the entry of party 1 is replaced by a share that closes the sum
                rnd = W.rng.bytes(64)

                def swap(n, got, j=1):
                    if n == 0:
                        rest = sum(of_bytes(opened(B["sid"], l, (a, a), got[l][0][1][0], C.p[l].calls[B["sid"], a]["rnd"][0])) for l in C.bad)
                        return got | {j: ((got[j][0][0], [commit(B["sid"], j, (a, a), rnd, to_bytes(-rest % P))]), got[j][1])}
                    return got | {j: ([rnd], got[j][1])}
                out = C.call([R], [a], swap=swap)
            if C.leak(B, out):
                return True
    return play


def unsigned(told=False):
    """Each of two honest signers gets a list of its own, with a false entry for the other, on a rejected attempt. One of them shows its response.
    Each false entry closes the sum on a guess of the receiver's share. Party 2 opens first, and the list of party 1 then holds the share that it showed under a new commitment. With told the judge hands over the hidden share, as a control of the play."""
    def play(W):
        C = Lead(W, 3, (3,), True)
        B = C.batch()
        sid = B["sid"]
        for a in range(8):
            R = C.upto(B, [a])
            C.approve(B)
            C.four(R)
            if R["zero"][0].any():
                continue
            got = C.ask(B["S"], "agree", sid=sid, units=[a], hashes=[H("coin", W.rng.bytes(64)), H("coin", W.rng.bytes(64))])
            share = lambda j, r: of_bytes(opened(sid, j, (a, a), got[j][0][1][0], r[0]))
            start, r3 = C.p[3].calls[sid, a]["dg"], C.p[3].calls[sid, a]["rnd"]
            dg, rnd, opens, guess = {}, {}, {}, 0
            for j, l in ((2, 1), (1, 2)):
                guess, rnd[l] = share(j, C.p[j].calls[sid, a]["rnd"]) if told else guess, W.rng.bytes(64)
                own = got | {l: ((got[l][0][0], [commit(sid, l, (a, a), rnd[l], to_bytes((-share(3, r3) - guess) % P))]), got[l][1])}
                dg[j], opens[j] = H("view", start, {i: x for i, (x, _) in own.items()}), C.p[j].agreed(sid=sid, unit=a, got=own)
                guess = -share(j, opens[j][0]) - share(3, r3) if opens[j] else 0
            if all(opens.values()):
                out = [C.p[j].show(sid=sid, unit=a, got={j: opens[j], l: ([rnd[l]], opens[l][1]), 3: (r3, W.sign(C.p[3].sk, "echo", ("call-open", a), 3, dg[j], r3))}) for j, l in ((2, 1), (1, 2))]
                W.far += None not in out
                if any(out):
                    return True
    return play


def blamed(how):
    """An honest coordinator finds an honest party absent."""
    def play(W):
        setting = 1 if how == "setting" else 4
        C = Lead(W, 3, (3,), True, {j: setting for j in (1, 2, 3)} | ({1: 1} if how == "mixed" else {}), False)
        B, msg = C.batch(4, setting=setting), dict(file=ONE, unframed=b"\2").get(how, MSG)
        if not B:
            return False
        if how == "changed":
            C.p[1].serve(place=1)
        if how == "file":                                                       # all consent, and party 1 has no mark
            C.approve(B, msg)
            C.ask([2, 3], "mark", file=ONE)
            C.notices(B, msg)
        (R, gone), (R2, _) = C.first(B, [0], msg, setting), C.first(B, [1], msg, setting)
        C.approve(B, who=[2, 3] if how == "none" else None)
        C.notices(B)
        if how == "check":                                                      # the cheater spoils round 4 and commits to a false check share
            four = C.p[3].four
            C.p[3].four = lambda **m: [(x + W.rng.integers(0, P, x.shape)) % P for x in four(**m)]
            C.last(R)
            C.call([R], [0], {0: W.rng.integers(0, P, 3)})
            return 1 in C.absent(lambda: C.entries(B, 0))[1]
        return 1 in gone + [j for r in (R, R2) if r for j in C.last(r)[1]]
    return play


def paired(how):
    """The stored key of the honest pair 1, 2 opens in a dispute after a call on an attempt."""
    def play(W):
        C = Lead(W, 3, (3,), True)
        B, seen = C.batch(4), []
        for a in (0, 1):
            R = C.upto(B, [a], split=how == "split")
            C.approve(B)
            C.four(R)
            C.call([R], [a])
            en = C.entries(B, a, {2: dict(places=[("round-1", a)])} if how == "places" else {})
            seen.append((en, en and C.p[3].calls[B["sid"], a]["dg"]))
        if how == "false" and en:
            en = {i: ({l: (y + 1) % P for l, y in x.items()}, g) for i, (x, g) in en.items()}
        return C.pair(C.disputes(B["sid"], 1, seen[0][0], dg=seen[0][1]) if how == "old" else C.disputes(B["sid"], 1, en))
    return play


def tail(W, bad, upto):
    """A resharing after its final check, up to the messages of round upto."""
    C, sid = Lead(W, 3, bad, True, kind=Old), W.rng.bytes(32)
    x = {n: W.rng.integers(0, P, (2, 3)) for n in ("seed-commit", "convert-commit")}
    got = {j: C.p[j].begin(sid=sid, file=ONE, S=[1, 2, 3], checks={n: y[j - 1] if j < 3 else -y.sum(0) % P for n, y in x.items()}) for j in C.all}
    C.reply = lambda got, n: got if "-" in Old.ROUNDS[n] else sum(got.values()) % P
    for n in range(upto):
        got = C.ask(C.all, "go", got=C.reply(got, n))
    return C, sid, got


def loading(upto, when):
    """Party 2 alone gets the reply to round upto, before the call or after its echo. Then the two honest entries differ."""
    def play(W):
        C, sid, got = tail(W, (3,), upto)
        coin = W.rng.bytes(64)
        ahead = lambda: C.p[2].go(got=C.reply(got, upto))
        when == "before" and ahead()
        echo = C.ask(C.all, "call", units=[255], hashes=[H("coin", coin), H("coin", W.rng.bytes(64))])
        when == "after" and ahead()
        return C.pair(C.disputes(sid, 255, echo and C.ask(C.all, "called", got=echo, coin=coin)))
    return play


def honest_tail(upto):
    """A run to its end, or a call in which all entries agree and no key opens."""
    def run(W):
        C, sid, got = tail(W, (), upto)
        if upto == 7:
            return all(x is True for x in got.values())
        coin = W.rng.bytes(64)
        en = C.ask(C.all, "called", got=C.ask(C.all, "call", units=[255], hashes=[H("coin", coin), bytes(32)]), coin=coin)
        return not W.refused and all(en[i][0][j] == en[j][0][i] for i in en for j in en if i != j)
    return run
