"""The ideal batch and the signer of moulin_late_inputs.py (proofs/moulin-unaided.md, Table A, and ideas/test-hidden/moulin-unaided-identify.md)."""
import copy

from _moulin_pick import BIG as P, H, Net, Offsets, Party, Q, Real, Refused, SETS, THRESHOLDS, Y, controls, decompose, flow, fmul, functools, gen, hashlib, mul, np, pack, powers, rising, step, take, words
from _moulin_pick import InvalidSignature, mldsa
from _inputs_kit import xor

pick, sample_in_ball = take("_pick", "pick sample_in_ball")
ROW, ROWS = dict(g1=5, th=THRESHOLDS, window=SETS["small"]["window"]), 429
EXT = np.array([[(j - b) * (j - c) * pow((a - b) * (a - c), -1, P) % P for a, b, c in ((1, 2, 3), (2, 1, 3), (3, 1, 2))] for j in range(1, ROWS + 1)], np.int64)
ext = lambda x: mul(EXT, x, P).sum(1) % P
cover = lambda d: (mul(powers(427, ROWS, P)[..., None], d, P).sum(1) % P).T.ravel()[:1280]
vec = lambda x, shape, m=P: isinstance(x, np.ndarray) and x.dtype == np.int64 and x.shape == shape and bool(((0 <= x) & (x < m)).all())
each = lambda xs, n, shape: isinstance(xs, list) and len(xs) == n and all(vec(x, shape) for x in xs)
framed = lambda m: len(m) >= 2 and m[0] == 0 and len(m) >= 2 + m[1]
to_bytes = lambda d: sum(int(x) << 44 * k for k, x in enumerate(d)).to_bytes(17, "little")
of_bytes = lambda b: np.array([int.from_bytes(b, "little") >> 44 * k & 2**44 - 1 for k in range(3)], np.int64)


class Key(Real):
    """A dealt key. Its sharing is named by the string of its key file."""

    def __init__(K, seed):
        super().__init__(seed)
        K.table, K.file = Offsets(K.a), b"\xff" + H("holds", K.pk)

    @functools.lru_cache(256)
    def chosen(K, mu, W):
        x = pick(mu, K.unpack(np.frombuffer(W, np.int64)), K.table)
        return x and dict(k=x[0], w1=x[1], ct=x[2], c=x[3], form=-12 * np.r_[x[3], 49, 2 * x[4][1:]] % P)

    def valid(K, m, sig):
        """The stock verifier. It takes a framed string as message and context, and any other string by its mu."""
        if framed(m):
            return K.verify(m, sig)
        try:
            mldsa.MLDSA65PublicKey.from_public_bytes(K.pk).verify_mu(sig, K.mu(m))
            return True
        except InvalidSignature:
            return False


class Engine:
    """The ideal batch after its final check and the loading of the key: shares of the four kinds of row."""

    def __init__(e, g, K, S, na):
        e.K, e.true, e.part = K, {}, {j: dict(s1=None, attempts={}) for j in S}
        rand = lambda *n: g.integers(0, P, n)

        def split(v, m):
            parts = [g.integers(0, m, np.shape(v)) for _ in S[1:]]
            return [(v - sum(parts)) % m] + parts
        for j, x in zip(S, split(K.s1, Q)):
            e.part[j]["s1"] = x
        for a in range(na):
            (x, u), E, r = K.nonce(g, ROW), K.noise(g, ROW), int(g.integers(P))
            v = dict(x=x, test=np.r_[u, (E + r) % P], mw=rand(768), cells=(np.arange(120) == K.cell(r)).astype(np.int64), phi=rand(3), D=rand(3), Dc=rand(3), Dw=rand(256, 3), Dr=rand(ROWS, 3))
            v |= dict(Mtest=mul(v["test"][:, None], v["D"], P), Mw=mul(v["mw"][:, None], np.repeat(v["Dw"], 3, 0), P), Mcells=mul(v["cells"][:, None], v["Dc"], P), Mr=mul(ext(v["phi"])[:, None], v["Dr"], P))
            for k in v:
                for j, y in zip(S, split(v[k], P)):
                    e.part[j]["attempts"].setdefault(a, {})[k] = y
            e.true[a] = dict(test=v["test"], r=r)

    def scalar(e, a, x): return int((mul(x["form"], e.true[a]["test"][:-1], P).astype(object).sum() + e.true[a]["test"][-1]) % P)
    def bit(e, a, x): return bool(e.K.admitted(e.scalar(a, x), ROW)[e.K.cell(e.true[a]["r"])])


def commit(sid, j, name, rnd, x):
    g = flow(64 + len(x), "commit", sid, j, name, rnd)
    return g[:64] + xor(g[64:], x)


def opened(sid, j, name, c, rnd):
    g = flow(81, "commit", sid, j, name, rnd)
    x = xor(g[64:], c[64:]) if len(c) == 81 and g[:64] == c[:64] else None
    return x if x and x[16] < 16 and (of_bytes(x) < P).all() else None


class Signer(Party):
    """One machine, with a place in the committee of each key."""

    def __init__(s, net, j, keys, pairs, layer, corrupt):
        super().__init__(net, j, corrupt)
        s.j, s.keys, s.pairs, s.layer, s.place, s.consents, s.marks = j, keys, pairs, layer, 1, [], set()
        s.batches, s.R, s.calls, s.newest = {}, {}, {}, None
        s.sk, s.vks = net.sig[j][0], {l: k[1] for l, k in net.sig.items()}

    def holds(s, x):
        if not x:
            raise Refused("holds")

    def forms(s, rule): return s.keeps(rule) or s.corrupt and rule not in s.net.drop      # a cheater forms values as the honest party does

    def stream(s, B, l, size, label): return words(P, size, s.pairs[B["file"], l], min(l, s.j), max(l, s.j), label)

    def pad(s, B, x, *label):
        x = np.array(x)
        for l in set(B["S"]) - {s.j} if s.forms("pads") else ():
            x = x + (1 if l > s.j else -1) * s.stream(B, l, x.size, label).reshape(x.shape)
        return x % P

    # From the application.
    @step("place")
    def serve(s, place): s.place = place; return True

    @step("file", "sid", "msg")
    def approve(s, file, sid, msg): s.consents.append((file, sid, msg)); return True

    @step("file", "sid", "msg")
    def withdraw(s, file, sid, msg):
        """A consent that is spent no longer stands, so the withdrawal ends nothing."""
        if (file, sid, msg) in s.consents:
            s.consents.remove((file, sid, msg))
        return True

    def notice(s, sid, msg):
        """One notice for each consent that stands, or None."""
        B = s.batches.get(sid)
        if B and s.layer and (framed(msg) or msg == B["file"] and msg in s.marks) and s.consents.count((B["file"], sid, msg)) > B["noticed"].count(msg):
            B["noticed"].append(msg)
            B["words"] += 1
            return sid, s.j, B["words"], msg

    @step("file")
    def mark(s, file): s.marks.add(file); return True

    @step("file")
    def retire(s, file):
        """A key file of a higher order."""
        if s.forms("key file ends requests"):
            s.R = {k: R for k, R in s.R.items() if R["B"]["file"] != file}
        s.batches = {k: B for k, B in s.batches.items() if B["file"] != file}
        s.calls = {k: C for k, C in s.calls.items() if C["B"]["file"] != file}
        s.consents = [c for c in s.consents if c[0] != file]
        return True

    def restart(s):
        s.batches, s.R, s.calls, s.consents = ({} if s.forms("memory only") else {s.image["sid"]: copy.deepcopy(s.image)}), {}, {}, []

    # The batch, with an ideal engine.
    @step()
    def nonce(s): s.mine = s.fresh(); return s.mine

    @step("setting")
    def named(s, setting):
        """Round 0 under the layer, where the first part of the task names the setting."""
        s.need(setting_in_the_task=setting == s.place)
        s.mine = s.fresh()
        return s.mine

    @step("file", "S", "na", "nonces")
    def task(s, file, S, na, nonces):
        s.holds(file in s.keys and nonces.get(s.j) == s.mine)
        s.newest, s.mine = dict(sid=H("sid", file, S, na, nonces), file=file, K=file, S=S, place=s.place, key=s.fresh(), at=0, kept={}, listed=set(), noticed=[], words=0), None
        s.batches[s.newest["sid"]] = s.newest
        return True

    @step("s1", "attempts")
    def load(s, s1, attempts):
        B = s.newest
        s.holds(B and B["at"] == 0)
        B |= dict(at=1, s1=s1, A=attempts, dg=B["sid"])
        for a, A in attempts.items():
            A["y"], w = s.keys[B["K"]].lift(A.pop("x"), gen(B["key"], "dither", a), ROW)
            A["out"] = w - A["mw"]
            s.net.truth[B["sid"], s.j, a] = A["y"]
        return list(s.pad(B, [A.pop("out") for A in attempts.values()], "load", B["dg"]))

    @step("dw")
    def loaded(s, dw):
        B = s.newest
        s.holds(B and B["at"] == 1 and each(dw, len(B["A"]), (768,)))
        for A, x in zip(B["A"].values(), dw):
            A["dw"] = x
        B |= dict(at=2, dg=H("view", B["dg"], dw), spent=set())
        s.image = copy.deepcopy(B)
        return True

    # A request.
    def find(s, B, msg):
        fits = lambda c: (c[2] == msg or not s.keeps("consent names the message")) and (c[1] == B["sid"] or not s.keeps("consent names the batch")) and (c[0] == B["file"] or not s.keeps("consent names the sharing"))
        return next((c for c in s.consents if fits(c)), None)

    def spend(s, B, msg):
        c = s.find(B, msg)
        s.need(consent=c is not None)
        if c and s.forms("consent is spent"):
            s.consents.remove(c)
            c[2] in B["noticed"] and B["noticed"].remove(c[2])

    @step("rid", "sid", "attempts", "msg", "mu?", "place?", "note?")
    def one(s, rid, sid, attempts, msg, mu=None, place=None, note=None):
        B = s.batches.get(sid)
        s.holds(B and B["at"] == 2 and rid not in s.R)
        s.need(list_rises=len(attempts) > 0 and rising(attempts), not_spent=not B["spent"] & set(attempts), framed=framed(msg) or msg == B["file"], mark=msg != B["file"] or msg in s.marks)
        s.holds(all(a in B["A"] for a in attempts))
        s.holds(s.corrupt or min(attempts) not in B.setdefault("names", set()))   # a request is named by its sid and least attempt, which no other request has, and rid only routes
        if not place or s.forms("place from the application"):
            place = B["place"] if s.layer and s.forms("the batch keeps the setting") else s.place
        if place == 1:
            s.spend(B, msg)
        B.setdefault("names", set()).add(min(attempts))
        early = note if note and not s.forms("the note is formed") else place == 1
        K = s.keys[B["K"]]
        R = s.R[rid] = dict(at=2, B=B, all=set(attempts), msg=msg, paid=early, mu=mu if mu and not s.forms("mu") else K.mu(msg), dg=H("sign", B["dg"], attempts, msg), A=[dict(B["A"][a], a=a, places={}) for a in attempts])
        if s.forms("spent before round 1"):
            B["spent"] |= set(attempts)
        return s.send(R, 1, [A["mw"] + A["dw"] * (s.j == B["S"][0]) for A in R["A"]])

    def send(s, R, n, xs):
        for t, (A, x) in enumerate(zip(R["A"], xs)):                             # a place is a name, with the label, length and part of its pad
            at = (("online", n, R["dg"], t), len(x))
            A["places"] |= {("round-%d" % n, A["a"]): at + (0, len(x))} if n < 4 else {("round-4", A["a"]): at + (0, 1280), ("delta-0", A["a"]): at + (1280, len(x))}
        return [s.pad(R["B"], x, "online", n, R["dg"], t) for t, x in enumerate(xs)]

    def reply(s, rid, n, x, shape):
        """A failed test, or a reply out of turn, ends the request."""
        R = s.R.pop(rid, None)
        good = R and R["at"] == n and each(x, len(R["A"]), shape)
        if R and not good and s.forms("refusal ends the request"):
            s.erase(R)
        s.holds(good)
        s.R[rid] = R
        R |= dict(at=n + 1, dg=H("view", R["dg"], x))
        return R

    @step("rid", "W")
    def two(s, rid, W):
        R = s.reply(rid, 2, W, (768,))
        for A, w in zip(R["A"], W):
            A["W"], A["x"] = w, s.keys[R["B"]["K"]].chosen(R["mu"], w.tobytes())
        R["dg"] = H("pick", R["dg"], [A["x"] and (A["x"]["k"], A["x"]["ct"]) for A in R["A"]])
        R["A"] = [A for A in R["A"] if A["x"]]
        if not R["A"]:
            del s.R[rid]
            return []
        return s.send(R, 2, [np.array([(mul(A["x"]["form"], A["test"][:-1], P).astype(object).sum() + A["test"][-1]) % P], np.int64) for A in R["A"]])

    @step("rid", "v")
    def three(s, rid, v):
        R, out = s.reply(rid, 3, v, (1,)), []
        K = s.keys[R["B"]["K"]]
        for A, x in zip(R["A"], v):
            rest = (fmul(Y, A["Mw"].reshape(-1, 3, 3), P).sum(1) - fmul((A["W"] - A["dw"]).reshape(-1, 3), A["Dw"], P)).sum(0)
            rest += mul(A["x"]["form"][:, None], A["Mtest"][:-1], P).sum(0) + A["Mtest"][-1] - mul(x[0], A["D"], P)
            A["zero"] = (rest + A["Mcells"][K.admitted(int(x[0]), ROW)].sum(0)) % P
            A["delta"], A["z"] = (A["zero"] - A["Dc"]) % P, (A["y"] + K.times(A["x"]["c"], R["B"]["s1"])) % Q
            out.append(np.r_[A["delta"] - A["phi"], A["zero"] if s.layer and not s.forms("zero check in round 4") else ()].astype(np.int64))
        s.keep(R, False)
        R["seen"] = not s.forms("test in the act that sends") and s.find(R["B"], R["msg"]) is not None
        return s.send(R, 3, out)

    def erase(s, R): R["B"]["kept"] = {a: x for a, x in R["B"]["kept"].items() if a not in {A["a"] for A in R["A"]}}

    def close(s, rid):
        """The last round ends the request and erases its attempts. They go from the batch, and so does each other request that holds one."""
        R = s.R.pop(rid)
        if s.keeps("erased in the last round"):
            R["B"]["A"] = {a: A for a, A in R["B"]["A"].items() if a not in R["all"]}
            s.R = {k: r for k, r in s.R.items() if r["B"] is not R["B"] or not r["all"] & R["all"]}

    def keep(s, R, sent):
        for A in R["A"] if s.layer else ():
            R["B"]["kept"][A["a"]] = dict(delta=A["delta"], z=A["z"], dg=R["dg"], sent=sent, places=A["places"])

    @step("rid", "d", "msg?")
    def four(s, rid, d, msg=None):
        R = s.reply(rid, 4, d, (3,))
        B, mine = R["B"], {A["a"] for A in R["A"]}
        s.keep(R, False)
        try:
            if not s.forms("spent before round 1"):
                s.need(not_spent=not B["spent"] & mine)
            if not (R["paid"] if s.forms("the request's own note") else s.place == 1) and not R["seen"]:
                s.spend(B, msg if msg and not s.forms("kept message") else R["msg"])
        except Refused:
            if s.forms("refusal ends the request"):
                del s.R[rid]
                s.erase(R)
            else:
                R["at"] = 4
            raise
        B["spent"] |= mine
        s.keep(R, True)
        out = [np.r_[A["z"] + cover((A["Mr"] + mul(ext(x)[:, None], A["Dr"], P)) % P), A["zero"] if s.layer else ()].astype(np.int64) for A, x in zip(R["A"], d)]
        s.close(rid)
        return s.send(R, 4, out)

    # A call on attempts: steps 1 and 2, the entries of step 3, and step 5.
    def echoes(s, B, name, dg, got, own):
        s.holds(set(got) == set(B["S"]))
        s.need(own_entry=got[s.j][0] == own, echo=lambda: all(s.net.valid(s.vks[l], sig, "echo", name, l, dg, x) for l, (x, sig) in got.items() if l != s.j))

    @step("sid", "units", "hashes")
    def agree(s, sid, units, hashes):
        B = s.batches.get(sid)
        s.holds(s.layer and B and B["at"] == 2 and units and rising(units) and all(a in B["kept"] for a in units))
        s.need(sent_round_4=all(B["kept"][a]["sent"] for a in units), listed_once=not B["listed"] & set(units))
        s.holds(units[0] not in B.setdefault("calls", set()))                    # a call is named by its sid and least unit, which no other call has
        B["calls"].add(units[0])
        B["listed"] |= set(units)
        dg, name = H("call", sid, units, hashes), ("call-agree", units[0])
        x = s.pad(B, [B["kept"][a]["delta"] for a in units], "check", dg)
        rnd = [flow(64, B["key"], "check-rnd", dg, y) for y in x]
        own = ([B["kept"][a]["dg"] for a in units], [commit(sid, s.j, (units[0], a), r, to_bytes(y)) for a, r, y in zip(units, rnd, x)])
        s.calls[sid, units[0]] = dict(at=1, B=B, units=units, hashes=hashes, start=dg, dg=dg, rnd=rnd, own=own)
        return own, s.net.sign(s.sk, "echo", name, s.j, dg, own)

    @step("sid", "unit", "got")
    def agreed(s, sid, unit, got):
        C = s.calls.pop((sid, unit), None)
        s.holds(C and C["at"] == 1)
        s.echoes(C["B"], ("call-agree", unit), C["dg"], got, C["own"])
        s.need(equal_digests=all(x[0] == C["own"][0] for x, _ in got.values()))
        s.calls[sid, unit] = C | dict(at=2, dg=H("view", C["dg"], {l: x for l, (x, _) in got.items()}), com={l: x[1] for l, (x, _) in got.items()})
        return C["rnd"], s.net.sign(s.sk, "echo", ("call-open", unit), s.j, s.calls[sid, unit]["dg"], C["rnd"])

    @step("sid", "unit", "got")
    def show(s, sid, unit, got):
        C = s.calls.pop((sid, unit), None)
        s.holds(C and C["at"] == 2 and all(len(x) == len(C["units"]) for x, _ in got.values()))
        s.echoes(C["B"], ("call-open", unit), C["dg"], got, C["rnd"])
        out = {}
        for t, a in enumerate(C["units"]):
            x = [opened(sid, l, (unit, a), C["com"][l][t], got[l][0][t]) for l in got]
            s.holds(all(x))
            if not (sum(of_bytes(y) for y in x) % P).any() or not s.keeps("check in the call"):
                out[a] = C["B"]["kept"][a]["z"]
        if len(out) < len(C["units"]) and not s.forms("a failed check leaves the call open"):
            raise Refused("check in the call")
        places = {k: x for a in C["units"] for k, x in C["B"]["kept"][a]["places"].items() if k[0] != "round-4" or a in out}
        places |= {("opened", a): (("check", C["start"]), 3 * len(C["units"]), 3 * t, 3 * t + 3) for t, a in enumerate(C["units"])}
        s.calls[sid, unit] = C | dict(at=3, dg=H("view", C["dg"], {l: x for l, (x, _) in got.items()}), places=places)
        return out

    def entry(s, C, l):
        B, dg = C["B"], C["dg"]
        pw = sum(int(mul(words(P, hi - lo, "call-weights", dg, k), s.stream(B, l, size, label)[lo:hi], P).astype(object).sum()) for k, (label, size, lo, hi) in C["places"].items())
        return (pw + int(s.stream(B, l, 1, ("claim", B["sid"], C["units"][0]))[0])) % P

    def weigh(s, C, coin, places):
        s.holds(H("coin", coin) == C["hashes"][0])
        if places and not s.forms("places are formed"):
            C["places"] = {k: x for k, x in C["places"].items() if k in places}
        C |= dict(at=4, dg=H("coin", C["dg"], coin))
        C["en"] = {l: s.entry(C, l) for l in C["B"]["S"] if l != s.j}
        s.calls[C["B"]["sid"], C["units"][0]] = C
        return C["en"], s.net.sign(s.sk, "pads", s.j, C["dg"], C["en"])

    @step("sid", "unit", "coin", "places?")
    def claim(s, sid, unit, coin, places=None):
        C = s.calls.pop((sid, unit), None)
        s.holds(C and C["at"] == 3)
        return s.weigh(C, coin, places)

    @step("sid", "unit", "peer", "entries", "sig", "dg?")
    def dispute(s, sid, unit, peer, entries, sig, dg=None):
        C = s.calls.get((sid, unit))
        s.holds(C and C["at"] == 4 and peer in C["en"] and set(entries) == set(C["B"]["S"]) - {peer} and all(0 <= x < P for x in entries.values()))
        dg = dg if dg and not s.forms("own digest in a dispute") else C["dg"]
        s.need(signature_in_a_dispute=s.net.valid(s.vks[peer], sig, "pads", peer, dg, entries), entry_is_false=entries[s.j] != C["en"][peer])
        return s.pairs[C["B"]["file"], peer]


class Old(Signer):
    """An old party in the rounds of a resharing after the final check, with the call on the loading. The values under the pads are random, and honest check shares add up to zero."""
    ROUNDS = ("load", "seed", "seed-commit", "seed-open", "sums", "convert-commit", "convert-open")

    @step("sid", "file", "S", "checks")
    def begin(s, sid, file, S, checks):
        s.B = s.batches[sid] = dict(sid=sid, file=file, S=S, dg=sid, at=0, key=s.fresh(), checks=checks, places={}, listed=set(), ended=False)
        return s.next()

    def next(s):
        B = s.B
        name, dg = s.ROUNDS[B["at"]], B["dg"]
        if name.endswith("commit"):
            B["x"], B["held"] = s.pad(B, B["checks"][name], "check", dg), (("check", dg), 3, 0, 3)
            B["rnd"] = flow(64, B["key"], "check-rnd", dg, B["x"])
            B["own"] = commit(B["sid"], s.j, name, B["rnd"], to_bytes(B["x"]))
        elif name.endswith("open"):
            B["own"], B["places"]["check", name] = B["rnd"], B["held"]
        else:
            B["places"][name, 0] = ((name, dg), 8, 0, 8)
            return s.pad(B, words(P, 8, B["key"], name), name, dg)
        return B["own"], s.net.sign(s.sk, "echo", name, s.j, dg, B["own"])

    @step("got")
    def go(s, got):
        B = s.B
        s.need(the_mark_ends_the_run=not B["listed"])
        s.holds(not B["ended"])
        name, B["ended"] = s.ROUNDS[B["at"]], True
        if "-" in name:
            s.echoes(B, name, B["dg"], got, B["own"])
            got = {l: x for l, (x, _) in got.items()}
        else:
            s.holds(vec(got, (8,)))
        if name.endswith("commit"):
            B["com"] = got
        if name.endswith("open"):
            x = [opened(B["sid"], l, s.ROUNDS[B["at"] - 1], B["com"][l], got[l]) for l in got]
            s.holds(all(x) and not (sum(of_bytes(y) for y in x) % P).any())
        B |= dict(at=B["at"] + 1, dg=H("view", B["dg"], got), ended=B["at"] == 6)
        return True if B["ended"] else s.next()

    @step("units", "hashes")
    def call(s, units, hashes):
        B = s.B
        s.holds(units == [255] and not B["ended"] and not B["listed"])
        s.need(at_an_echo_of_openings=s.ROUNDS[B["at"]].endswith("open"))
        B["listed"].add(255)
        dg = H("call", B["sid"], units, hashes)
        s.calls[B["sid"], 255] = dict(at=1, B=B, units=units, hashes=hashes, dg=dg, own=B["dg"])
        return B["dg"], s.net.sign(s.sk, "echo", "call-agree", s.j, dg, B["dg"])

    @step("got", "coin")
    def called(s, got, coin):
        C = s.calls.pop((s.B["sid"], 255), None)
        s.holds(C and C["at"] == 1)
        s.echoes(s.B, "call-agree", C["dg"], got, C["own"])
        s.need(equal_digests=all(x == C["own"] for x, _ in got.values()), digests_again=s.B["dg"] == C["own"])
        return s.weigh(C | dict(dg=H("view", C["dg"], {l: x for l, (x, _) in got.items()}), places=dict(s.B["places"])), coin, None)
