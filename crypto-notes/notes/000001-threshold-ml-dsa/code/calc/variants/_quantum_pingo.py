"""The forms on paper of proofs/pingo-quantum-database.md (Table A), on the parties of late_pingo_inputs.py: listed pairs and the hour."""
import _late_pingo_keys as K
from _late_pingo_lead import *

HOUR = 3600
ONE_BIT = ((148, 13), (156, 14), (96, 12), (161, 14), (221, 15), (121, 13), (183, 14), (142, 13), (180, 14), (217, 15), (238, 16), (184, 14), (209, 15), (253, 16), (224, 15), (303, 18))
NO_BASE = ((171, 14), (181, 14), (140, 13), (186, 14), (249, 16), (178, 14), (239, 16), (209, 15), (262, 17), (312, 18), (275, 17), (214, 15), (242, 16), (292, 17), (329, 18), None)
FALLS = {("ramp", 13, 19, 13): {(181, 14)}, ("ramp", 17, 25, 17): {(218, 15), (212, 16), (222, 16)}}
LISTS = {x: ({PAIRS[x], RAISED.get(x), a, b} | FALLS.get(x, set())) - {None} for x, a, b in zip(ROWS, ONE_BIT, NO_BASE)}
MINE = {"own line", "one pair", "list in round 1", "list at a start", "list at a verifier", "window from the pair", "form from the code", "hour", "own clock", "true clock", "time before the opening",
        "hour at the true clock", "set once", "whole request", "refusal ends"}


class Clocked(World):
    """now is the true time in seconds, and back holds the clocks that the adversary has set back."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.now, n.back = 0, {}

    def set_back(n, parties, by):
        """The premise: the clock of one honest party stays true."""
        n.met.add("true clock")
        n.back.update({i: by for i in (parties if "true clock" in n.drop else parties[1:])})


class Mine:
    """Rules of the bases always run. (V1) reads the listed pairs."""

    where = None

    def keeps(s, rule): return super().keeps(rule) if rule in MINE else not s.corrupt
    def forms(s, rule): return super().forms(rule) if rule in MINE else True

    def read(s, d):
        s.base(d.keys() == K.FIELDS and d["version"] in (PLAIN, LATE) and d["line"] in ROWS, "V1")
        line, pair = d["line"], (d["level"], d["chain"])
        own = LISTS[line] if s.keeps("list " + s.where) else {PAIRS[line], RAISED.get(line, PAIRS[line]) if d["version"] == LATE else PAIRS[line]}
        parts = pair[0] in {x[0] for x in own} and pair[1] in {x[1] for x in own}
        s.need(own_line=parts, one_pair=pair in own or not parts and any(pair in x for x in LISTS.values()))
        s.base(d["version"] != LATE or d["opening"] == "masked" or pair in (PAIRS[line], RAISED.get(line)), "V1")
        K.Holder.read(s, d | dict(level=PAIRS[line][0], chain=PAIRS[line][1]))
        s.d, s.did = d, H("description", d)


class Taker(Mine, Verifier):
    where = "at a verifier"


class Member(Mine, Signer):
    where = "at a start"

    def passes(s, b, k, scores):
        low, top = window(s.d if s.forms("window from the pair") else dict(level=PAIRS[s.d["line"]][0]))
        return low <= (s.coins[b, k] + sum(scores)) % 2**13 < top


class Chief(Mine, Lead):
    where = "at a start"

    def __init__(s, net, key, S=()):
        Lead.__init__(s, net, key)
        s.S, s.who = S, {i: Member(net, i) for i in S}
        for p in s.who.values():
            p.again = False
        s.up = all([p.load(description=key[0], string=key[1][i - 1], certificate=key[3]) for i, p in s.who.items()])


class Maker(Mine, K.Run):
    """A run of key generation. code is the form of rounds 3 to 5 in the build: padded, bare or hour."""

    where = "in round 1"

    def __init__(s, net, i, keys, corrupt=False, code="padded"):
        super().__init__(net, i, keys, corrupt)
        s.code, s.read_at, s.opened = code, None, None

    def clock(s, told=None): return told if told is not None and not s.keeps("own clock") else s.net.now - s.net.back.get(s.i, 0)
    def value(s, kind, index): return np.frombuffer(H("draw", s.run, kind, int(index), size=32), np.uint8)
    def same(s, a, b, kem): return H("same", s.sid, a, b, *kem, s.root((a, b)), size=32)

    @step("description", "form?")
    def one(s, description, form=None):
        s.turn(1)
        s.read(description)
        s.base(description["keys"][s.i - 1] == s.keys["public"], "V1")
        s.hold(s.i)
        if form:
            s.code = s.code if s.forms("form from the code") else form
        s.others, s.run = [j for j in s.all if j != s.i], s.fresh(64)
        s.coin, s.seeds = s.fresh(64), np.zeros((len(s.held), 32), np.uint8)
        for at, m in enumerate(np.flatnonzero(s.own)):
            s.seeds[at] = s.value("seed", m) if s.dealer[m] == s.i else 0
        s.cm, s.out, s.at = H("coin", s.did, s.i, s.coin), {j: s.net.encaps(description["keys"][j - 1][1], s.fresh()) for j in s.others}, 2
        return s.deal()

    def deal(s):
        parcels = {}
        for j in s.others:
            plain = s.seeds[s.between(s.i, j)].tobytes()
            box = xor(plain, H("pad", s.did, s.i, j, s.cm, *s.out[j], size=len(plain)))
            parcels[j] = s.out[j][0], box, H("tag", s.did, s.i, j, s.cm, *s.out[j], box, size=32)
        return s.cm, parcels

    @step("digests", "parcels")
    def two(s, digests, parcels):
        s.turn(2)
        s.base(len(digests) == s.n and sized(digests, 64) and digests[s.i - 1] == s.cm and sorted(parcels) == s.others, "V2")
        s.cms, s.sid, got = digests, H("view", s.did, digests), {}
        for j, (ct, box, tag) in parcels.items():
            got[j], a = (ct, s.net.decaps(s.keys["dk"], ct)), s.between(j, s.i)
            s.base(len(box) == 32 * a.sum() and tag == H("tag", s.did, j, s.i, digests[j - 1], *got[j], box, size=32), "V2")
            s.seeds[a] = np.frombuffer(xor(box, H("pad", s.did, j, s.i, digests[j - 1], *got[j], size=len(box))), np.uint8).reshape(-1, 32)
        s.at = 3
        return s.coin, {j: s.same(s.i, j, got[j]) for j in s.others}

    @step("tosses", "tags")
    def three(s, tosses, tags):
        out = K.Run.three.__wrapped__(s, tosses, tags)
        if s.code != "padded":
            s.sd = s.op + s.fresh()
            s.sent = H("commit", s.sid, s.i, s.sd)
        return out if s.code == "padded" else s.sent

    def finish(s, lst, phi, total):
        rec = s.did + s.sid + lst + s.salt + s.rho + ml.pack(phi, 10) * s.ramp + ml.pack((total - image(s.A, phi * INV % Q)) % Q, 23)
        s.kid = H("id", rec)
        s.string = bytes([s.i]) + rec + s.seeds.tobytes() + H("store", s.kid, s.i, s.seeds, size=32)
        return s.net.sign(s.keys["sk"], "pingo/certify", s.kid, s.i)

    @step("digests", "now?")
    def opens(s, digests, now=None):
        """Round 4 behind a bare commitment."""
        s.turn(4)
        s.base(s.code in ("bare", "hour") and len(digests) == s.n and sized(digests, 64) and digests[s.i - 1] == s.sent, "V6")
        s.coms, s.opened, s.at = digests, s.clock(now) if s.keeps("time before the opening") else None, 5
        return s.sd

    @step()
    def delivered(s):
        """A word of the coordinator that the opening has arrived. Only a build that starts its hour here reads it."""
        s.opened = s.clock() if s.opened is None else s.opened

    @step("first")
    def head(s, first):
        """The first bytes of the request of round 5."""
        s.read_at = None if s.keeps("whole request") else s.clock()

    def hand(s, name, **msg):
        """The host picks the run that waits for this round, and a refusal ends it. A message for no such run changes nothing."""
        at = s.at
        if at != dict(two=2, three=3, five=5, closes=5).get(name, 4):
            s.opened = s.clock() if (name, at) == ("opens", 5) and not s.keeps("set once") else s.opened
            return s.net.refused.append((s.name, name, "base no run"))
        out = getattr(s, name)(**msg)
        s.at = s.at if out else at if name == "closes" and not s.keeps("refusal ends") else None
        return out

    @step("strings", "now?")
    def closes(s, strings, now=None):
        s.turn(5)
        if s.code == "hour":
            now = s.clock(now) if s.read_at is None else s.read_at
            s.need(hour=now - (now if s.opened is None else s.opened) <= HOUR)
        cut = 3520 * s.ramp
        s.base(len(strings) == s.n and sized(strings, cut + 4416 + 32) and all(H("commit", s.sid, j, x) == c for j, x, c in zip(s.all, strings, s.coms)), "V7")
        imgs = [unpack(x[cut:-32], 23) for x in strings]
        s.base(all((x < Q).all() for x in imgs), "V7")
        return s.finish(H("list", s.sid, s.coms), sum(unpack(x[:cut], 10) for x in strings) % 1024 if cut else np.zeros(N1 + N2, np.int64), sum(imgs))


class Scene:
    """One description and the wire of a key generation. A move may change what was sent, or what each party is shown."""

    def __init__(z, net, line, C=(), code="padded", **change):
        z.net, z.C, z.code, z.keys, z.wire = net, C, code, [enrol(net) for _ in range(line[2])], {}
        z.codes, z.gap = {}, 0  # other builds at some parties, and the seconds between two openings
        z.d = describe(line, z.keys, **dict(version=PLAIN, opening="open" if line[0] in K.EITHER and change.get("version") != LATE else "masked") | change)

    def make(z, move=lambda *a: None, ask={}, extra={}):
        """Starts again after a failed key check. True if a verifier takes record and certificate."""
        for _ in range(6):
            before = len(z.net.refused)
            z.runs = runs = [Maker(z.net, i, k, i in z.C, z.codes.get(i, z.code)) for i, k in enumerate(z.keys, 1)]
            z.good, sent = [r for r in runs if not r.corrupt], [r.one(description=z.d, **ask) for r in runs]
            code = None in sent or z.good[0].code
            last = (("four", "pairs"), ("five", "strings")) if code == "padded" else (("opens", "digests"), ("closes", "strings"))
            for name, *fields in (("two", "digests", "parcels"), ("three", "tosses", "tags"), *last):
                if None in sent:
                    break
                move(z, name, sent, None)
                z.wire[name] = list(sent)
                views = [[[x[0] for x in sent], {j: x[1][r.i] for j, x in enumerate(sent, 1) if j != r.i}] if len(fields) == 2 else [list(sent)] for r in runs]
                move(z, name, sent, views)
                sent = []
                for r, v in zip(runs, views):
                    z.net.now += z.gap if name == "opens" and sent else 4
                    sent.append(r.hand(name, **dict(zip(fields, v)), **extra.get(name, {})))
            good = z.good[0]
            if all(sent[r.i - 1] for r in z.good):
                z.rec, z.kid = good.string[1:1 + good.size], good.kid
                z.cert = [z.net.sign(k["sk"], "pingo/certify", z.kid, i) if i in z.C else x for i, (k, x) in enumerate(zip(z.keys, sent), 1)]
                z.key, z.taker = (z.d, [getattr(r, "string", None) for r in runs], z.rec, z.cert), Taker(z.net, "v")
                return bool(z.taker.take(description=z.d, kid=z.kid, record=z.rec, certificate=z.cert))
            if {x[2] for x in z.net.refused[before:]} != {"base V5"}:
                return False
        return False
