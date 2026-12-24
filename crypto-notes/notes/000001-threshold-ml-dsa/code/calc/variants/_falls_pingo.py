"""Key generation under falls (proofs/pingo-adaptive-keys.md) and the forms of section 6 of proofs/pingo-quantum.md (Table A), on the parties of late_pingo_inputs.py."""
import _late_pingo_keys as K
from _late_pingo_keys import enc
from _late_pingo_lead import *
from _quantum_pingo import NO_BASE
from _shared_lack import DITHER, add, cheater, honest as score

STILL, FALLING, IMG, FRAC = 49, 50, 4416, 3520
NO_BASE_FALLS = ((213, 15), (225, 16), (168, 14), (231, 16), (306, 18), (209, 15), (286, 17), (243, 16), (305, 18), (365, 20), (342, 19), (266, 17), (301, 18), (364, 20), (386, 20), None)
NEW = {STILL: (PLAIN, dict(zip(ROWS, NO_BASE))), FALLING: (LATE, dict(zip(ROWS, NO_BASE_FALLS)))}
OURS = {"opening from the description", "opening in did", "one description", "whole description", "did", "V8", "lengths from the opening", "masks among all",
        "pair", "pairs in round 1", "pairs at a start", "pairs at a verifier", "masked under falls", "padded by the version", "form from the code", "toss by the version", "only cm leaves", "second half",
        "seconds formed", "coins", "own coin", "window of the pair", "kind of the bytes", "images in com", "fractions in com", "op stays", "own com", "own opening", "com in lst", "bare takes masked"}


@lru_cache(None)
def reach(line):
    """For each count of cheaters at the toss and both signs: the end t, and the honest total."""
    a, f, b, out = line[3], ROWS[line][3], ROWS[line][7] / 10**4, []
    move, down = int(2 * (1 + (0.0226 * b + 1e-5) / STEP) + 2.0**-33), score(b, -DITHER)
    for one, cheat in ((score(b, DITHER), cheater(b, margin(b), 1)), ((-(down[0] + len(down[1]) - 1), down[1][::-1]), cheater(b, margin(b), -1))):
        row = []
        for bad in range(f + 1):
            c, h = (0, np.ones(1)), (0, np.ones(1))
            for _ in range(bad):
                c = add(c, cheat)
            for _ in range(a - bad):
                h = add(h, one)
            tail = np.append(np.cumsum(c[1][::-1])[::-1], 0)
            row.append((c[0] + int(np.flatnonzero(tail <= 2.0**-165)[0]) - 1 + min(f - bad, a - bad - 1) * move, h))
        out.append(row)
    return out


class Ours:
    """Rules of the bases always run."""

    where = None

    def keeps(s, rule): return super().keeps(rule) if rule in OURS else not s.corrupt
    def forms(s, rule): return super().forms(rule) if rule in OURS else True

    def read(s, d):
        s.base(d.keys() == K.FIELDS and d["version"] in (PLAIN, LATE, *NEW) and d["line"] in ROWS, "V1")
        line, pair, under = d["line"], (d["level"], d["chain"]), d
        if d["version"] in NEW:
            signing, pairs = NEW[d["version"]]
            s.base(s.keeps("pairs " + s.where) or pair == PAIRS[line], "V1")
            s.need(pair=pair == pairs[line], masked_under_falls=signing == PLAIN or d["opening"] == "masked")
            under = d | dict(version=signing, level=PAIRS[line][0], chain=PAIRS[line][1])
        K.Holder.read(s, under)
        s.d, s.did = d, H("description", d if s.forms("opening in did") else d | dict(opening=None))


class Taker(Ours, Verifier):
    where = "at a verifier"


class Member(Ours, Signer):
    where = "at a start"

    def passes(s, b, k, scores):
        """Without the rule a signer takes the window, at its widest over the counts of cheaters at the toss."""
        (low, top), (up, down) = window(s.d), (0, 0) if s.forms("window of the pair") else [max(t for t, _ in x) for x in reach(s.d["line"])]
        return low - up <= (s.coins[b, k] + sum(scores)) % 2**13 < top + down


class Chief(Ours, Lead):
    where = "at a start"

    def __init__(s, net, key, S=(), fallen=()):
        Lead.__init__(s, net, key)
        s.S, s.who = S, {i: Member(net, i, i in fallen) for i in S}
        s.up = all([p.load(description=key[0], string=key[1][i - 1], certificate=key[3]) for i, p in s.who.items()])


class Maker(Ours, K.Run):
    """A run of key generation. keys is the disk of the party, and code the form of commitment in its build. The third part of a reply holds what a build shows beyond the tables."""

    where = "in round 1"

    def __init__(s, net, i, keys, corrupt=False, code="padded"):
        super().__init__(net, i, keys, corrupt)
        s.code = code

    def value(s, kind, index, size): return H("draw", s.run, kind, index, size=size)
    def call(s, j, coin): return H("coin", s.did, j, coin, size=128)
    def count(s, j): return sum(c == j for _, c in s.pieces())
    def length(s, j): return IMG * s.count(j) if (s.open if s.forms("lengths from the opening") else s.kind in K.EITHER) else IMG + FRAC * s.ramp
    def digest(s, j, x): return H("commit", s.sid, j, x[:s.cut] * s.forms("fractions in com"), x[s.cut:-32] * s.forms("images in com"), x[-32:])

    @step("description", "form?", "opening?")
    def one(s, description, form=None, opening=None):
        s.turn(1)
        s.read(description)
        s.base(description["keys"][s.i - 1] == s.keys["public"], "V1")
        s.new = description["version"] in NEW
        s.open = s.open if opening is None or s.forms("opening from the description") else opening == "open"
        s.plain = s.code == "bare" and not (s.new and s.forms("padded by the version")) if form is None or s.forms("form from the code") else form == "bare"
        s.need(bare_takes_masked=not (s.plain and s.late and s.open))
        name = enc(description) if s.keeps("whole description") else s.did
        s.need(one_description=s.keys.setdefault("first", name) == name)
        s.hold(s.i)
        s.others, s.run, s.cut = [j for j in s.all if j != s.i], s.fresh(64), FRAC * s.ramp
        s.coin, s.seeds = s.value("coin", 0, 64), np.zeros((len(s.held), 32), np.uint8)
        for at in np.flatnonzero(s.dealer[s.own] == s.i):
            s.seeds[at] = np.frombuffer(s.value("seed", int(at), 32), np.uint8)
        s.out, s.at = {j: s.net.encaps(description["keys"][j - 1][1], s.value("encaps", j, 32)) for j in s.others}, 2
        return s.deal()

    def deal(s):
        x, parcels = s.call(s.i, s.coin), {}
        s.cm = x[:64]
        for j in s.others:
            plain = s.seeds[s.between(s.i, j)].tobytes()
            box = xor(plain, H("pad", s.did, s.i, j, s.cm, *s.out[j], size=len(plain)))
            parcels[j] = s.out[j][0], box, H("tag", s.did, s.i, j, s.cm, *s.out[j], box, size=32)
        return s.cm, parcels, x[64:] * (s.new and not s.forms("only cm leaves"))

    def tossed(s, tosses, new=True):
        """What the toss reads beside sid."""
        return [s.call(j, c)[64:] if s.forms("second half") else s.call(j, c)[:64] for j, c in zip(s.all, tosses)] if new else tosses

    def toss(s, read):
        x = H("toss", s.sid, read, size=96)
        s.rho, s.salt, s.drawn = x[:32], x[32:], None
        s.A = ml.expand_a(PS, s.rho)

    def masks_of(s, i):
        """The masks that party i adds, on fractions and on images."""
        to = [j for j in s.all if j != i and (s.forms("masks among all") or s.count(i) and s.count(j))]
        sign = lambda j: 1 if j > i else -1
        return (sum(sign(j) * (unpack(H("fraction", s.salt, mask_of((i, j)), s.root((i, j)), size=5632), 16) % 1024) for j in to), sum(s.mask(i, j) for j in to))

    @step("tosses", "tags", "seconds?", "toss?")
    def three(s, tosses, tags, seconds=None, toss=None):
        s.turn(3)
        s.base(len(tosses) == s.n and sized(tosses, 64) and (seconds is None or len(seconds) == s.n and sized(seconds, 64)), "V3")
        opens = lambda j: s.call(j, tosses[j - 1])[:64] == s.cms[j - 1]
        s.need(own_coin=opens(s.i), coins=all(map(opens, s.others)))
        s.base(sorted(tags) == s.others and all(tags[j] == s.same(j, s.i, s.out[j]) for j in s.others), "V4")
        s.toss(seconds if seconds and not s.forms("seconds formed") else s.tossed(tosses, s.new if toss is None or s.forms("toss by the version") else toss == "seconds"))
        sets = [x for x in s.actives() if s.i in x]
        s.failed = bool(sets) and not shape(s.split(sets)[1], s.var, s.reserve, s.bound)["ok"]
        s.base(not s.failed, "V5")
        piece = dict(zip(*s.derive()))
        mine = [piece[u] for u, c in s.pieces() if c == s.i]
        p, s.at = sum(mine, np.zeros(N1 + N2, np.int64)), 4
        if s.open:
            return s.commit(b"".join(ml.pack(image(s.A, x), 23) for x in mine))
        frac, mask = s.masks_of(s.i)
        return s.commit(ml.pack((p + frac) % 1024, 10) * s.ramp + ml.pack((image(s.A, p % Q * (INV if s.ramp else 1) % Q) + mask) % Q, 23))

    def commit(s, op):
        again = s.fresh() if s.corrupt else 0
        s.op = op
        if s.plain:
            first = int(np.flatnonzero(s.dealer[s.own] == s.i)[:1].sum())
            s.sd = op + (s.value("sd", again, 32) if s.forms("kind of the bytes") else s.value("seed", again or first, 32))
            s.sent = s.digest(s.i, s.sd), b""
            return *s.sent, op * (not s.forms("op stays"))
        s.sd = s.value("sd", again, 64)
        com, pad = s.cover(s.i, s.sd, len(op))
        s.sent = com, xor(op, pad)
        return *s.sent, b""

    @step("pairs")
    def four(s, pairs):
        s.turn(4)
        s.base(len(pairs) == s.n and all(len(c) == 64 and len(v) == s.length(j) * (not s.plain) for j, (c, v) in zip(s.all, pairs)), "lengths")
        if s.plain:
            s.need(own_com=pairs[s.i - 1] == s.sent)
        s.base(s.plain or pairs[s.i - 1] == s.sent, "V6")
        s.pairs, s.at = pairs, 5
        return s.sd

    def opened(s, pairs, strings):
        """The digest that each string gives, and each opening."""
        if s.plain:
            return [(s.digest(j, x), x[:-32]) for j, x in zip(s.all, strings)]
        return [(c, xor(v, pad)) for j, sd, (_, v) in zip(s.all, strings, pairs) for c, pad in [s.cover(j, sd, len(v))]]

    @step("strings")
    def five(s, strings):
        s.turn(5)
        s.base(len(strings) == s.n and all(len(x) == (s.length(j) + 32 if s.plain else 64) for j, x in zip(s.all, strings)), "lengths")
        got = s.opened(s.pairs, strings)
        imgs, opens = [unpack(op[s.cut:], 23).reshape(-1, N2) for _, op in got], lambda j: got[j - 1][0] == s.pairs[j - 1][0]
        if s.plain:
            s.need(own_opening=opens(s.i))
        s.base((s.plain or opens(s.i)) and all(map(opens, s.others)) and all((x < Q).all() for x in imgs), "V7")
        if s.open:
            piece, at = dict(zip(*s.drawn)), lambda u, c: [v for v, x in s.pieces() if x == c].index(u)
            s.need(V8=lambda: all((imgs[c - 1][at(u, c)] == image(s.A, piece[u])).all() for u, c in s.pieces() if u in piece))
        phi = sum(unpack(op[:FRAC], 10) for _, op in got) % 1024 if s.ramp else np.zeros(N1 + N2, np.int64)
        t = (sum(x.sum(axis=0) for x in imgs) - image(s.A, phi * INV % Q)) % Q
        lst = H("list", s.sid, s.pairs if not s.plain else [c for c, _ in s.pairs] * s.forms("com in lst"))
        s.rec = s.did + s.sid + lst + s.salt + s.rho + ml.pack(phi, 10) * s.ramp + ml.pack(t, 23)
        s.kid = H("id", s.rec)
        s.string = bytes([s.i]) + s.rec + s.seeds.tobytes() + H("store", s.kid, s.i, s.seeds, size=32)
        return s.net.sign(s.keys["sk"], "pingo/certify", s.kid, s.i)


ROUNDS = (("two", "digests", "parcels"), ("three", "tosses", "tags"), ("four", "pairs"), ("five", "strings"))


class Scene:
    """One description and the wire of a key generation. A move may change what was sent or what each party is shown, and it may let a party fall. trusted is the description of the verifier."""

    def __init__(z, net, line, C=(), code="padded", keys=None, trusted=None, **change):
        z.net, z.C, z.code, z.keys, z.wire, z.extra = net, set(C), code, keys or [enrol(net) for _ in range(line[2])], {}, {}
        z.d = describe(line, z.keys, **change)
        if change.get("version") in (PLAIN, STILL):
            z.d["opening"] = "open" if line[0] in K.EITHER else "masked"
        if z.d["version"] in NEW and "level" not in change:
            z.d["level"], z.d["chain"] = NEW[z.d["version"]][1][line]
        z.trusted, z.f = trusted or z.d, ROWS[line][3]

    @property
    def good(z): return [r for r in z.runs if not r.corrupt]

    def fall(z, i, at=None):
        """The adversary gets the history of i, and may take its run up again at a round."""
        z.C.add(i)
        assert len(z.C) <= z.f
        r = z.runs[i - 1]
        r.corrupt, r.at = True, at or r.at
        return r

    def eye(z):
        """A run of the adversary that reads the wire only."""
        r, g = Maker(z.net, 1, {}, True), z.good[0]
        r.read(z.d)
        r.sid, r.cut, r.plain, r.new = H("view", r.did, [x[0] for x in z.wire["two"]]), FRAC * r.ramp, g.plain, g.new
        if "three" in z.wire:
            r.toss(r.tossed([x[0] for x in z.wire["three"]], r.new))
        return r

    def make(z, move=lambda *a: None, ask={}, tries=6, again=("base V5",)):
        """Starts again after a failed key check. True if a verifier takes record and certificate."""
        for _ in range(tries):
            before, z.wire = len(z.net.refused), {}
            z.runs = runs = [Maker(z.net, i, k, i in z.C, z.code) for i, k in enumerate(z.keys, 1)]
            sent = [r.one(description=z.d, **ask) for r in runs]
            for name, *fields in ROUNDS:
                if None in sent and name == "two":
                    break
                move(z, name, sent, None)
                if None in sent:
                    break
                z.wire[name] = list(sent)
                views = [[[x[0] for x in sent], {j: x[1][r.i] for j, x in enumerate(sent, 1) if j != r.i}] if len(fields) == 2 else [[x[:2] if name == "four" else x for x in sent]] for r in runs]
                move(z, name, sent, views)
                z.views = [dict(zip(fields, v)) | z.extra.get(name, {}) for v in views]
                sent = [getattr(r, name)(**v) for r, v in zip(runs, z.views)]
            else:
                move(z, "last", sent, None)
                done = [r for r in z.good if sent[r.i - 1]]
                if done:
                    z.rec, z.kid, z.taker = done[0].rec, done[0].kid, Taker(z.net, "v")
                    z.cert = [z.net.sign(k["sk"], "pingo/certify", z.kid, i) if i in z.C else x or bytes(32) for i, (k, x) in enumerate(zip(z.keys, sent), 1)]
                    z.key = z.d, [getattr(r, "string", None) for r in runs], z.rec, z.cert
                    if z.taker.take(description=z.trusted, kid=z.kid, record=z.rec, certificate=z.cert):
                        return True
            if not {x[2] for x in z.net.refused[before:]} <= set(again):
                return False
        return False
