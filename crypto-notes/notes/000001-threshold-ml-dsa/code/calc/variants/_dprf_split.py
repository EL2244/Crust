"""The parties of the adaptive DPRF, as steps on messages.
Shares, parts, digits, tokens, masks, wraps and placing are computed, with SHAKE-256 for each oracle. Key generation, resharing, recovery, their links, signatures, the broadcast and the proof that pins rows are ideal."""
from _dprf_ring import *

P, UNIT = 1033, 17179869456      # Q = P UNIT + 1 is a prime of 45 bits
Q, VIEWS, ROUND = P * UNIT + 1, 4, 2      # ROUND counts the low bits that a verification key drops
R, W = Ring(8, 8, Q), root(8, P)
ROWS = {"whole": dict(d=2, s=2, cut=0, epochs=60000, span=65536, indices=200, norm=1, wide=1 << 14), "cut": dict(d=3, s=2, cut=3, epochs=60000, span=65536, indices=200, norm=1, wide=1 << 14)}
ROWS["short"] = ROWS["whole"] | dict(epochs=2, span=2)      # one bit for an epoch, so that steps of one reach the wrap
ROWS["bare"] = ROWS["whole"] | dict(wide=0)      # no noise on projections, for a control only
CLASSES, OWN = ({0}, {4}, {2, 6}, {1, 3, 5, 7}), ("epoch", "keys", "points", "first", "before")


def form(net): return Party(net, "form").keeps
def whole(D): return H("description", D)
def named(net, D, kind): return whole(D) if form(net)("sign " + kind) else 0
def slot(a, s): return sum(c * pow(W, (2 * s + 1) * j, P) for j, c in enumerate(a)) % P
def where(net, r): return (0, (1, 2)) if r % 4 == 3 and not form(net)("slots apart") else (r % 4 // 2, (2 * (r % 2), 2 * (r % 2) + 1))      # positions wrap at four, which shows only where their range is dropped
def token(net, y, r, unit=UNIT): return [slot([c // unit for c in y][where(net, r)[0]::2], s) for s in where(net, r)[1]]
def label(net, name, e, j, kind="view"): return (kind if form(net)("kind") else 0, name, e % net.span, j % 256)      # the width of the row for an epoch, and one byte for an index
def chosen(net, name, text): return ("view" if form(net)("kind") else 0, name, *text[:2])      # a chosen text of the toy is a pair of numbers
def vector(net, d, x): return R.hash(d, x[0], x[1], x[2] if form(net)("hash epoch") else 0, x[3])
def digest(net, i, x, r, t, b): return flow(24, "Hw", (i, x, r) if form(net)("digest names") else 0, t, b)
def mac(d, t): return (d[0] * t[0] + d[1] * t[1]) % Q
def bits(y): return [(c % Q << 8) // Q for c in y]      # the value in the plain form
def seal(share, key, sign=1): return [R.mod(R.add(a, R.times(sign, b))) for a, b in zip(share, R.hash(len(share), key))]      # a share under a pad from the key; sign -1 takes the pad off


def pad(net, i, x, r, key):
    out, k = flow(48, "Hp", (i, x, r) if form(net)("pad names") else 0, key), form(net)
    return ints(out, 2, P if k("pad wide") else 16, 12), out[24:] if k("pad apart") else out[:24]


def delta(net, i, x, row):
    k = form(net)
    return ints(flow(32, "mac", i, x, row["low"], row["digests"] if k("delta digests") else 0, row.get("commit") if k("delta commit") else 0), 2, Q)


def placing(net, cut, r, low, tok):
    """The value of view r from low digits and tokens by exponent."""
    c, ss = where(net, r)
    carry = [v // UNIT for v in R.combine({e: [(o << cut) + (1 << cut >> 1) for o in y] for e, y in low.items()})][c::2]
    return [(slot(carry, s) + sum(slot(R.weight(e, low)[::2], s) * tok[e][n] for e in low)) % P for n, s in enumerate(ss)]


def ident(net, D):
    k = form(net)
    return H("id", {x: v for x, v in (D["first"] or D).items() if k("id " + ("list" if x in OWN else "step" if x == "step" else "rest")) or x == "name"})


class Role(Party):
    def tries(s, f, *a):
        try:
            return f(*a)
        except Refused as e:
            s.net.refused.append((s.name, f.__name__, e.args[0]))

    def listed(s, D):
        """One description for each id and epoch."""
        pts, first = {e % 8 for e in D["points"]}, D["first"] or D
        s.need(points_differ=len(pts) == len(D["keys"]), classes=all(c <= pts or not c & pts for c in CLASSES), use=D["first"] is None or first["use"] == "moves",
               proofs_with_digests=not D["proofs"] or "digest" in D["hide"], projections_split=not D["projections"] or D["form"] == "split", as_first=all(D[x] == first[x] for x in D if x not in OWN), cap_on_share=D["epoch"] < ROWS[D["row"]]["epochs"])
        return True

    def at(s, D, epoch, index, text):
        """The label that the oracles read, and bytes that G alone reads where the rule is dropped."""
        if D["use"] == "chosen":
            s.need(one_form=len(text) == 2)
            return (chosen(s.net, D["name"], text), ()) if s.keeps("same bytes") else (chosen(s.net, D["name"], (text[0] % 256, text[1])), text)
        s.need(cap_on_epochs=0 <= epoch < ROWS[D["row"]]["epochs"], cap_on_indices=0 <= index < ROWS[D["row"]]["indices"])
        return label(s.net, D["name"], epoch, index), ()


class Ideal(Role):
    """Key generation, resharing and recovery of one key, and the proof that pins rows."""

    def __init__(s, net, D):
        super().__init__(net, "ideal")
        (s.sk, s.vk), s.K, s.D, s.handed, s.seeds, s.ended, s.id = net.pair("sig"), {}, {}, set(), {}, set(), ident(net, D)
        zero, net.zeros = R.draw(net.rng, ROWS[D["row"]]["d"]), getattr(net, "zeros", {})
        s.zero = zero if s.keeps("fresh key") else net.zeros.setdefault(D["step"], zero)
        s.make(D)

    def file(s, D):
        e = D["epoch"]
        if ident(s.net, D) != s.id:
            raise Refused("id")
        s.need(step_once=e not in s.D)
        s.D[e], s.K[e] = D, s.K.get(e) or (not s.keeps("fresh epoch") and s.K.get(0)) or [[z] + R.draw(s.net.rng, D["T"] - 1) for z in s.zero]
        return True

    def make(s, D):
        s.need(make_first=D["first"] is None)
        return s.file(D)

    def move(s, D, sigs, old):
        old = [D["epoch"] - 1] * len(sigs) if s.keeps("epoch before") else old if isinstance(old, list) else [old] * len(sigs)      # with the rule dropped each agreement names its epoch
        if not set(old) <= s.D.keys():
            raise Refused("epoch")
        s.listed(D)
        s.need(move_in_epoch=not set(old) & s.ended, agreements=sum(s.net.valid(s.D[e]["keys"][i], g, *agreed(s.net, D, i)) for i, (e, g) in enumerate(zip(old, sigs))) >= s.D[old[0]]["T"])
        s.file(D), [s.end(e) for e in sorted(s.D)[:-2]]
        return True

    def end(s, e): s.ended.add(e)      # on the caller's word, or at the move after next
    def share(s, e, i): return [R.at(c, s.D[e]["points"][i]) for c in s.K[e]]
    def final(s, e): return [H("vk", s.share(e, i)) for i in range(len(s.D[e]["keys"]))]
    def tagged(s, step, e, i, link, **m): return m | dict(id=s.id, epoch=e, share=s.share(e, i), tag=s.net.sign(s.sk, step, whole(s.D[e]), i, link, s.share(e, i), m))

    @step("epoch", "place", "seed", "sig")
    def deposit(s, epoch, place, seed, sig):
        s.need(deposit_from_key=s.net.valid(s.D[epoch]["keys"][place], sig, "deposit", whole(s.D[epoch]), place, seed), deposit_after_hand=(epoch, place) in s.handed, first_deposit=(epoch, place) not in s.seeds)
        s.seeds[epoch, place] = seed

    def hand(s, e, i, to):
        s.need(hand_to_key=to.vk == s.D[e]["keys"][i], hand_in_epoch=e not in s.ended, hand_once=(e, i) not in s.handed)
        s.handed.add((e, i))
        return s.tagged("take", e, i, to.link())

    def recover(s, e, i, to):
        to.bad or to.asks(s.id, e)
        s.need(recover_to_key=to.vk == s.D[e]["keys"][i], recover_in_epoch=e not in s.ended)
        if s.D[e]["seed"] == "stored" and (e, i) not in s.seeds:
            raise Refused("no seed")
        return s.tagged("recover", e, i, to.link(), seed=s.seeds.get((e, i)))

    def pin(s, e, i, x, y, masks, row, salt, share=None):
        """A tag if the part lies near the share and the row is made from it. It names the key of this share, reads no digest and no wrap, and tests low digits and check values modulo Q only. It takes a part and masks as integers in [0, Q) only, which bounds the top digits."""
        D, n, share = s.D[e], s.net, share or s.share(e, i)
        good = all(type(c) is int and 0 <= c < Q for c in (*y, *masks)) and max(map(abs, R.centre(R.sub(y, R.dot(vector(n, ROWS[D["row"]]["d"], x), share))))) <= 12 and R.mod(row["low"]) == [c % UNIT >> ROWS[D["row"]]["cut"] for c in y]
        good &= row["commit"] == H("commit", y, masks, salt) and R.mod(row["chi"]) == [(b + mac(delta(n, i, x, row), token(n, y, r))) % Q for r, b in enumerate(masks)]
        return n.sign(s.sk, "pin", H("vk", share), i, x, row) if good else b""


def agreed(net, D, i): return "agree", whole(D) if form(net)("agreement names") else ident(net, D), i


class Holder(Role):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name)      # a corrupt holder runs this code too, and plays read its share and key
        (s.sk, s.vk), s.bad, s.told, s.next, s.disk, s.mem, s.words = net.pair("sig"), corrupt, {}, {}, {}, {}, set()

    def holds(s, D):
        """At both steps that take a description: the party holds no other one for this id and epoch, with a place or from an agreement."""
        at = ident(s.net, D), D["epoch"]
        return s.told.get(at, (D,))[0] == D and s.next.get(at, D) == D

    def enrol(s, D, place, ideal):
        """The caller gives the description, the place and the link to the ideal step."""
        at = ident(s.net, D), D["epoch"]
        s.listed(D)
        s.need(one_description=at not in s.told and s.holds(D))
        s.told[at] = D, place, ideal

    def said(s, D, e, u, kind): return whole(D) if s.keeps("word description") else 0, e if s.keeps("word epoch") else 0, u if s.keeps("word view") else 0, kind if s.keeps("word kind") else 0
    def word(s, *a): s.words.add(s.said(*a))      # from the caller, for a "label" or for a "view"
    def heard(s, id, e, u, kind): return s.said(s.told[max(a for a in s.told if a[0] == id and a[1] <= e)][0], e, u, kind) in s.words
    def restart(s): s.mem, s.words = {}, set()
    def asks(s, id, e): s.need(ask_with_none=(id, e) not in s.disk)      # no record and no mark

    def link(s):
        """Fresh bytes for one handing, in memory only."""
        s.mem["link"] = s.fresh() if s.keeps("fresh link") else b""
        return s.mem["link"]

    def store(s, step, id, e, share, tag, m, seed):
        if (id, e) not in s.told:
            raise Refused("description")
        D, i, ideal = s.told[id, e]
        s.need(sender=s.net.valid(ideal.vk, tag, step, whole(D), i, s.mem.pop("link", None if s.keeps("fresh link") else b""), share, m), one_share=(id, e) not in s.disk)
        rec = s.disk[id, e] = dict(D=D, place=i, share=share, made={}, ideal=ideal)
        (rec if s.keeps("recovery stored") else s.mem)["back"] = step == "recover"
        (rec if s.keeps("seed stored") else s.mem)["seed"] = seed = H("G", i, share) if D["seed"] == "derived" else seed()
        if D["seed"] == "stored" and step == "take":
            ideal.deposit(epoch=e, place=i, seed=seed, sig=s.net.sign(s.sk, "deposit", whole(D), i, seed))
        return True

    @step("id", "epoch", "share", "tag", "seed?")
    def take(s, id, epoch, share, tag, seed=None):
        """One handing of a share."""
        old = [v["seed"] for (n, e), v in s.disk.items() if "share" in v and not s.keeps("seed per epoch" if n == id and e != epoch else "seed per share")]
        return s.store("take", id, epoch, share, tag, {}, lambda: seed if seed and not s.keeps("own seed") else old[0] if old else s.fresh())

    @step("id", "epoch", "share", "seed", "tag")
    def recover(s, id, epoch, share, seed, tag):
        """An ask with no record and no mark."""
        return s.store("recover", id, epoch, share, tag, dict(seed=seed), lambda: seed if s.keeps("recover seed") else s.fresh())

    def erase(s, id, e):
        """On the caller's word. The entry stays as a mark."""
        s.need(erase_after_end=e in s.told[id, e][2].ended)
        rec = s.disk.pop((id, e), {})
        s.keeps("erase link") and s.mem.pop("link", None)
        left = {x: rec[x] for x, rule in (("seed", "erase seed"), ("made", "erase made")) if not s.keeps(rule)}
        s.disk |= {(id, e): left} if s.keeps("erase mark") else {}
        return True

    def agree(s, D, old):
        """The caller brings the next description."""
        own, i, _ = s.told[ident(s.net, D), old]
        s.listed(D)
        s.need(next_epoch=D["epoch"] == old + 1, before=D["before"] == whole(own), agree_once=s.holds(D))
        s.next[ident(s.net, D), D["epoch"]] = D
        return s.net.sign(s.sk, *agreed(s.net, D, i))

    def record(s, id, epoch, share=None):
        """The record that answers."""
        held = sorted(e for (n, e), v in s.disk.items() if n == id and "share" in v)
        e = epoch if not held or s.disk[id, held[0]]["D"]["use"] == "moves" else held[0]
        rec = s.disk.get((id, e if share is None or s.keeps("epoch of share") else share), {})
        if "share" not in rec:
            raise Refused("record")
        if "seed" not in rec and "seed" not in s.mem:
            s.mem["seed"] = s.fresh()
        return rec

    def G(s, rec, size, *a, place=None):
        i = rec["place"] if place is None or s.keeps("place") else place
        return flow(size, "G", i if s.keeps("G place") else 0, rec["D"]["epoch"] if s.keeps("G epoch") else 0, rec.get("seed") or s.mem["seed"], *a)

    def part(s, rec, x, raw=(), width=None, place=None, hashed=None):
        row, coins = ROWS[rec["D"]["row"]], s.G(rec, 64, "noise", x if s.keeps("noise label") else 0, raw if s.keeps("noise fixed") else s.fresh(), place=place)
        return R.mod(R.add(R.dot(vector(s.net, row["d"], hashed or x), rec["share"]), gauss(coins, 8, row["s"] if width is None or s.keeps("width") else width)))

    def mask(s, rec, x, r): return ints(s.G(rec, 64, "side", x if s.keeps("mask label") else 0, r if s.keeps("mask view") else 0), 1, Q if s.keeps("mask wide") else 1 << 16)[0]

    def wrap_key(s, rec, x, r):
        if not s.keeps("domains"):
            return s.G(rec, 96, "noise", x, ())[24 * r:24 * r + 24]
        return s.G(rec, 64, "side", x if s.keeps("key label") else 0, r if s.keeps("key view") else 0)[slice(32, 56) if s.keeps("key apart") else slice(0, 24)]

    @step("id", "epoch")
    def key(s, id, epoch):
        """The rows of the verification key, rounded."""
        rec = s.record(id, epoch)
        name, e = rec["D"]["name"], rec["D"]["epoch"]
        s.need(cap_at_key=epoch < ROWS[rec["D"]["row"]]["epochs"])
        return [[c >> ROUND for c in s.part(rec, label(s.net, name, e, j, "key"), hashed=label(s.net, name, e if s.keeps("key epoch") else 0, j, "key"))] for j in range(2 * len(rec["share"]))]

    @step("text")
    def post(s, text):
        """Another use of the listed key, on words that anyone may bring."""
        return s.net.sign(s.sk, *("post",) * s.keeps(text[0] + " context"), *text)

    @step("id", "epoch", "index", "text?", "share?", "width?", "place?")
    def plain(s, id, epoch, index, text=(), share=None, **copy):
        """The caller's word for a label."""
        rec = s.record(id, epoch, share)
        x, raw = s.at(rec["D"], epoch, index, text)
        s.need(form_of_part=rec["D"]["form"] == "plain", word_for_part=s.heard(id, epoch, text if rec["D"]["use"] == "chosen" else index, "label"))
        y = s.part(rec, x, raw, **copy)
        return y, s.net.sign(s.sk, *signed_part(s.net, rec["D"], x, rec["place"], y))

    @step("id", "epoch", "index", "text?", "share?", "unit?", "delta?")
    def rows(s, id, epoch, index, text=(), share=None, **copy):
        """The steps that answer a label."""
        rec = s.record(id, epoch, share)
        D, i, n, (x, raw) = rec["D"], rec["place"], s.net, s.at(rec["D"], epoch, index, text)
        s.need(form_of_rows=D["form"] == "split", word_for_rows=not text or s.heard(id, epoch, text, "label"))
        y, unit, salt = s.part(rec, x), UNIT if s.keeps("unit") else copy.get("unit", UNIT), s.G(rec, 24, "commit", x) if s.keeps("proof fixed") else s.fresh()
        tok, masks, keys = zip(*((token(n, y, r), s.mask(rec, x, r), s.wrap_key(rec, x, r)) for r in range(VIEWS)))
        masks, keys = masks if "digest" in D["hide"] else (), keys if "wrap" in D["hide"] else ()
        row = dict(low=[c % unit >> ROWS[D["row"]]["cut"] for c in y], digests=[digest(n, i, x, r, tok[r], b) for r, b in enumerate(masks)],
                   wraps=[([(t - p) % P for t, p in zip(tok[r], pad(n, i, x, r, k)[0])], pad(n, i, x, r, k)[1]) for r, k in enumerate(keys)])
        row |= dict(commit=H("commit", y, masks, salt)) if D["proofs"] else {}
        d = delta(n, i, x, row) if s.keeps("delta formed") else copy.get("delta") or delta(n, i, x, row)
        row["chi"], rec["made"][x] = [(b + mac(d, tok[r])) % Q for r, b in enumerate(masks)], tok
        if D["proofs"]:      # the last field stands for a proof: the share under a pad from its coins
            coins = s.G(rec, 24, "proof", x) if s.keeps("proof coins") else s.wrap_key(rec, x, 0)
            row |= dict(pin=rec["ideal"].pin(D["epoch"], i, x, y, masks, row, salt), sealed=seal(rec["share"], coins))
        return row, n.sign(s.sk, "rows", named(n, D, "rows"), x, i, row)

    @step("id", "epoch", "view", "text?", "share?", "at?")
    def release(s, id, epoch, view, text=(), share=None, at=None):
        """The caller's word for a view."""
        rec = s.record(id, epoch, share)
        D, u = rec["D"], view if at is None or s.keeps("position") else at
        x, r = s.at(D, epoch, u // VIEWS, text)[0], u if text else u % VIEWS
        s.need(form_of_release=D["form"] == "split", position_range=0 <= r < VIEWS, word_for_release=s.heard(id, epoch, (*text, view) if text else view, "view"))
        out = s.wrap_key(rec, x, r % 4) if "wrap" in D["hide"] else token(s.net, s.part(rec, x), r)
        return out, s.net.sign(s.sk, "vote", named(s.net, D, "vote"), x, r, rec["place"], out)

    @step("id", "epoch", "index", "matrix")
    def project(s, id, epoch, index, matrix):
        """A window of the toy is one label, and a matrix is a multiple of the unit matrix."""
        rec = s.record(id, epoch)
        x, row = s.at(rec["D"], epoch, index, ())[0], ROWS[rec["D"]["row"]]
        s.need(form_of_projection=rec["D"]["form"] == "split" and rec["D"]["projections"], none_after_recovery=not (rec | s.mem).get("back"), matrix_whole=isinstance(matrix, int), matrix_norm=abs(matrix) <= row["norm"], one_matrix=lambda: rec["made"].setdefault(("matrix", x), matrix) == matrix)
        return R.mod(R.add(R.times(P * matrix, s.part(rec, x)), gauss(s.G(rec, 64, "projection", x if s.keeps("mu window") else 0), 8, row["wide"])))


def signed_part(net, D, x, i, y):
    k = form(net)
    return ("part", named(net, D, "part"), x if k("part label") else 0, i if k("part place") else 0, y)


class Node(Role):
    """A receiver. Its caller gives the description of each epoch, and the ideal step gives the final keys."""

    def __init__(s, net):
        super().__init__(net, "node")
        s.told, s.rows = {}, {}

    def of(s, epoch, list=None):
        D, F = s.told[epoch if s.told[0][0]["use"] == "moves" and (list is None or s.keeps("list of epoch")) else list or 0]
        s.listed(D)
        return D, F

    @step("epoch", "index", "place", "row", "sig", "list?", "vk?")
    def row(s, epoch, index, place, row, sig, list=None, vk=None):
        """The receiver takes a description and keys."""
        D, F = s.of(epoch, list)
        x, bare = s.at(D, epoch, index, ())[0], {k: v for k, v in row.items() if k not in ("pin", "sealed")}
        if len(row["low"]) != 8:
            raise Refused("length")
        s.need(place_of_row=0 <= place < 7, row_signed=lambda: s.net.valid(D["keys"][place], sig, "rows", named(s.net, D, "rows"), x, place, row),
               low_range=all(0 <= o <= UNIT - 1 >> ROWS[D["row"]]["cut"] for o in row["low"]), check_range=all(0 <= c < Q for c in row["chi"]), wrap_range=all(0 <= t < P for w, _ in row["wraps"] for t in w),
               pin=lambda: not D["proofs"] or s.net.valid(F.vk, row.get("pin"), "pin", F.final(D["epoch"])[place] if vk is None or s.keeps("final key") else vk, place, x, bare))
        s.rows.setdefault((x, place), row)
        return True

    @step("epoch", "view", "places", "opens", "sigs", "rows?", "list?")
    def seed(s, epoch, view, places, opens, sigs, rows=None, list=None):
        """The receiver takes the parts of a value."""
        D, n, r, low, tok = s.of(epoch, list)[0], s.net, view % VIEWS, {}, {}
        x = s.at(D, epoch, view // VIEWS, ())[0]
        s.need(count_of_votes=len(places) == len(opens) == len(sigs) == D["T"], distinct_votes=len(set(places)) == len(places), place_of_vote=all(0 <= i < 7 for i in places))
        for i, j, o, g in zip(places, places if rows is None or s.keeps("row of signer") else rows, opens, sigs):
            if (x, j) not in s.rows:
                raise Refused("held")
            row = s.rows[x, j]
            s.need(vote_signed=n.valid(D["keys"][i], g, "vote", named(n, D, "vote"), x, r, i, o))
            if "wrap" in D["hide"]:
                p, c = pad(n, j, x, r, o)
                s.need(check=c == row["wraps"][r][1])
                o = [(a + b) % P for a, b in zip(row["wraps"][r][0], p)]
            o = [int(o[0]), int(o[1])]      # a token has one form
            if "digest" in D["hide"]:
                s.need(token_range=all(0 <= t < P for t in o), digest=digest(n, j, x, r, o, (row["chi"][r] - mac(delta(n, j, x, row), o)) % Q) == row["digests"][r])
            low[D["points"][i] % 8], tok[D["points"][i] % 8] = row["low"], o
        return H("seed", x if s.keeps("seed names") else 0, r, placing(n, ROWS[D["row"]]["cut"], r, low, tok))

    @step("epoch", "index", "places", "parts", "sigs")
    def value(s, epoch, index, places, parts, sigs):
        """The receiver combines the value."""
        D = s.of(epoch)[0]
        x = s.at(D, epoch, index, ())[0]
        s.need(count_of_parts=len(places) == len(parts) == len(sigs) == D["T"], distinct_parts=len(set(places)) == len(places), place_of_part=all(0 <= i < 7 for i in places),
               part_signed=lambda: all(s.net.valid(D["keys"][i], g, *signed_part(s.net, D, x, i, y)) for i, y, g in zip(places, parts, sigs)))
        return bits(R.combine({D["points"][i] % 8: y for i, y in zip(places, parts)}))


class World:
    """One key. The last c places are corrupt or exposed, and the adversary runs the network."""

    def __init__(x, net, c=4, parties=None, hand=True, **D):
        x.net, x.v = net, Node(net)
        x.p = parties or [Holder(net, i, i >= 7 - c) for i in range(7)]
        x.good, x.C = [i for i in range(7) if not x.p[i].bad], [i for i in range(7) if x.p[i].bad]
        D = dict(name="n", form="split", hide=["digest"], proofs=False, projections=False, use="one", seed="stored", T=5, row="whole", step=0, epoch=0, keys=[p.vk for p in x.p], points=[1, 2, 3, 4, 5, 6, 7], first=None, before=None) | D
        x.F, net.span = Ideal(net, D), ROWS[D["row"]]["span"]
        x.id, x.name, x.d, x.cut = x.F.id, D["name"], ROWS[D["row"]]["d"], ROWS[D["row"]]["cut"]
        x.start(0, x.p, hand)

    def start(x, e, parties, hand=True, **more):
        x.v.told[e] = x.F.D[e], x.F
        for i, p in enumerate(parties):
            p.tries(p.enrol, x.F.D[e], i, x.F)
            hand and x.give(e, i, p, **more)

    def give(x, e, i, p, step="take", **more):
        m = x.F.tries(x.F.hand if step == "take" else x.F.recover, e, i, p)
        return m and getattr(p, step)(**m | more)

    def after(x, old, parties, **change): return x.F.D[old] | dict(epoch=old + 1, keys=[p.vk for p in parties], first=x.F.D[0], before=whole(x.F.D[old])) | change
    def consent(x, D, old, who=None): return [x.net.sign(p.sk, *agreed(x.net, D, i)) if p.bad else p.tries(p.agree, D, old) if who is None or i in who else None for i, p in enumerate(x.p)]

    def erase(x, e, who):
        x.F.end(e)
        [p.erase(x.id, e) for p in who]

    def move(x, parties=None, hand=True, who=None, **change):
        """A resharing. Corrupt holders agree."""
        old = max(x.F.D)
        D = x.after(old, parties or x.p, **change)
        if x.F.tries(x.F.move, D, x.consent(D, old, who), old):
            x.start(D["epoch"], parties or x.p, hand)
            return True

    def of(x, e): return x.F.D[max(a for a in x.F.D if a <= e)]
    def pt(x, i, e=0): return x.F.D[e]["points"][i] % 8
    def x(x, e, j): return label(x.net, x.name, e, j)
    def exact(x, lab, i, e=0): return R.dot(vector(x.net, x.d, lab), x.F.share(e, i))      # what a corrupt share gives
    def top(x, lab): return R.mod(R.times(8, R.dot(vector(x.net, x.d, lab), x.F.zero)))
    def truth(x, lab, r): return token(x.net, x.top(lab), r)
    def word(x, i, e, u, kind): x.p[i].word(x.of(e), e, u, kind)

    def ask(x, i, step, e, u, **more):
        """A request after the caller's word for it."""
        text = more.get("text")
        x.word(i, e, *(((*text, u) if text else u, "view") if step == "release" else (text or u, "label")))
        return getattr(x.p[i], step)(**dict(id=x.id, epoch=e) | {"view" if step == "release" else "index": u} | more)

    def key(x, share, e=0, i=0):
        """True if this share of an honest place, with the shares of epoch e at the corrupt places, gives the key."""
        return bool(share) and R.secret({x.pt(c, e): x.F.share(e, c) for c in x.C} | {x.pt(i, e): share}) == x.F.zero

    def opens(x, lab, r, low, tok, e=0, i=0):
        """True if these low digits and this token of an honest party, with the shares of epoch e at the corrupt places, give the value of view r."""
        y = {x.pt(c, e): x.exact(lab, c, e) for c in x.C}
        return bool(tok) and x.truth(lab, r) == placing(x.net, x.cut, r, {a: [c % UNIT >> x.cut for c in v] for a, v in y.items()} | {x.pt(i, e): low}, {a: token(x.net, v, r) for a, v in y.items()} | {x.pt(i, e): tok})

    def whole(x, lab, r, y, e=0): return bool(y) and x.opens(lab, r, [c % UNIT >> x.cut for c in y], token(x.net, y, r), e)
    def shows(x, lab, y): return bool(y) and bits(R.combine({x.pt(0): y} | {x.pt(c): x.exact(lab, c) for c in x.C})) == bits(x.top(lab))      # the same for the value in the plain form

    def feed(x, e, j, who, node=None):
        for i in who:
            m = x.p[i].rows(id=x.id, epoch=e, index=j)
            m and (node or x.v).row(epoch=e, index=j, place=i, row=m[0], sig=m[1])

    def votes(x, e, u, S): return dict(zip(("opens", "sigs"), map(list, zip(*(x.ask(i, "release", e, u) or ([0, 0], b"") for i in S)))), epoch=e, view=u, places=list(S))
    def seed(x, e, u): return H("seed", x.x(e, u // VIEWS) if form(x.net)("seed names") else 0, u % VIEWS, x.truth(x.x(e, u // VIEWS), u % VIEWS))
