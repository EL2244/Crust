"""A toy of the two uses of tested bits whose signers take messages and test them.

Run:  python3 tested_bits_inputs.py            (about one minute)

Keys of tags have 30 bits and the lasting key has 12. The form with marks has 20 items with tags of 12 bits, and the form with buckets 8 buckets of 4 with tags of 20 bits.
A play wins with the lasting key, a false product or output that an honest signer passes, or a stall of two honest signers. The toy does not sign.
The source of transfers is ideal and the steps above it are real, as the head of _tested_bits_parties.py says. The cheater has 2^19 hash calls, so moves by search or by many tries rest on these sizes.
"""
import sys

from _inputs_kit import controls
from _tested_bits_parties import *


class Game:
    """One cheater beside one honest signer. The cheater reads its own state and the messages."""

    def __init__(g, net, prof, first=True, c=5):
        g.net, g.first, g.b, g.rows, g.fails, g.waits = net, first, 0, {}, 0, 0
        h = 9 if first else 1
        g.c, g.h = Signer(net, c, prof, (c, h), True), Signer(net, h, prof, (c, h))

    def learn(g, mask, bit):
        while mask:
            top = mask.bit_length()
            if top not in g.rows:
                g.rows[top] = (mask, bit)
                return
            mask, bit = mask ^ g.rows[top][0], bit ^ g.rows[top][1]

    def won(g):
        key = 0
        for top in sorted(g.rows):
            key |= (g.rows[top][1] ^ par(g.rows[top][0] & key)) << top - 1
        return len(g.rows) == BITS and key == g.h.disk["key"]

    def mask(g, gate): return wire_mask(g.bt["name"], g.h.name, gate)
    def bit(g): return g.net.r.getrandbits(1)

    def session(g):
        a, b = g.h.hello(peer=g.c.name), g.c.hello(peer=g.h.name)
        g.c.start(peer=g.h.name, **a)
        return (g.h.start(peer=g.c.name, **b) or dict(sid=None))["sid"]

    def prep(g, sid, lie=None, req=None, joined=None):
        """A batch up to the shifts. joined may name tests once the first messages have passed."""
        if sid is None:
            g.waits += 1
            return None
        g.b += 1
        g.at, g.c.lie = dict(sid=sid, b=g.b), lie or {}
        jh, jc = g.h.join(**g.at, **req or {}), g.c.join(**g.at, **req or {})
        g.bt = g.c.mem[sid]["batches"][g.b]
        if jh and joined:
            joined(jh)
        g.ch = jh and g.h.call(**g.at, **jc)
        if not g.ch:
            return g.none()
        g.sh, g.sc = g.h.shift(**g.at, **g.c.call(**g.at, name=jh["name"], proof=jh["proof"], com=jh["com"])), g.c.shift(**g.at, **g.ch)
        return bool(g.sh)

    def none(g):
        wait = g.net.refused[-1][2] == "room"
        g.waits, g.fails = g.waits + wait, g.fails + (not wait)

    def check(g, late=False):
        """The check of the items. A first cheater that sees another digest falls silent."""
        if g.first:
            cm = g.c.commit(**g.at, shifts=g.sh["shifts"])
            g.seen = g.h.show(**g.at, shifts=g.sc["shifts"], com=None if late else cm["com"])
            if not g.seen:
                return g.none()
            if g.seen["digest"] != g.bt["dg"]:
                g.fails += 1
                return None
            return g.opens()
        cm = g.h.commit(**g.at, shifts=g.sc["shifts"])
        out = g.h.test_first(**g.at, **g.c.show(**g.at, shifts=g.sh["shifts"], **cm))
        return g.none() if out is None else g.go(out)

    def opens(g, **late): return g.go(g.h.test_second(**g.at, salt=g.bt["salt"], **late))

    def go(g, out):
        if out is not None:
            g.c.passed(g.bt)
            g.out = out
        return out is not None

    def search(g, items):
        """The guesses on which the own digest meets the one that showed."""
        base, ell = pack(g.bt["S"], g.bt["ell"]), g.bt["ell"]
        for t in range(1 << len(items)):
            if t:
                base ^= 1 << ell * items[(t & -t).bit_length() - 1]
            if not g.net.call():
                return None
            if digest(g.bt["name"], base, 0) == g.seen["digest"]:
                return {i: g.c.lie["guess"][i] ^ (t ^ t >> 1) >> k & 1 for k, i in enumerate(items)}

    def deal(g, **req):
        if not g.bt["buckets"]:
            return True
        g.dh = g.h.deal(**g.at, piece=g.bt["piece"], psalt=g.bt["psalt"], **req)
        g.unread = g.dh and g.dh.pop("x", None)
        dc = g.dh and g.c.deal(**g.at, piece=g.out["piece"], psalt=g.out["psalt"], **req)
        return bool(dc) and g.h.merge(**g.at, **dc) is not None and g.c.merge(**g.at, **g.dh) is not None

    def enter(g, **req):
        g.e = g.h.enter(**g.at, **req)
        return g.e

    def layers(g, index=None, wire=None, stop=False, tag=0):
        """The adder. Gives the openings of the honest signer, place by place."""
        g.c.lie = dict(index=index, wire=wire, tag=tag)
        if not g.enter():
            return None
        mh, mc, seen = g.h.begin(**g.at, **g.c.enter(**g.at)), g.c.begin(**g.at, **g.e), []
        while mh:
            seen.append(mh["bits"])
            if stop and len(seen) > len(g.bt["use"]):
                g.last = dict(g.at, **mc)
                break
            mh, mc = g.h.layer(**g.at, **mc), g.c.layer(**g.at, **mh)
        return mh is not None and seen

    def by_carries(g, share, bt=None):
        """Learns index bits from the honest shares of the carries: where the own bit differs from the carry, the next carry is the other bit."""
        bt = bt or g.bt
        c = {i: v ^ bt["carry"][i][0] for i, v in share.items()} | {0: 0}
        for i in c:
            if i + 1 in c and bt["idx"][i] != c[i]:
                g.learn(wire_mask(bt["name"], g.h.name, i), c[i + 1])

    def mine(g): return g.h.mem[g.at["sid"]]["batches"][g.at["b"]]

    def false(g):
        """The honest signer holds a false product. Only the judge of the play reads both states."""
        return g.mine()["stage"] == "ready" and any((a[0] ^ x[0]) & (b[0] ^ y[0]) != c[0] ^ z[0] for (a, b, c), (x, y, z) in zip(g.mine()["final"], g.bt["final"]))

    def whole(g, items, value):
        """Learns from a tested sum of items that is a sum of whole buckets."""
        inside = [k for k, bk in enumerate(g.bt["bk"]) if set(bk) <= set(items)]
        if inside and len(inside) * g.bt["B"] == len(items) and g.enter():
            m = 0
            for k in inside:
                m, value = m ^ g.mask(k), value ^ g.e["u"][k]
            g.learn(m, value)


def one_bit(first=True, req=None, failed=None, cut=False, before=None, prof=MARKS):
    """One false correction in each batch. failed is the move after a wrong guess."""
    def play(net, g=None):
        g = g or Game(net, prof, first)
        if before:
            before(g)
        for _ in range(150):
            v, g.h.cut = g.bit(), False
            if g.prep(g.next.pop() if getattr(g, "next", None) else g.session(), dict(err={0: 1}, guess={0: v}), req):
                g.h.cut, seen = cut, g.fails
                ok = g.check()
                g.h.cut = False
                if g.fails > seen and failed and failed(g):
                    ok, v = True, 1 - v
                if ok and g.enter():
                    g.learn(g.mask(0), g.e["u"][0] ^ v)
            if g.won() or g.waits > 3:
                break
        return g.won()
    return play


def again(g):
    """A second digest, on the other guess."""
    g.bt["S"][0] ^= 1
    return g.go(g.h.test_first(**g.at, digest=digest(g.bt["name"], pack(g.bt["S"], g.bt["ell"]), 0)))


def stock(g):
    sid, g.stock = g.session(), []
    for _ in range(60):
        if g.prep(sid) and g.check() and g.layers(stop=True):
            g.stock.append(g.last)


def renamed(g):
    g.c.name -= 1
    g.h.reshare((g.c.name, g.h.name)), g.c.reshare()


def sessions(g): g.next = [g.session() for _ in range(60)]
def both_reshare(g): g.h.reshare(), g.c.reshare()


def forge(prof, req=None, tries=100, call=False):
    """A false product under a guess of the tag, or after a guess of these bits in the check of the call."""
    def play(net):
        g = Game(net, prof)
        ell = (req or prof)["ell"]
        for _ in range(tries):
            v = net.r.getrandbits(ell)
            if g.prep(g.session(), dict(flip={0: v}, **dict(proof=((1 << ell) - 1, v)) if call else {}), req) and g.check() and g.deal() and g.false():
                return True
            if g.waits > 3:
                break
    return play


def untested(net):
    g = Game(net, MARKS, False)
    return g.prep(g.session(), dict(flip={0: 0})) and g.check() and g.false()


def false_d(net):
    g = Game(net, BUCKETS)
    return any(g.prep(g.session(), dict(d={0})) and g.check() and g.deal() and g.false() for _ in range(12))


def searched(k, how):
    """Errors on k items. The digest of the honest second signer gives their bits."""
    def play(net):
        g, items = Game(net, MARKS), list(range(k))
        for _ in range(6):
            if not g.prep(g.session(), dict(err=dict.fromkeys(items, 1), guess=dict.fromkeys(items, 0))):
                break
            ok = g.check(late=how == "late")
            x = g.seen and (dict.fromkeys(items, 0) if ok else g.search(items))
            if x and how != "early":
                ok = ok or g.opens(**dict(com=com(g.bt["name"], "digest", g.c.name, g.bt["salt"], g.seen["digest"])) if how == "late" else {})
            e = g.sh if "u" in g.sh else ok and g.enter()
            for i in items if x and e else ():
                g.learn(g.mask(i), e["u"][i] ^ x[i])
            if g.won():
                return True
    return play


def pads(g, bt, corr, D, i):
    """The bit y of the honest signer from both pads, and whether the rest of the correction fits the key D."""
    m, low = bt["M"]["x"][i], (1 << bt["ell"]) - 1
    val = pad(bt["name"], (g.h.name, i), m, bt["ell"]) ^ pad(bt["name"], (g.h.name, i), m ^ D, bt["ell"]) ^ corr[i]
    y = val & 1
    return y, val >> 1 == (y * D ^ bt["M"]["y"][i] ^ bt["y"][i] * D ^ bt["K"]["y"][i] ^ y * bt["D"]) & low


def split(net):
    """Honest batches, then a false product. Two searches give the key of the first batches."""
    g, old = Game(net, MARKS), []
    sid = g.session()
    for _ in range(3):
        seen = g.prep(sid) and g.check() and g.layers()
        old.append((g.bt, g.ch["corr"], seen))
    g.prep(sid, dict(flip={0: 0}))
    g.check()
    ell, base = MARKS["ell"], pack(g.bt["S"], MARKS["ell"])
    low = next(v for v in range(1 << ell) if net.call() and digest(g.bt["name"], base ^ v, 0) == g.seen["digest"])
    for D in range(low, 1 << KAPPA, 1 << ell):
        if net.call() and all(pads(g, *old[0][:2], D, i)[1] for i in range(4)):
            for bt, corr, seen in old:
                g.by_carries({i: seen[i][0] ^ pads(g, bt, corr, D, i)[0] for i in range(20)}, bt)
    return g.won()


def bit_by_bit(net):
    """One bit of the key in each check of a call, then both pads of each transfer."""
    g = Game(net, BUCKETS)
    D = sum((not g.prep(g.session(), dict(proof=(1 << i, 0)))) << i for i in range(KAPPA))
    for _ in range(12):
        seen = g.prep(g.session()) and g.check() and g.deal() and g.layers()
        if seen:
            g.by_carries({k: seen[k][0] ^ pads(g, g.bt, g.ch["corr"], D, bk[0])[0] for k, bk in enumerate(g.bt["bk"])})
    return g.won()


def honest_view(prof, first=True, names=False):
    """A cheater that sends no false message. It reads bare shares of carries, or names its outputs and adds corrections."""
    def play(net):
        g = Game(net, prof, first)
        net.names = g.c.name if names else None
        for _ in range(12):
            seen = g.prep(g.session()) and g.check() and g.deal() and g.layers()
            if seen:
                lead, c = [bk[0] for bk in g.bt["bk"]] if g.bt["buckets"] else range(prof["N"]), g.ch["corr"]
                g.by_carries({k: seen[k][0] ^ seen[0][0] ^ (c[i] ^ c[lead[0]]) & 1 for k, i in enumerate(lead)} if names else {k: seen[k][-1 if first else 0] for k in range(len(lead))})
        return g.won()
    return play


def false_wire(prof, tries):
    """A false share of the last opening below the top, under a guess of the first bits of the key."""
    def play(net):
        g, val, N = Game(net, prof), lambda v: sum(x << t for t, x in enumerate(v)), prof["N"]
        for _ in range(tries):
            if g.prep(g.session()) and g.check() and g.layers(wire=N - 1, tag=net.r.getrandbits(prof["ell"])) and g.mine()["out"] != (val(g.mine()["idx"]) + val(g.bt["idx"])) >> N & 1:
                return True
    return play


def top_bit(net):
    """A test on the further bit gives the top index bit, and with the output the last carry."""
    g = Game(net, BUCKETS)
    for _ in range(120):
        v, took = g.bit(), []
        if g.prep(g.session(), None, None, lambda jh: took.append(net.test(g.bt["call"], g.h.name, "t", [0], v))) and g.check() and took[0] and g.deal() and g.layers([0] * 7 + [1, 0]):
            g.learn(g.mask(7), g.bt["out"] ^ g.e["u"][8] ^ v)
    return g.won()


def early_salt(net):
    g, items = Game(net, MARKS, False), range(8)
    for _ in range(6):
        if not g.prep(g.session(), dict(err=dict.fromkeys(items, 1), guess=dict.fromkeys(items, 0))):
            break
        cm = g.h.commit(**g.at, shifts=g.sc["shifts"])
        g.c.show(**g.at, shifts=g.sh["shifts"], com=cm["com"])
        ds = [digest(g.bt["name"], pack(g.bt["S"], 12) ^ sum((t >> k & 1) << 12 * k for k in items), 0) for t in range(256)]
        t = next((t for t, d in enumerate(ds) if com(g.bt["name"], "digest", g.h.name, cm.get("salt"), d) == cm["com"]), 0)
        if g.go(g.h.test_first(**g.at, digest=ds[t])) and g.enter():
            for k in items:
                g.learn(g.mask(k), g.e["u"][k] ^ t >> k & 1)
    return g.won()


def sums(pick, tries=120, req=None, passed=None, dealt=None, one_session=False, order=False):
    """An affine test on the items that pick names, in each batch."""
    def play(net):
        g = Game(net, BUCKETS)
        sid, g.known = g.session(), None
        for _ in range(tries):
            v, items = g.bit(), []

            def joined(jh):
                items.extend(pick(g, jh))
                if items:
                    net.test(g.bt["call"], g.h.name, "x", items, v)
            if g.prep(sid if one_session else g.session(), None, req, joined) and g.check():
                g.known = g.out["piece"]
                if passed:
                    passed(g, items)
                if g.deal(**dict(order=list(range(g.bt["n"]))) if order else {}):
                    (dealt or Game.whole)(g, items, v)
            if g.won():
                return True
    return play


every = lambda g, jh: range(g.bt["n"])
four = lambda g, jh: range(4)
lead = lambda g, jh: range(g.bt["N"] * g.bt["B"])
foreseen = lambda piece: lambda g, jh: g.c.order(g.c.mem[g.at["sid"]], dict(g.bt, kept=range(g.bt["n"])), piece(g, jh))[:4] if piece(g, jh) else []
formed = lambda g, piece: any(set(o[k:k + 4]) == {0, 1, 2, 3} for o in [g.c.order(g.c.mem[g.at["sid"]], g.bt, piece)] for k in range(0, 32, 4))


def grind(g, items):
    while g.net.call() and not formed(g, g.out["piece"]):
        g.bt["piece"] = g.c.fresh(16)


def toss(g, items):
    while not formed(g, g.out["piece"]):
        new = g.h.toss_again(**g.at, com=com(g.bt["name"], "piece", g.c.name, g.bt["psalt"], g.bt["piece"]))
        if not new:
            return
        g.out.update(new)


def opened(g, items, v):
    if g.unread:
        g.whole([i for bk in g.bt["bk"] for i in bk], v ^ par(sum(b << t for t, b in enumerate(g.unread))))


def carried(g, items, v):
    """The unread items come back in the next batch, whose digest shows them."""
    if g.enter():
        m, v = 0, v ^ par(sum(b << t for t, b in enumerate(g.e["u"][:-1])))
        for k in range(g.bt["N"]):
            m ^= g.mask(k)
        if g.prep(g.session(), dict(err=dict.fromkeys(range(3), 1), guess=dict.fromkeys(range(3), 0))):
            x = dict.fromkeys(range(3), 0) if g.check() else g.search([0, 1, 2])
            g.learn(m, v ^ x[0] ^ x[1] ^ x[2])


def old_values(net):
    """The index bits of one batch are the choices of the next. A false correction there shows one of them, at a pass and at a failure."""
    g = Game(net, BUCKETS)
    for _ in range(40):
        if g.prep(g.session()) and g.check() and g.deal() and g.enter():
            m = g.mask(0)
            if g.prep(g.session(), dict(err={0: 1}, guess={0: 0}), dict(own=True)):
                g.learn(m, 0 if g.check() else 1)
    return g.won()


def other_side(side, req, tries):
    """A test on y or r of one item gives the y of its bucket, and so one carry."""
    def play(net):
        g = Game(net, BUCKETS)
        for _ in range(tries):
            v, took = g.bit(), []
            if g.prep(g.session(), None, req, lambda jh: took.append(net.test(g.bt["call"], g.h.name, side, [0], v))) and g.check() and took[0] and g.deal():
                if side == "r":
                    if not g.sh["shifts"][0] ^ v ^ g.bt["z"][0]:
                        continue
                    v = 1 ^ g.bt["y"][0]
                d = dict(zip([i for bk in g.bt["bk"] for i in bk[1:]], g.dh["d"]))
                for k in (k for k, bk in enumerate(g.bt["bk"]) if 0 in bk and k):
                    seen = g.layers([int(i == k - 1) for i in range(9)])
                    g.learn(g.mask(k - 1), seen[k][0] ^ v ^ d.get(0, 0) ^ g.bt["carry"][k][0])
            if g.won():
                return True
    return play


def each_item(net):
    g = Game(net, BUCKETS, False)
    for _ in range(12):
        x = {i: g.bit() for i in range(35)}
        if g.prep(g.session(), dict(err=dict.fromkeys(x, 1), guess=x)):
            g.c.show(**g.at, shifts=g.sh["shifts"], **g.h.commit(**g.at, shifts=g.sc["shifts"]))
            out = g.h.test_first(**g.at, digest=[h("item", g.bt["name"], i, s) for i, s in enumerate(g.bt["S"])])
            g.bt["kept"] = out and out["kept"]
            if g.go(out) and g.deal() and g.enter():
                for k, bk in enumerate(g.bt["bk"]):
                    g.learn(g.mask(k), g.e["u"][k] ^ par(sum(x[i] << t for t, i in enumerate(bk))))
    return g.won()


def twice(prof):
    """One mask under two wires."""
    def play(net):
        g = Game(net, prof)
        for _ in range(5):
            if g.prep(g.session()) and g.check() and g.deal():
                a = g.enter(places=[0] * prof["N"])
                for k in range(prof["N"]) if a else ():
                    g.learn(g.mask(0) ^ g.mask(k), a["u"][0] ^ a["u"][k])
        return g.won()
    return play


def rerun(prof, first, back=lambda g: True):
    """The adder runs on own bits of zero, where no carry arises, and then again on other own bits. The masks cancel in the sum of both openings. back is a move between the runs."""
    def play(net):
        g, N = Game(net, prof, first), prof["N"]
        for _ in range(8):
            a = g.prep(g.session()) and g.check() and g.deal() and g.layers([0] * (N + 1))
            old = a and [x[0] for x in g.bt["carry"]]
            b = a and back(g) and g.layers([g.bit() for _ in range(N + 1)])
            if b:
                g.by_carries({k: a[k][0] ^ b[k][0] ^ old[k] for k in range(N)})
        return g.won()
    return play


def restored(g):
    """A reset after the pass, and the true digest once more."""
    g.h.restart()
    return g.go(g.h.test_first(**g.at, digest=g.bt["dg"]))


def digests(net):
    """Errors on nine items, and one digest after another until the honest first signer passes. A bucket among these items then has a known mask."""
    g, items = Game(net, BUCKETS, False), range(9)
    for _ in range(1500):
        if g.prep(g.session(), dict(err=dict.fromkeys(items, 1), guess=dict.fromkeys(items, 0))):
            g.c.show(**g.at, shifts=g.sh["shifts"], **g.h.commit(**g.at, shifts=g.sc["shifts"]))
            base, ell = pack(g.bt["S"], g.bt["ell"]), g.bt["ell"]
            for t in range(512):
                if not net.call():
                    return None
                out = g.h.test_first(**g.at, digest=digest(g.bt["name"], base ^ sum((t >> k & 1) << ell * k for k in items), 0))
                if out or net.refused[-1][2] == "order":
                    break
            if g.go(out) and g.deal() and g.enter():
                for k, bk in enumerate(g.bt["bk"]):
                    if set(bk) <= set(items):
                        g.learn(g.mask(k), g.e["u"][k] ^ par(t & sum(1 << i for i in bk)))
        if g.won():
            return True


def pair(net, prof, roles=(None,) * 3, per=3, resets=0, act=None, split=False):
    """Two honest signers, with several sessions and batches in random order. A step that waits is asked again. Gives the batches that end with a true output, and whether no mark is left."""
    P, done, r = [Signer(net, j, prof, (1, 2)) for j in (1, 2)], 0, net.r
    for turn in range(resets + 1):
        jobs = []
        for role in roles if turn == 0 else (None,) * len(roles):
            hi = [p.hello(peer=3 - p.name) for p in P]
            sid = [p.start(peer=3 - p.name, role=role, **o) for p, o in zip(P, hi[::-1])][0]["sid"]
            a, z = P if P[0].mem[sid]["first"] else P[::-1]
            jobs += [dict(at=dict(sid=sid, b=b), a=a, z=z, m={}) for b in range(per)]
        steps = [("ja", "a", "join", ()), ("jz", "z", "join", ()), ("ca", "a", "call", ("jz", "ja")), ("cz", "z", "call", ("ja", "jz")), ("sa", "a", "shift", ("cz", "ca")), ("sz", "z", "shift", ("ca", "cz")),
                 ("cm", "a", "commit", ("sz", "sa")), ("sh", "z", "show", ("cm", "sa", "sz")), ("ta", "a", "test_first", ("sh",)), ("tz", "z", "test_second", ("ta",))]
        for _ in range(3000):
            todo = [(j, st) for j in jobs for st in steps if st[0] not in j["m"] and all(d in j["m"] for d in st[3])]
            if not todo:
                break
            but = lambda *late: [x for x in todo if len(set(roles)) > 1 and x[1][0] not in late and not x[0].get("waits")]
            j, (nm, who, f, deps) = r.choice(but("sh", "ta", "tz") or but("ta", "tz") or todo)  # with named roles the network holds back the digests, and then their tests
            m = j["m"]
            out = getattr(j[who], f)(**j["at"], **dict(request=j[who].name * (split and turn == 0)) if f == "join" else dict(m["cm"], **m["sa"]) if f == "show" else dict(salt=m["ta"]["salt"]) if nm == "tz" else m[deps[0]])
            if out is not None:
                m[nm] = out
                if nm == "sh" and act and turn == 0:
                    act(j["a"], j["z"], j["at"])
            else:
                j["waits"] = True
        for j in (x for x in jobs if "tz" in x["m"] and (turn or not act)):
            at, a, z, m = j["at"], j["a"], j["z"], j["m"]
            if prof["B"] > 1:
                d = [a.deal(**at, **m["tz"]), z.deal(**at, piece=m["ta"]["piece"], psalt=m["ta"]["psalt"])]
                a.merge(**at, **d[1]), z.merge(**at, **d[0])
            e = [a.enter(**at), z.enter(**at)]
            o = [a.begin(**at, **e[1]), z.begin(**at, **e[0])]
            while o[0]:
                o = [a.layer(**at, **o[1]), z.layer(**at, **o[0])]
            x, y = (p.mem[at["sid"]]["batches"][at["b"]] for p in (a, z))
            done += x["out"] == y["out"] == sum(v + w << t for t, (v, w) in enumerate(zip(x["idx"], y["idx"]))) >> prof["N"] & 1
        [p.restart() for p in P]
    return done, not any(f for p in P for f in p.disk["marks"].values())


def early_leave(net):
    """The second leaves before its digest and tells the first, which has committed."""
    a, z = (Signer(net, j, MARKS, (1, 2)) for j in (1, 2))
    ha, hz = a.hello(peer=2), z.hello(peer=1)
    at = dict(a.start(peer=2, **hz), b=0)
    z.start(peer=1, **ha)
    ja, jz = a.join(**at), z.join(**at)
    ca, cz = a.call(**at, **jz), z.call(**at, **ja)
    a.shift(**at, **cz)
    a.commit(**at, **z.shift(**at, **ca))
    return a.leave(**at) is None and z.leave(**at) == {} == a.leave(**at, peer=True) and not a.mem[at["sid"]]["batches"]


def stall(act): return lambda n: pair(n, MARKS, (None,), 1, 2, act)[0] == 0
def two_names(n): return pair(n, MARKS, (None,), 1, 2, split=True)[0] == 0


TABLE = [
    ("form", "the form is formed, against a request for single items with no marks; the key", [one_bit(req=dict(form="none"))]),
    ("cap", "the cap on marks is formed; the key", [one_bit(req=dict(cap=999)), one_bit(False, dict(cap=999))]),
    ("B", "the size of a bucket is formed; the key", [sums(lambda g, jh: [0], req=dict(B=1))]),
    ("N", "the number of buckets is formed; the key", [sums(four, 1500, dict(N=1))]),
    ("ell", "the length of a tag is formed; a false product", [forge(BUCKETS, dict(ell=3))]),
    ("filed", "a resharing keeps marks; the key", [one_bit(failed=both_reshare), one_bit(False, failed=both_reshare)]),
    ("marks stay", "marks stay at a restart; the key", [one_bit(failed=lambda g: g.h.restart()), one_bit(False, failed=lambda g: g.h.restart())]),
    ("nothing stored", "nothing of a batch is stored; the key by a second run of the adder, and at cap 2 by a second digest", [rerun(MARKS, False, restored), one_bit(False, cut=True, failed=again, prof=dict(MARKS, cap=2))]),
    ("role", "roles are formed; a stall", [lambda n: pair(n, MARKS, (1, 2), 1, 2)[0] == 0]),
    ("room", "a mark needs room; the key", [one_bit()]),
    ("clear by name", "only the named check clears; the key", [one_bit(before=stock, failed=lambda g: g.stock and g.h.layer(**g.stock.pop()) and None)]),
    ("one name", "the cheater keeps its name; the key", [one_bit(failed=renamed)]),
    ("leave waits", "a leave waits for an open check; a stall", [stall(lambda a, z, at: a.leave(**at)), stall(lambda a, z, at: z.leave(**at))]),
    ("leave waits, leave keeps the mark", "this, and a leave clears no mark; the key", [one_bit(failed=lambda g: g.h.leave(**g.at, peer=True))]),
    ("open checks end", "open checks outlast their session; a stall", [stall(lambda a, z, at: a.end(sid=at["sid"])), stall(lambda a, z, at: z.end(sid=at["sid"])), stall(lambda a, z, at: (a.reshare(), z.reshare()))]),
    ("failure ends", "a failure ends the session; the key by further digests, at cap 2 and with buckets", [one_bit(False, failed=again, prof=dict(MARKS, cap=2)), digests]),
    ("one batch, call named", "both hold one name of the batch, and it names the call under the trees; a stall", [two_names]),
    ("fresh key", "a key for each batch; the key by two searches", [split, split]),
    ("fresh key, key not stored", "this, and no key outlasts its session; the key bit by bit", [bit_by_bit]),
    ("fresh items", "no old value is a choice; the key", [old_values]),
    ("fresh piece", "a piece for each batch; the key", [sums(foreseen(lambda g, jh: g.known), one_session=True)]),
    ("chooses by x", "it chooses by x only; the key", [other_side("y", dict(sides="xy"), 200)]),
    ("narrow source", "the source admits tests on x only; the key", [other_side("y", None, 200), other_side("r", None, 800), top_bit]),
    ("pads name the item", "pads name the item; the key", [honest_view(MARKS, names=True), honest_view(BUCKETS, names=True)]),
    ("unread count", "B - 1 items more; the key", [sums(every)]),
    ("mark at the call", "a mark at the check of the call; a false product", [forge(MARKS, None, 40000, True)]),
    ("commitment first", "the commitment comes before the digest; the key", [searched(8, "late")]),
    ("mark at show", "a mark before the digest; the key, a false product", [one_bit(), forge(MARKS, None, 40000)]),
    ("mark at test", "a mark before the test; the key", [one_bit(False, cut=True)]),
    ("digest", "the digest is tested; a false product", [untested]),
    ("one verdict", "one verdict for all items; the key", [each_item]),
    ("salt after the pass", "the salt leaves after the pass; the key", [early_salt]),
    ("opening", "the opening is tested; the key", [searched(8, "open")]),
    ("piece after the pass", "the piece leaves after the pass; the key", [sums(foreseen(lambda g, jh: jh.get("piece")))]),
    ("piece opens", "the piece meets its commitment; the key", [sums(four, passed=grind)]),
    ("one toss", "one toss; the key", [sums(four, passed=toss)]),
    ("dealing", "the dealing is formed; the key", [sums(four, order=True)]),
    ("unread by the coin", "the coin picks the unread items; the key", [sums(lead)]),
    ("unread never open", "unread items never open; the key", [sums(every, dealt=opened)]),
    ("unread end, fresh items", "unread items are not kept, and no old value is a choice; the key", [sums(every, dealt=carried)]),
    ("tags on d", "the differences meet their tags; a false product", [false_d]),
    ("inputs after the pass", "inputs enter after the pass; the key at one failure", [searched(17, "early")] * 2),
    ("one gate", "a mask serves one gate; the key", [twice(MARKS), twice(BUCKETS)]),
    ("serves once", "a mask serves once; the key by a second run of the adder", [rerun(MARKS, True), rerun(BUCKETS, False)]),
    ("form of the carry", "the form of the carry; the key", [honest_view(p, f) for p in (MARKS, BUCKETS) for f in (True, False)]),
    ("tags on openings", "openings meet their tags; a false output", [false_wire(MARKS, 30)]),
    ("whole tags", "tags are whole; a false output", [false_wire(dict(MARKS, ell=8, N=4), 3000)]),
]
IDLE = [
    ("other sessions end", "a failure ends the other sessions", [one_bit(False, before=sessions)]),
    ("leave keeps the mark", "a leave clears no mark, alone", [one_bit(failed=lambda g: g.h.leave(**g.at, peer=True))]),
    ("one batch", "both hold one name of the batch, alone", [two_names]),
    ("key not stored", "no key outlasts its session, alone", [bit_by_bit]),
    ("unread end", "unread items are not kept, alone", [sums(every, dealt=carried)]),
    ("failure ends", "a failure ends the session, with marks at cap 1", [one_bit(False, failed=again)]),
]
HONEST = [lambda n, p=p: pair(n, p, resets=1) == (18, True) for p in (MARKS, dict(MARKS, cap=2), BUCKETS) for _ in range(5)] + [early_leave] * 5
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


controls(check, TABLE, IDLE, HONEST, make=World)
for cap in (1, 2, 3):
    for holders in (1, 2):
        net = World(cap)
        games = [Game(net, dict(MARKS, cap=cap), first) for first in (True, False)[:holders]]  # one name of the cheater, between those of the holders
        [one_bit()(net, g) for g in games]
        check("under all rules, cap %d and %d honest holders: %d failed tests" % (cap, holders, sum(g.fails for g in games)), sum(g.fails for g in games) == cap * holders)
print("%d rows with %d plays, and %d idle rows with %d plays" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), sum(len(x[2]) for x in IDLE)))
print("%d checks fail" % len(bad))
sys.exit(1 if bad else 0)
