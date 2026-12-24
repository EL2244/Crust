"""The roles of the all-live signer and of a ramp with masks on the commitments, at full size, as parties that take messages (proofs/masked-images.md, Tables A to C).

A dealer stands for keys on both signers, links are ideal tags, SHAKE256 serves for H, and Sample gives rounded normals. A rest is the whole share, with no estimates,
and one seal ties parcel and record in both forms.
Each new or changed test has a name, which a play can drop. Tests of the bases that do not change refuse under the name "base".
"""
import functools, hashlib, importlib, sys
from itertools import combinations
from math import ceil, sqrt
from pathlib import Path
import numpy as np
from _inputs_kit import Net, Party, Refused, rising, step
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "rime"), str(HERE.parent / "all-live")]
_steer, _mldsa, _rows = (importlib.import_module(m) for m in ("_steer", "_mldsa", "_rows"))
Q, ZETAS, times, centred, ps = _mldsa.Q, _mldsa.ZETAS, _mldsa.times, _mldsa.centred, _mldsa.SETS[65]
_steer.FILTER[65] = 1250
V0, BITS, K, WEIGHT, cache = 2 * 1183**2, 10, 3, np.repeat([1] * 5 + [32] * 6, 256), functools.lru_cache(maxsize=4096)
TAB = next(r["table"] for r in _rows.rows() if (r["kind"], r["t"], r["n"]) == ("narrow", 5, 9))      # B = 0.0393, 20 cells


def row(first, T, f, ramp):
    n = T if ramp else 4
    V = 460_000_000 // n
    return dict(name=bytes([first, T, 4] + [0, 1] * ramp), masked=first > 64, ramp=ramp, T=T, N=4, f=f, h=T - f if ramp else 5 - T, V=V, D=1 + ramp,
                hid=ceil(sqrt(n * V + n * 4**(23 - BITS) / 12)), var=(14.3, 0.95) if ramp else (16.6, 1.11))


LIVE, RAMP = row(65, 3, 2, False), row(65, 3, 1, True)
LONE = [row(65, 4, 3, False), row(66, 3, 2, True)]      # rows with one honest signer, which no table covers
PRINTED = {r["name"]: r for r in (LIVE, RAMP, row(1, 3, 2, False), row(1, 3, 1, True))}
BUILD = PRINTED | {r["name"]: r for r in LONE}


def H(label, *parts, n=64): return hashlib.shake_256(b"masked/" + label.encode() + b"\0" + b"".join(parts)).digest(n)
def le(x, n=2): return int(x).to_bytes(n, "little")
def cut(b, n): return [b[a:a + n] for a in range(0, len(b) - n + 1, n)]
def pack(v, bits): return _mldsa.pack(np.asarray(v, np.int64) % (1 << bits), bits)
def unpack(b, bits): return np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little")[:len(b) * 8 // bits * bits].reshape(-1, bits).astype(np.int64) @ (1 << np.arange(bits))
def sample(v1, v2, key): return np.rint(np.random.default_rng(list(key)).normal(size=2816) * np.repeat([sqrt(v1), sqrt(v2)], [1280, 1536])).astype(np.int64)
def image(a, y): return (_mldsa.mat_vec(a, y[:1280] % Q, ZETAS) + y[1280:]) % Q
def cell(w): return (w + (w >> 10)) >> (23 - BITS)
def opened(x, n): return (((2 * (x % (1 << BITS)) + n) * Q) >> (BITS + 1)) % Q
def bitset(S): return le(sum(1 << j - 1 for j in S), 8)
def members(b): return [j + 1 for j in range(64) if int.from_bytes(b, "little") >> j & 1]
def reserve(r): return -(-V0 // r["h"]) if r["masked"] else V0


def wide(label, key, name, count, size=10):
    b = np.frombuffer(H(label, key, name, n=count * size), np.uint8).astype(np.int64).reshape(count, 2, size // 2) @ (1 << 8 * np.arange(size // 2))
    return (b[:, 0] + b[:, 1] % Q * (2**(4 * size) % Q)) % Q


def passes(x, r, keep):
    a = [int(v) for v in sum(w * np.correlate(np.r_[p, -p[:127]], p) for w, p in zip(WEIGHT[::256], x.reshape(11, 256)))]
    room = 32 * 393**2 * (r["V"] - keep) * r["D"]**2 - 49 * 10**8 * a[0]
    return room >= 0 and room**2 >= 5000 * 10**16 * sum(v * v for v in a[1:])


def share(r, pieces, S):
    """D times the share in the set S. A piece is filed under its holders."""
    return sum(p * (r["D"] // len(set(U) & set(S))) for U, p in pieces.items())


def sets(r, i): return [S for S in combinations(range(1, 5), r["T"] if r["ramp"] else 4) if i in S]


def accept(r, y, v, pad, PV, coin):
    P, E, Z, D = int((WEIGHT * y) @ v), int((WEIGHT * v) @ v), 32 * r["V"], r["D"]
    left, lo, hi = pad * abs(pad) * 400 * Z * (393**2 * D * D * Z - 10**8 * E), 0, 401
    while lo < hi:      # the edges rise, so a search finds the cell
        gap = ((lo + hi) // 2 - 200) * 393 * D * Z - 20 * 10**4 * P
        lo, hi = ((lo + hi) // 2 + 1, hi) if left >= PV * gap * abs(gap) else (lo, (lo + hi) // 2)
    return int(coin >> 1 < TAB[lo])


@cache
def pad(gid, j, sd, k): return unpack(H("commit-pad", gid, le(j), sd, le(k), n=192 * BITS), BITS)


@cache
def group(record):
    r = BUILD.get(record[:len(record) - 1952 - 2496])
    if r is None:
        return None
    pk = record[len(r["name"]):-2496]
    a, t0 = _mldsa.expand_a(ps, pk[:32]), 4096 - unpack(record[-2496:], 13)
    return dict(row=r, gid=H("group", record), pk=pk, a=a, t1=unpack(pk[32:], 10), key=_steer.Key(ps, a, t0, r["hid"]))


@cache
def steer(record, mu, w): return _steer.steer(group(record)["key"], mu, np.frombuffer(w, np.int64))


def pick(record, S, mu, total, seeds, k):
    x = unpack(total[192 * BITS * k:192 * BITS * (k + 1)], BITS) - sum(pad(group(record)["gid"], j, sd, k) for j, sd in zip(S, seeds))
    return steer(record, mu, opened(x, len(S)).tobytes())


def ask(r, at, x):
    """The head of a request of Commit (1), Reveal (2), Flag (3) or Respond (4)."""
    return le(at, 1) + le(0) + x if r["ramp"] else x[16 * at - 32:16 * at]


class World(Net):
    """A net that also keeps what judges a play: the dealt keys, each honest state with its images and bare responses, the order of seeds and bits,
    each accept bit with its pad, and who answered under each label."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.dealt, n.states, n.answers, n.log, n.bits = {}, {}, {}, [], []


class Role(Party):
    def forms(s, rule):
        """True if a value is formed as the text says. Cheaters follow the same form, so that their values fit."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def base(s, ok):
        if not (ok or s.corrupt):
            raise Refused("base")

    def tag(s, gid, S, hds):
        return H("image", gid if s.forms("tag reads gid") else b"", bitset(S) if s.forms("tag reads S") else b"", hds if s.forms("tag reads handles") else b"")

    def veil(s, key, tag, k):
        name = (tag if s.forms("mask reads tag") else b"") + le(k if s.forms("mask reads k") else 0)
        return wide("veil" if s.forms("mask label") else "mask", key, name, 1536, 10 if s.forms("mask width") else 2)

    def ssid(s, g, mu, S, cms, total, tag): return H("session", g["gid"], mu, bitset(S) * g["row"]["ramp"], cms, total, tag if s.forms("tag in ssid") else b"")

    def reply(s, g, i, at, x, asked=b""):
        """The head of a reply, from Offer (0) to Respond (4)."""
        at = at or (0 if s.forms("step of Offer") else 1)
        if at == 1 and not s.forms("head reads the request"):
            asked = asked[:32]
        return le(at, 1) + le(i) + x if g["row"]["ramp"] else H("reply", x, le(i), le((at - 1) % 5, 1), asked, n=64)


class Dealer(Role):
    def __init__(s, net, r, scale=1.0): super().__init__(net, "dealer"); s.row, s.scale = r, scale

    @step()
    def deal(s):
        r = s.row
        s.need(printed_row=r["name"] in PRINTED)
        draw = lambda: sample(*(v * s.scale for v in r["var"]), s.fresh())
        keep, pieces = reserve(r) if s.keeps("reserve at the dealer") else 0, {}
        for U in combinations(range(1, 5), 5 - r["T"] if r["ramp"] else 1):
            pieces[U] = draw() if r["ramp"] else next(x for x in (draw() for _ in range(999)) if passes(x, r, keep))
        rho, total = s.fresh(), sum(pieces.values())
        t1, t0 = _mldsa.power2round(image(_mldsa.expand_a(ps, rho), total))
        record = r["name"] + _mldsa.pk_encode(rho, t1) + pack(4096 - t0, 13)
        keys = {(i, j): s.fresh() for i in range(1, 5) for j in range(i, 5)}
        s.net.dealt[record[-4448:-2496]] = total
        mine = lambda i: dict(pieces={U: p for U, p in pieces.items() if i in U}, keys={j: keys[min(i, j), max(i, j)] for j in range(1, 5)})
        return dict(record=record, parcels={i: mine(i) | dict(seal=H("seal", keys[i, i], le(i), H("group", record))) for i in range(1, 5)})


class Signer(Role):
    """One process. Its host keeps a disk, the approvals of the application and, if store is set, the replies to Commit.
    Without a rule on memory the disk also keeps each handle or state, and not its use."""
    between = None

    def __init__(s, net, i, corrupt=False, disk=None, words=None, store=False):
        super().__init__(net, i, corrupt)
        s.i, s.disk, s.words, s.store, s.g, s.sent = i, {} if disk is None else disk, {} if words is None else words, store, None, {}
        s.spent = set()
        s.handles, s.states = dict(s.disk.get("handles", {})), dict(s.disk.get("states", {}))

    @step("record", "parcel")
    def load(s, record, parcel):
        g = group(record)
        s.base(g)
        r = g["row"]
        keep = (reserve(r) if s.keeps("shared reserve at Load") else V0) if s.keeps("reserve at Load") else 0
        s.need(printed_row=r["name"] in PRINTED, seal=parcel["seal"] == H("seal", parcel["keys"][s.i], le(s.i), g["gid"]))
        s.base(s.corrupt or all(passes(share(r, parcel["pieces"], S), r, keep) for S in sets(r, s.i)))
        s.g, s.row, s.record, s.pieces, s.keys = g, r, record, parcel["pieces"], parcel["keys"]
        s.disk.update(record=record, parcel=parcel)
        return True

    def link(s, via): return via if s.keeps("requester") else None      # of a handle
    def owner(s, via): return None if s.corrupt else via      # of a state or a stored reply, as in the bases

    @step("via", "name")
    def offer(s, via, name):
        g = s.g
        s.base(g and len(name) == 32 and (not s.row["ramp"] or name[:16] == g["gid"][:16]))
        s.need(form_from_the_row=s.row["masked"])
        fresh = s.fresh(48) if s.keeps("bytes of Offer") or s.corrupt else H("fresh", name, n=48)
        hd = H("handle", g["gid"] + le(s.i) if s.forms("handle names gid and party") else b"", fresh)
        s.handles[hd] = dict(via=s.link(via), nm=name[16:], fresh=fresh, by=via, of=(g["gid"], s.i))
        for old in [h for h, o in s.handles.items() if o.get("by") == via or not s.keeps("cap for each link")][:-8]:
            del s.handles[old]
        if not s.keeps("handles in memory"):
            s.disk.setdefault("handles", {})[hd] = s.handles[hd]
        return dict(head=s.reply(g, s.i, 0, name[16:] if s.row["ramp"] else g["gid"], name), hd=hd)

    @step("via", "head", "hds", "S?")
    def commit(s, via, head, hds, S=None):
        s.base(s.g and (S is not None or not s.row["ramp"]))
        r, asked = s.row, head + (S or b"") + hds
        s.need(S_formed=r["ramp"] or S is None)
        T = members(S) if S else [1, 2, 3, 4]
        own = hds[64 * T.index(s.i):64 * T.index(s.i) + 64] if s.i in T else None
        filed = (s.owner(via), asked if s.keeps("same request") else own)
        if filed in s.sent:
            return s.sent[filed]
        mine = [hd for hd, o in s.handles.items() if o["via"] == s.link(via) and (not r["ramp"] or not s.keeps("name in the head") or head == ask(r, 1, o["nm"]))]
        mine = [hd for hd in mine if s.handles[hd]["of"] == (s.g["gid"], s.i)] if s.keeps("kept with gid and party") else mine
        mine = [hd for hd in mine if hd == own] if s.keeps("handle at its place") else mine
        if not mine:
            raise Refused("handle once" if own in s.spent else "handle at its place")
        o = s.handles[mine[-1]]
        if not s.keeps("one act"):
            f, s.between = s.between, None
            f and f()
        if s.keeps("handle once"):
            s.handles.pop(mine[-1], None), s.spent.add(mine[-1])      # spent only names the refusal
        f, s.between = s.between, None
        f and f()
        s.need(lengths_at_Commit=len(hds) == 64 * len(T) and len(head) == (19 if r["ramp"] else 32),
               size_at_Commit=not r["ramp"] or len(T) == r["T"], range_at_Commit=max(T) <= 4)
        fresh = o["fresh"] if not s.keeps("bytes of Commit") and not s.corrupt else None
        out = s.draw(via, fresh, head, o["nm"], asked, T, s.tag(s.g["gid"], T, hds))
        if s.store:
            s.sent[filed] = out
        return out

    @step("via", "name")
    def plain(s, via, name):
        """The Commit of the base."""
        s.base(s.g and len(name) == 32)
        s.need(form_from_the_row=not s.row["masked"])
        return s.draw(via, None, name, name[16:], name, None, b"")

    def others(s, T):
        """The other members of T. A party refuses a set with a member whose pair key it lacks, and without this rule it skips the member."""
        s.need(held_key=all(j in s.keys for j in T))
        return [j for j in T if j != s.i and j in s.keys]

    def draw(s, via, fresh, head, nm, asked, T, tag):
        r, gid = s.row, s.g["gid"]
        over = s.others(T if s.forms("masks over S") else s.keys) if T else []
        fresh = fresh or (s.fresh(48) if s.keeps("fresh bytes") or s.corrupt else H("fresh", head, n=48))
        tk = H("token", gid, le(s.i), s.keys[s.i], fresh)
        sd = H("seed", tk, n=48)
        cm, y = H("commit", gid, le(s.i), sd), [sample(32 * r["V"], r["V"], H("nonce", tk, le(k), n=32)) for k in range(K)]
        w = [image(s.g["a"], v) for v in y]
        m = [sum((1 if j > s.i else -1) * s.veil(s.keys[j], tag, k) for j in over) for k in range(K)]
        d = [cell((w[k] + m[k]) % Q) if s.forms("mask before the cut") else cell(w[k]) + m[k] for k in range(K)]
        s.put(1, via, dict(tk=tk, sd=sd, cm=cm, y=y, S=T, tag=tag, nm=nm))
        s.corrupt or s.net.states.setdefault(cm, []).append(dict(i=s.i, w=w, tag=tag, S=T, labels=set(), asked=set(), z={}))
        return dict(head=s.reply(s.g, s.i, 1, nm if r["ramp"] else gid, asked), cm=cm, sw=b"".join(pack(d[k] + pad(gid, s.i, sd, k), BITS) for k in range(K)))

    def put(s, stage, via, st):
        s.states[stage, s.owner(via), st["cm"]] = st
        if not s.keeps("states in memory"):
            s.disk.setdefault("states", {})[stage, s.owner(via), st["cm"]] = st

    def take(s, stage, via, fits):
        """Picks a state of this link. A request that picks none uses nothing up."""
        mine = [k for k, st in s.states.items() if s.g and k[:2] == (stage, s.owner(via)) and fits(st)]
        if not mine:
            raise Refused("base")
        return s.states.pop(mine[-1]) if s.keeps("used up") else s.states[mine[-1]]

    @step("via", "head", "cms", "total", "S?", "msg?")
    def reveal(s, via, head, cms, total, S=None, msg=None):
        s.base(s.g and (S is not None) == s.row["ramp"])
        r, g = s.row, s.g
        T = members(S) if r["ramp"] else [1, 2, 3, 4]
        st = s.take(1, via, lambda st: s.i in T and cut(cms, 64)[T.index(s.i):T.index(s.i) + 1] == [st["cm"]] and (not r["ramp"] or head == ask(r, 2, st["nm"]) and len(cms) >= 64 * len(T)))
        word = msg if s.corrupt or not s.keeps("approval") else s.words.get(g["gid"])
        s.need(kept_set=not r["ramp"] or st["S"] in (None, T), size_at_Reveal=not r["ramp"] or len(T) == r["T"], range_at_Reveal=max(T) <= 4, approval=word is not None)
        s.base(len(cms) == 64 * len(T) and len(total) == 192 * BITS * K)
        mu = _mldsa.message_hash(g["pk"], b"", word)
        ssid = s.ssid(g, mu, T, cms, total, st["tag"])
        s.base(r["ramp"] or head == ask(r, 2, ssid))
        s.corrupt or s.net.log.append(("sd", st["tag"]))
        s.put(2, via, st | dict(mu=mu, ssid=ssid, cms=cms, total=total, T=T))
        return dict(head=s.reply(g, s.i, 2, ssid), sd=st["sd"])

    @step("via", "head", "seeds")
    def flag(s, via, head, seeds):
        st = s.take(2, via, lambda st: head == ask(s.row, 3, st["ssid"]))
        sds, T = cut(seeds, 48), st["T"]
        s.base(len(seeds) == 48 * len(T))
        s.need(seeds=all(H("commit", s.g["gid"], le(j), sd) == cm for j, sd, cm in zip(T, sds, cut(st["cms"], 64))))
        picks = [pick(s.record, T, st["mu"], st["total"], sds, k) for k in range(K)]
        lb, x = H("label", st["ssid"], *(b"\1" + p[2] if p else bytes(49) for p in picks)), share(s.row, s.pieces, T)
        pd, coins = sample(2**31, 1, H("score-pad", st["tk"], lb, le(0), n=32)), cut(H("coin", st["tk"], lb, n=8 * K), 8)
        PV = sum(2**(31 + 28 * u) for u in range(4 if s.forms("pad variance") else 3))
        pads = [sum(int(pd[4 * k + u]) << 14 * u for u in range(4)) for k in range(K)]
        bits = [0 if p is None else 1 if s.corrupt else accept(s.row, st["y"][k], times(p[3], x), pads[k], PV, int.from_bytes(coins[k], "little")) for k, p in enumerate(picks)]
        s.corrupt or (s.net.states[st["cm"]][-1]["labels"].add(lb), s.net.log.append(("bits", st["tag"])), s.net.bits.extend((b, g) for b, g, p in zip(bits, pads, picks) if p))
        s.put(3, via, st | dict(lb=lb, picks=picks, bits=bits, x=x))
        return dict(head=s.reply(s.g, s.i, 3, st["ssid"]), bits=pack(bits, 1))

    @step("via", "head", "ks")
    def respond(s, via, head, ks):
        st = s.take(3, via, lambda st: head == ask(s.row, 4, st["ssid"]))
        s.base(1 <= len(ks) <= 2 and rising(ks) and 0 <= ks[0] and ks[-1] < K and all(st["bits"][k] for k in ks))
        out, over = b"", s.others(st["T"])
        for k in ks:
            z = st["y"][k][:1280] + times(st["picks"][k][3], st["x"][:1280]) % Q * pow(s.row["D"], -1, Q)
            out += pack((z + sum((1 if j > s.i else -1) * wide("mask", s.keys[j], st["lb"] + le(k), 1280) for j in over)) % Q, 23)
            if not s.corrupt:
                s.net.answers.setdefault((st["lb"], k, tuple(st["T"])), {})[s.i] = st["cm"]
                s.net.states[st["cm"]][-1]["asked"].add(k)
                s.net.states[st["cm"]][-1]["z"][k] = z % Q
        return dict(head=s.reply(s.g, s.i, 4, st["ssid"], b"".join(map(le, ks))), z=out)


class Coordinator(Role):
    """It holds no secret. A reply comes as (place, tag of the link, message). It gives the next request, or notes whom it names."""

    def __init__(s, net, links, record, r, gid, corrupt=False):
        """The row r comes from the caller, and gid from the parties over a channel that it trusts."""
        super().__init__(net, "cheat" if corrupt else "coordinator", corrupt)
        s.links, s.record, s.g, s.row, s.blamed, s.old = links, record, group(record), r, None, {}
        s.fixed = net.rng.bytes(32)
        tests = {"row at the coordinator": record.startswith(r["name"]), "gid compared": s.g["gid"] == gid, "printed row": r["name"] in PRINTED}
        failed = [rule for rule, ok in tests.items() if s.keeps(rule) and not ok]
        s.ready = not failed
        net.refused += [(s.name, "load", rule) for rule in failed[:1]]

    def blame(s, rule, bad):
        if bad and (s.keeps(rule) if rule != "base" else not s.corrupt):
            s.blamed = bad[0]
            raise Refused(rule)

    def heard(s, replies, at, x, asked, sizes, rule="base"):
        """One reply for each place: the first on its link and under its head."""
        fits = lambda j, t, m: m and (not s.keeps("reply link") or s.net.valid(s.links[j], t, "reply", m)) and (not s.keeps("reply head") or m.get("head") == s.reply(s.g, j, at, x, asked))
        ms = [next((m for i, t, m in replies if i == j and fits(i, t, m)), None) for j in s.S]
        if None in ms:
            raise Refused("silence")
        s.keeps("length of a handle")
        s.blame(rule, [j for j, m in zip(s.S, ms) if any(len(m.get(f, b"")) != n for f, n in sizes.items())])
        return ms

    def start(s, S):
        if not (s.ready or s.corrupt):
            return None
        s.S, s.call, s.tg = list(S), s.net.rng.bytes(32) if s.keeps("fresh request") or s.corrupt else s.fixed, b""
        if s.row["ramp"]:
            s.call = s.g["gid"][:16] + s.call[16:]
        s.x, s.asked = s.call[16:] if s.row["ramp"] else s.g["gid"], s.call
        return dict(name=s.call)

    @step("replies")
    def offered(s, replies):
        hds = b"".join(m["hd"] for m in s.heard(replies, 0, s.x, s.call, dict(hd=64), "length of a handle"))
        return s.listed(hds if s.keeps("one list") or s.corrupt else s.old.setdefault(tuple(s.S), hds))

    def listed(s, hds, head=None):
        q = dict(head=ask(s.row, 1, s.x), hds=hds, S=bitset(s.S)) if s.row["ramp"] else dict(head=head or (s.net.rng.bytes(32) if s.keeps("fresh head") or s.corrupt else s.fixed), hds=hds)
        s.tg, s.asked = s.tag(s.g["gid"], s.S, hds), q["head"] + q.get("S", b"") + hds
        return q

    @step("replies", "msg")
    def committed(s, replies, msg):
        ms = s.heard(replies, 1, s.x, s.asked, dict(cm=64, sw=192 * BITS * K))
        s.cms, s.total, s.mu = b"".join(m["cm"] for m in ms), pack(sum(unpack(m["sw"], BITS) for m in ms), BITS), _mldsa.message_hash(s.g["pk"], b"", msg)
        s.sid = s.ssid(s.g, s.mu, s.S, s.cms, s.total, s.tg)
        return dict(head=ask(s.row, 2, s.x if s.row["ramp"] else s.sid), cms=s.cms, total=s.total) | (dict(S=bitset(s.S)) if s.row["ramp"] else {})

    @step("replies")
    def revealed(s, replies):
        s.seeds = b"".join(m["sd"] for m in s.heard(replies, 2, s.sid, b"", dict(sd=48)))
        s.blame("base", [j for j, sd, cm in zip(s.S, cut(s.seeds, 48), cut(s.cms, 64)) if H("commit", s.g["gid"], le(j), sd) != cm])
        return dict(head=ask(s.row, 3, s.sid), seeds=s.seeds)

    def picked(s, k): return pick(s.record, s.S, s.mu, s.total, cut(s.seeds, 48), k)

    @step("replies")
    def flagged(s, replies):
        s.bits = [unpack(m["bits"], 1) for m in s.heard(replies, 3, s.sid, b"", dict(bits=1))]
        s.blame("base", [j for j, b in zip(s.S, s.bits) if b[K:].any()])
        s.all = [k for k in range(K) if all(b[k] for b in s.bits) and s.picked(k)]
        return dict(head=ask(s.row, 4, s.sid), ks=s.all[:2])

    @step("replies", "ks")
    def responded(s, replies, ks):
        zs = [unpack(m["z"], 23).reshape(-1, 1280) for m in s.heard(replies, 4, s.sid, b"".join(map(le, ks)), dict(z=3680 * len(ks)))]
        s.blame("base", [j for j, z in zip(s.S, zs) if z.max() >= Q])
        for u, k in enumerate(ks):
            shift, w1, ct, c = s.picked(k)
            if sig := _steer.combine(ps, s.g["a"], s.g["t1"], w1, ct, c, sum(z[u] for z in zs) + shift):
                return sig
