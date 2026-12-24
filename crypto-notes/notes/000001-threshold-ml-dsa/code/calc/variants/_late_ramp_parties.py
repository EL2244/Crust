"""The roles of Rime on a ramp with veils, tags on bits, a clock and erasure, at 5 of 7 and full size, as parties that take messages (proofs/rime-wider-adaptive.md, Tables 3 to 6).

Key generation runs its first two rounds on an ideal KEM under lasting keys, and an ideal box stands for the other rounds. Pieces are integers, a rest is the whole share,
links are ideal tags, SHAKE256 serves for H, and Sample gives rounded normals. Each new or changed test has a name, which a play can drop.
Tests of the bases that do not change refuse under the name "base".
"""
from itertools import combinations
from math import ceil, sqrt
import numpy as np
from _inputs_kit import Net, Party, Refused, flow, rising, step, xor
from _masked_parties import (BITS, H, Q, V0, ZETAS, _mldsa, _steer, accept, bitset, cache, cell, centred, cut, image, le, members, opened, pack, passes, ps, sample,
                             times, unpack, wide)
T, N, K, DELAY = 5, 7, 4, 100
ALL, NB, PV = range(1, N + 1), (K + 7) // 8, sum(2**(31 + 28 * u) for u in range(4))
SETS = list(combinations(ALL, N - T + 1))


def row(first, f, scale=1.0):
    V = 460_000_000 // T
    return dict(name=bytes([first, T, N, 0, 1]), bound=first > 128, f=f, V=V, D=6, hid=ceil(sqrt(T * V + T * 4**(23 - BITS) / 12)), var=(3.0 * scale, 0.14 * scale))


PLAIN, BOUND, LONE = row(1, 2), row(129, 2), row(2, 4)      # LONE leaves one honest signer, and no theorem covers it
NEAR = row(1, 2, 1.3)      # a row whose rests lie near the bound of the key check
PRINTED = [(PLAIN, 0), (PLAIN, 1), (PLAIN, 2), (NEAR, 2), (BOUND, 1), (BOUND, 3)]      # the version 0 is the form of the specification, and (BOUND, 1) erases nothing
BUILD = PRINTED + [(LONE, 2)]


def piece(r, seed, salt, m): return sample(*r["var"], H("piece", seed, salt, le(m, 8), n=32))
def share(r, pieces, S): return sum(p * (r["D"] // len(set(U) & set(S))) for U, p in pieces.items())
def head(at, j, x): return le(at, 1) + le(j) + x
def sign_of(i, j): return 1 if j > i else -1
@cache
def checked(x, V, keep): return passes(np.frombuffer(x, np.int64), dict(V=V, D=6), keep)
@cache
def pad(gid, j, sd, tag, k): return unpack(H("commit-pad", gid, le(j), sd, tag, le(k), n=192 * BITS), BITS)


@cache
def group(record):
    pk = record[69:69 + 1952]
    a, t0 = _mldsa.expand_a(ps, pk[:32]), 4096 - unpack(record[2021:2021 + 2496], 13)
    return dict(gid=H("group", record), pk=pk, a=a, t1=unpack(pk[32:], 10), key=_steer.Key(ps, a, t0, PLAIN["hid"]), salt=record[4517:4581], did=record[4581:])


@cache
def steer(record, mu, w): return _steer.steer(group(record)["key"], mu, np.frombuffer(w, np.int64))


class World(Net):
    """A net with a clock, and with what judges a play: each honest state, the picks under each ssid and a log of reveals, answers and falls."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.now, n.skew, n.states, n.picks, n.log, n.fallen = 0, 0, {}, {}, [], {}


class Role(Party):
    def forms(s, rule):
        """True if a value is formed as the text says. Cheaters follow the same form, so that their values fit."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def base(s, ok):
        if not (ok or s.corrupt):
            raise Refused("base")

    def digest(s, r, v):
        v = v if s.forms("version in the digest") else min(v, 1)
        return H("row", r["name"], *(le(x, 8) for x in (r["f"], r["V"], r["hid"], K, round(1000 * r["var"][0]))), le(v, 8) if v else b"")

    def form(s, x):
        """Row and version that the first 69 bytes of a description or record pick."""
        got = [rv for rv in BUILD if rv[0]["name"] + s.digest(*rv) == x[:69]]
        s.base(got)
        s.need(printed_row=got[0] in PRINTED)
        return got[0]

    def tag(s, gid, S, hds): return H("image", gid, bitset(S), hds)
    def cm(s, gid, j, sd, tag): return H("commit", gid, le(j), sd, tag if s.forms("cm reads the tag") else b"")
    def pad(s, gid, j, sd, tag, k): return pad(gid, j, sd, tag if s.forms("pad reads the tag") else b"", k)
    def veils(s, keys, i, S, tag, k): return sum(sign_of(i, j) * wide("veil", keys[j], tag + le(k), 1536) for j in S if j != i)
    def masks(s, keys, i, S, lb, k): return sum(sign_of(i, j) * wide("mask", keys[j], lb + le(k), 1280) for j in S if j != i)
    def ssid(s, r, gid, mu, S, cms, total, tag, hds): return H("bound-session", gid, mu, bitset(S), cms, total, hds) if r["bound"] else H("session", gid, mu, bitset(S), cms, total, tag)
    def gate(s, key, ssid, j, l): return H("gate", key, ssid, le(j), le(l), n=32)
    def cover(s, ssid, j, l, gate): return H("cover", ssid, le(j), le(l), gate, n=48) if s.forms("covers") else bytes(48)
    def label(s, ssid, picks): return H("label", ssid, *(b"\1" + p[2] if p else bytes(49) for p in picks))

    def value(s, key, lb, tag, j, i, bits):
        return H("bits", key, lb if s.forms("value reads lb") else tag, le(j) if s.forms("value names the sender") else b"", le(i) if s.forms("value names the receiver") else b"",
                 bits if s.forms("value reads the bits") else b"", n=32)

    def cells(s, gid, S, total, seeds, tag, k): return unpack(total[192 * BITS * k:192 * BITS * (k + 1)], BITS) - sum(s.pad(gid, j, sd, tag, k) for j, sd in zip(S, seeds))
    def picks(s, record, S, mu, total, seeds, tag): return [steer(record, mu, opened(s.cells(group(record)["gid"], S, total, seeds, tag, k), len(S)).tobytes()) for k in range(K)]
    def nonce(s, r, tk, k): return sample(32 * r["V"], r["V"], H("nonce", tk, le(k), n=32))

    def bits(s, r, st, picks, lb, x):
        pd, coins = sample(2**31, 1, H("score-pad", st["tk"], lb, le(0), n=32)), cut(H("coin", st["tk"], lb, n=8 * K), 8)
        return [int(p is not None and accept(r, st["y"][k], times(p[3], x), sum(int(pd[4 * k + u]) << 14 * u for u in range(4)), PV, int.from_bytes(coins[k], "little"))) for k, p in enumerate(picks)]

    def answer(s, r, keys, i, S, lb, k, c, y1, x): return (y1 + times(c, x[:1280]) % Q * pow(r["D"], -1, Q) + s.masks(keys, i, S, lb, k)) % Q
    def pair_key(s, did, view, i, j, lo, hi): return H("pair", did, view, le(min(i, j)), le(max(i, j)), lo, hi, n=32)


def enrol(net, seed):
    dk = H("sub-seed", seed, n=32)
    net.sks[flow(32, "kem", dk)] = dk
    return dk, flow(32, "kem", dk)


class Member(Role):
    """One run of key generation, up to the seeds of the pieces."""

    def __init__(s, net, i, seed): super().__init__(net, i); s.i, s.seed, s.dk = i, seed, enrol(net, seed)[0]

    @step("desc")
    def one(s, desc):
        s.row, s.version = s.form(desc)
        s.eks = dict(zip(ALL, cut(desc[69:], 32)))
        s.base(len(desc) == 69 + 32 * N and s.eks[s.i] == flow(32, "kem", s.dk) and len(set(s.eks.values())) == N)
        s.desc, s.did = desc, H("description-for-pads", desc)
        run = H("run", s.seed, s.did, s.fresh())
        s.held = {m: H("draw", run, b"seed", le(m, 8), n=32) for m, U in enumerate(SETS) if U[0] == s.i}
        s.enc = {j: s.net.encaps(s.eks[j], H("draw", run, b"kem-coins", le(j, 8), n=32)) for j in ALL if j != s.i}
        return dict(cts={j: ct for j, (ct, _) in s.enc.items()})

    @step("entries")
    def two(s, entries):
        view, got = flow(64, "view", s.did, entries), {j: s.net.decaps(s.dk, entries[j]["cts"][s.i]) for j in s.enc}
        s.r = {j: s.pair_key(s.did, view, s.i, j, *((s.enc[j][1], got[j]) if s.i < j else (got[j], s.enc[j][1]))) for j in s.enc}
        return dict(sealed={(m, l): xor(sd, H("seal", s.r[l], le(m, 8), n=32)) for m, sd in s.held.items() for l in SETS[m][1:]})

    @step("entries")
    def three(s, entries):
        s.held |= {m: xor(entries[U[0]]["sealed"][m, s.i], H("seal", s.r[U[0]], le(m, 8), n=32)) for m, U in enumerate(SETS) if s.i in U[1:]}
        return True


def rest_of_keygen(net, desc, r, seeds):
    """The ideal box: salt, rho, the key and its record."""
    salt, rho = net.rng.bytes(64), net.rng.bytes(32)
    t1, t0 = _mldsa.power2round(image(_mldsa.expand_a(ps, rho), sum(piece(r, seeds[m], salt, m) for m in range(len(SETS)))))
    return desc[:69] + _mldsa.pk_encode(rho, t1) + pack(4096 - t0, 13) + salt + H("description-for-pads", desc)


def keys_of(i, held):
    common = lambda G: b"".join(held[m] for m, U in enumerate(SETS) if set(G) <= set(U))
    return {j: H("group-key", bitset({i, j}), common({i, j}), n=32) if j != i else H("own-key", le(i), common({i}), n=32) for j in ALL}


class Signer(Role):
    """One process. Its memory holds handles, states, stored replies, the state of its source and what it did not erase. Its history holds all tokens."""

    def __init__(s, net, run, store=False):
        super().__init__(net, run.i)
        s.i, s.run, s.store, s.words, s.g, s.limit, s.asked = run.i, run, store, {}, None, None, set()
        s.handles, s.states, s.sent, s.spent, s.junk, s.history, s.asleep, s.root, s.count = {}, {}, {}, set(), [], {}, 0, net.rng.bytes(32), 0

    def draw48(s):
        if s.keeps("source forgets") or s.corrupt:
            return s.fresh(48)
        s.count += 1
        return H("counter", s.root, le(s.count, 8), n=48)

    def clock(s): return s.net.now - (0 if s.keeps("clock counts asleep") else s.asleep) - (0 if s.keeps("clock is its own") else s.net.skew)
    def link(s, via): return via if s.keeps("link of a handle") else None
    def filed(s, via): return via if s.keeps("link of a state") else None
    def erases(s, rule): return s.version == 3 and s.keeps(rule)

    @step("record")
    def load(s, record):
        r, g = s.run.row, group(record)
        s.base(record[:69] == s.run.desc[:69] and g["did"] == s.run.did)
        s.pieces = {SETS[m]: piece(r, sd, g["salt"], m) for m, sd in s.run.held.items()}
        keep = V0 if s.keeps("whole reserve") else -(-V0 // (T - r["f"]))
        s.base(all(checked(share(r, s.pieces, S).tobytes(), r["V"], keep) for S in combinations(ALL, T) if s.i in S))
        s.g, s.row, s.version, s.record, s.keys = g, r, s.run.version, record, keys_of(s.i, s.run.held)
        return True

    @step("via", "name")
    def offer(s, via, name):
        s.base(s.g and len(name) == 32 and name[:16] == s.g["gid"][:16] and s.version)
        if s.row["bound"] and (via, name) in s.asked:
            raise Refused("base")
        fresh, v = s.draw48(), None
        s.asked.add((via, name))
        if s.row["bound"]:
            x = H("offer", s.g["gid"], le(s.i), s.keys[s.i], name[16:], fresh, n=112)
            v, hd = x[:64], x[64:]
        else:
            hd = H("handle", s.g["gid"], le(s.i), fresh)
        s.handles[hd] = dict(via=s.link(via), nm=name[16:], v=v)
        s.junk += [("offered", hd, fresh)] * (not s.erases("erase the bytes of Offer"))
        return dict(head=head(0, s.i, name[16:]), hd=hd)

    @step("via", "head", "S", "hds")
    def commit(s, via, head, S, hds):
        s.base(s.g and s.version)
        size, M = 48 if s.row["bound"] else 64, members(S)
        own = hds[size * M.index(s.i):size * M.index(s.i) + size] if s.i in M else None
        filed = (s.link(via), head + S + hds if s.keeps("same request") else own)
        if filed in s.sent:
            return s.sent[filed]
        mine = [hd for hd, o in s.handles.items() if o["via"] == s.link(via) and head == le(1, 1) + le(0) + o["nm"] and (hd == own or not s.keeps("handle at its place"))]
        if not mine:
            raise Refused("handle once" if own in s.spent else "handle at its place")
        o = s.handles[mine[-1]]
        if s.keeps("handle once"):
            s.handles.pop(mine[-1]), s.spent.add(mine[-1])      # spent only names the refusal
        s.base(len(S) == 8 and len(M) == T and max(M) <= N and len(hds) == size * T)
        out = s.draw(via, o["nm"], M, s.tag(s.g["gid"], M, hds), hds, o["v"])
        if s.store:
            s.sent[filed] = out
        return out

    @step("via", "name")
    def plain(s, via, name):
        """The Commit of the specification."""
        s.base(s.g and len(name) == 32 and name[:16] == s.g["gid"][:16])
        s.need(no_Commit_of_the_base=s.version == 0)
        return s.draw(via, name[16:], None, b"", b"", None)

    def draw(s, via, nm, M, tag, hds, v):
        gid, fresh = s.g["gid"], s.draw48()
        tk = H("bound-token", gid, le(s.i), v, bitset(M), hds, fresh) if v else H("token", gid, le(s.i), s.keys[s.i], fresh)
        s.junk += [("v", hds, v)] * (not s.erases("erase v")) + [("fresh", hds, fresh)] * (not s.erases("erase the bytes of Commit"))
        sd, y = H("seed", tk, n=48), [s.nonce(s.row, tk, k) for k in range(K)]
        cm, w = s.cm(gid, s.i, sd, tag), [image(s.g["a"], v) for v in y]
        d = [(w[k] + (s.veils(s.keys, s.i, M, tag, k) if M else 0)) % Q for k in range(K)]
        s.states[1, s.filed(via), cm] = dict(tk=tk, sd=sd, cm=cm, y=y, w=w, S=M, tag=tag, hds=hds, nm=nm)
        s.history[cm] = tk
        s.corrupt or s.net.states.update({cm: dict(i=s.i, tk=tk, y=y, w=w, tag=tag, S=M, pieces=s.pieces, ssid=None, cm=cm, hds=hds)})
        return dict(head=head(1, s.i, nm), cm=cm, sw=b"".join(pack(cell(d[k]) + s.pad(gid, s.i, sd, tag, k), BITS) for k in range(K)))

    def take(s, stage, via, fits):
        """Picks a state of this link and uses it up. A request that picks none changes nothing."""
        mine = [k for k, st in s.states.items() if k[:2] == (stage, s.filed(via)) and fits(st)]
        if not mine:
            raise Refused("base")
        return s.states.pop(mine[-1])

    def end(s, st):
        """A state that is used up by a refusal, or dropped by the host."""
        if not s.erases("erase at a drop"):
            s.junk.append(("state", st["cm"], st))

    def guarded(s, st, tests):
        try:
            tests()
        except Refused:
            s.end(st)
            raise

    def drop(s, cm): [s.end(s.states.pop(k)) for k in list(s.states) if k[2] == cm]
    def acked(s, cm): [st.update(t0=s.clock()) for k, st in s.states.items() if k[2] == cm and st["t0"] is None]      # the transport reports that sd has left

    @step("via", "head", "cms", "total", "S?", "msg?")
    def reveal(s, via, head, cms, total, S=None, msg=None):
        s.base(s.g and (S is None) == s.row["bound"])
        g, of = s.g, lambda st: st["S"] if S is None else members(S)
        st = s.take(1, via, lambda st: head == le(2, 1) + le(0) + st["nm"] and s.i in of(st) and len(cms) >= 64 * T and cut(cms, 64)[of(st).index(s.i):][:1] == [st["cm"]])
        M, word = of(st), msg if s.corrupt else s.words.get(g["gid"])
        s.guarded(st, lambda: (s.base(len(S or bytes(8)) == 8 and len(M) == T and max(M) <= N and len(cms) == 64 * T and len(total) == 192 * BITS * K and word is not None), s.need(kept_set=st["S"] in (None, M))))
        mu = _mldsa.message_hash(g["pk"], b"", word)
        ssid = s.ssid(s.row, g["gid"], mu, M, cms, total, st["tag"], st["hds"])
        t0 = s.clock() if s.keeps("clock before sd") else None
        s.states[2, s.filed(via), st["cm"]] = st | dict(mu=mu, ssid=ssid, cms=cms, total=total, M=M, t0=t0)
        if not s.corrupt:
            s.net.states[st["cm"]]["ssid"] = ssid
            s.net.log.append(("reveal", s.i, st["cm"]))
        out = dict(head=le(2, 1) + le(s.i) + ssid, sd=st["sd"])
        if s.row["bound"]:
            for j in M:
                out["sd"] = xor(out["sd"], s.cover(ssid, j, s.i, s.gate(s.keys[j], ssid, j, s.i))) if j != s.i else out["sd"]
            out["gates"] = b"".join(s.gate(s.keys[l], ssid, s.i, l) for l in M if l != s.i)
        return out

    @step("via", "head", "seeds", "gates?")
    def flag(s, via, head, seeds, gates=None):
        s.base(s.g and (gates is not None) == s.row["bound"])
        st = s.take(2, via, lambda st: head == le(3, 1) + le(0) + st["ssid"])
        sds, M, want = cut(seeds, 48), st["M"], bytes(32)
        for j in M if s.row["bound"] else ():
            want = xor(want, s.gate(s.keys[j], st["ssid"], j, s.i)) if j != s.i else want
        s.guarded(st, lambda: (s.base(len(seeds) == 48 * T), s.need(test_of_gates=gates is None or gates == want,
                                                                    seeds=all(s.cm(s.g["gid"], j, sd, st["tag"]) == cm for j, sd, cm in zip(M, sds, cut(st["cms"], 64))))))
        picks = s.picks(s.record, M, st["mu"], st["total"], sds, st["tag"])
        lb, x = s.label(st["ssid"], picks), share(s.row, s.pieces, M)
        bits = [int(p is not None) for p in picks] if s.corrupt else s.bits(s.row, st, picks, lb, x)
        s.corrupt or s.net.picks.update({st["ssid"]: (picks, lb, M)})
        st = st | dict(lb=lb, picks=picks, bits=bits, x=x, t0=st["t0"] if s.keeps("clock runs on") else s.clock(), t1=s.clock())
        if s.erases("erase tk"):
            st["tk"] = None
        if s.erases("erase refused nonces"):
            whole = s.keeps("erase both parts")
            st |= dict(y=[y if b else None for y, b in zip(st["y"], bits)], w=[w if b or not whole else None for w, b in zip(st["w"], bits)], y2=None if whole else [y[1280:] for y in st["y"]])
        s.states[3, s.filed(via), st["cm"]] = st
        out = dict(head=le(3, 1) + le(s.i) + st["ssid"], bits=pack(bits, 1))
        if s.version == 2:
            out["values"] = b"".join(s.value(s.keys[j], lb, st["tag"], s.i, j, out["bits"]) for j in M if j != s.i)
        return out

    @step("via", "head", "ks", "tags?")
    def respond(s, via, head, ks, tags=None):
        st = s.take(3, via, lambda st: head == le(4, 1) + le(0) + st["ssid"])
        others, pairs = [j for j in st["M"] if j != s.i], [(x[:NB], x[NB:]) for x in cut(tags or b"", NB + 32)]
        now = s.clock() if s.keeps("clock at arrival") else st["t1"]

        def tests():
            s.base(1 <= len(ks) <= 2 and rising(ks) and 0 <= ks[0] and ks[-1] < K and (s.version == 2 or tags is None))
            s.need(test_of_the_clock=not s.limit or st["t0"] is None or now - st["t0"] < s.limit, own_bit=all(st["bits"][k] for k in ks), form_of_Respond=s.version != 2 or tags is not None)
            if tags is not None:
                s.need(all_values=len(tags) == (T - 1) * (NB + 32))
                good = all(v == s.value(s.keys[j], st["lb"], st["tag"], j, s.i, b) for j, (b, v) in zip(others, pairs))
                if not good and not s.keeps("a failed value uses up"):
                    s.states[3, s.filed(via), st["cm"]] = st
                s.need(test_of_values=good, bits_set=all(unpack(b, 1)[k] for b, _ in pairs for k in (ks if s.keeps("each attempt") else ks[:1])))
        s.guarded(st, tests)
        s.corrupt or s.net.log.extend(("answer", s.i, st["cm"], st["lb"], k) for k in ks)
        return dict(head=le(4, 1) + le(s.i) + st["ssid"], z=b"".join(pack(s.answer(s.row, s.keys, s.i, st["M"], st["lb"], k, st["picks"][k][3], st["y"][k][:1280], st["x"]), 23) for k in ks))


class Coordinator(Role):
    """It holds no secret. A reply comes as (place, tag of the link, message). It gives the next request for each signer, or notes whom it names."""

    def __init__(s, net, links, desc, record, corrupt=False):
        super().__init__(net, "cheat" if corrupt else "coordinator", corrupt)
        s.links, s.record, s.g, s.blamed = links, record, group(record), None
        s.row, s.version = s.form(desc)
        s.version = s.version if corrupt or s.keeps("version at the coordinator") else min(s.version, 1)

    def heard(s, replies, at, x, sizes):
        """One reply for each place: the first on its link and under its head."""
        ms = [next((m for i, t, m in replies if i == j and m and (s.corrupt or s.net.valid(s.links[j], t, "reply", m) and m.get("head") == head(at, j, x))), None) for j in s.S]
        if None in ms:
            s.blame([] if at < 4 or s.keeps("silence names nobody") else [j for j, m in zip(s.S, ms) if m is None])
            raise Refused("silence")
        s.blame([j for j, m in zip(s.S, ms) if m.keys() != sizes.keys() | {"head"} or any(len(m[f]) != n for f, n in sizes.items())])
        return dict(zip(s.S, ms))

    def blame(s, bad):
        if bad and not s.corrupt:
            s.blamed = bad[0]
            raise Refused("names")

    def each(s, q): return {j: q for j in s.S}
    def toward(s, ms, field, i): return {j: cut(m[field], 32)[[l for l in s.S if l != j].index(i)] for j, m in ms.items() if j != i}

    def start(s, S):
        s.S, s.nm, s.tg, s.hds = list(S), s.net.rng.bytes(16), b"", b""
        return s.each(dict(name=s.g["gid"][:16] + s.nm))

    @step("replies")
    def offered(s, replies):
        s.hds = b"".join(m["hd"] for m in s.heard(replies, 0, s.nm, dict(hd=48 if s.row["bound"] else 64)).values())
        s.tg = s.tag(s.g["gid"], s.S, s.hds)
        return s.each(dict(head=head(1, 0, s.nm), S=bitset(s.S), hds=s.hds))

    @step("replies", "msg")
    def committed(s, replies, msg):
        ms = s.heard(replies, 1, s.nm, dict(cm=64, sw=192 * BITS * K)).values()
        s.cms, s.total, s.mu = b"".join(m["cm"] for m in ms), pack(sum(unpack(m["sw"], BITS) for m in ms), BITS), _mldsa.message_hash(s.g["pk"], b"", msg)
        s.sid = s.ssid(s.row, s.g["gid"], s.mu, s.S, s.cms, s.total, s.tg, s.hds)
        return s.each(dict(head=head(2, 0, s.nm), cms=s.cms, total=s.total) | ({} if s.row["bound"] else dict(S=bitset(s.S))))

    @step("replies")
    def revealed(s, replies):
        ms, sums = s.heard(replies, 2, s.sid, dict(sd=48) | (dict(gates=32 * (T - 1)) if s.row["bound"] else {})), {}
        s.sds = {j: m["sd"] for j, m in ms.items()}
        for i in s.S if s.row["bound"] else ():
            sums[i] = bytes(32)
            for j, x in s.toward(ms, "gates", i).items():
                s.sds[i], sums[i] = xor(s.sds[i], s.cover(s.sid, j, i, x)), xor(sums[i], x)
        own = s.tg if s.corrupt or s.keeps("tag at the coordinator") else b""
        bad = [j for j, cm in zip(s.S, cut(s.cms, 64)) if s.cm(s.g["gid"], j, s.sds[j], own) != cm]
        s.blame([] if s.row["bound"] and s.keeps("a false gate names nobody") else bad)
        s.base(not bad)
        s.picked = s.picks(s.record, s.S, s.mu, s.total, s.sds.values(), s.tg)
        s.lb = s.label(s.sid, s.picked)
        return {i: dict(head=head(3, 0, s.sid), seeds=b"".join(s.sds.values())) | (dict(gates=sums[i]) if sums else {}) for i in s.S}

    @step("replies")
    def flagged(s, replies):
        s.ms = s.heard(replies, 3, s.sid, dict(bits=NB) | (dict(values=32 * (T - 1)) if s.version == 2 else {}))
        s.bit = {j: unpack(m["bits"], 1) for j, m in s.ms.items()}
        s.blame([j for j, b in s.bit.items() if b[K:].any()])
        s.ks = [k for k in range(K) if all(b[k] for b in s.bit.values()) and s.picked[k]][:2]
        return {i: s.ask(i, s.ks) for i in s.S} if s.ks else None

    def ask(s, i, ks):
        q = dict(head=head(4, 0, s.sid), ks=ks)
        if s.version == 2:
            got = s.toward(s.ms, "values", i if s.corrupt or s.keeps("values toward each signer") else s.S[0])
            q["tags"] = b"".join(s.ms[j]["bits"] + got.get(j, bytes(32)) for j in s.S if j != i)
        return q

    def combine(s, k, z):
        shift, w1, ct, c = s.picked[k]
        return _steer.combine(ps, s.g["a"], s.g["t1"], w1, ct, c, z + shift)

    @step("replies")
    def responded(s, replies):
        zs = {j: unpack(m["z"], 23).reshape(-1, 1280) for j, m in s.heard(replies, 4, s.sid, dict(z=3680 * len(s.ks))).items()}
        s.blame([j for j, z in zs.items() if z.max() >= Q])
        return next((sig for u, k in enumerate(s.ks) if (sig := s.combine(k, sum(z[u] for z in zs.values())))), None)
