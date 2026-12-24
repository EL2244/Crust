"""Signing under Table A of proofs/resets-lift-ramp.md: a signer whose steps take messages, and an honest coordinator."""
import copy
import hashlib
import importlib
import sys
from itertools import combinations
from pathlib import Path

import numpy as np

from _inputs_kit import Party, Refused, rising, step, xor

sys.path.append(str(Path(__file__).absolute().parent.parent / "security"))
ml = importlib.import_module("_mldsa65")
Q, T, N, K, BITS, V, PASS = ml.Q, 5, 7, 4, 10, 12e6, 0.9
HOLD, GRID = list(combinations(range(N), N - T + 1)), pow(1024, -1, Q)
PIECE = (49.6 * 2**20 / len(HOLD), 1.96 * 2**20 / len(HOLD))
S, CHEAT, HIT, GOOD, MSG = (0, 1, 2, 3, 6), 0, (1, 2, 3), 6, b"approved"


def flat(x):
    if isinstance(x, (list, tuple)):
        return b"[" + b"".join(map(flat, x)) + b"]"
    x = x if isinstance(x, bytes) else x.astype(np.int64).tobytes() if isinstance(x, np.ndarray) else repr(x).encode()
    return len(x).to_bytes(4, "little") + x


def H(label, parts, size=64): return hashlib.shake_256(label.encode() + b"/" + flat(parts)).digest(size)
def normal(key, var): return np.rint(np.random.default_rng(list(key)).standard_normal((11, 256)) * np.sqrt(np.repeat(var, [5, 6]))[:, None]).astype(np.int64)
def uniform(key, shape, m): return np.random.default_rng(list(key)).integers(0, m, shape)
def piece(seed, salt, m): return normal(H("piece", [seed, salt, m], 32), PIECE)
def image(A, x): return (ml.apply(A, x[:5]) + x[5:]) % Q
def pair(seeds, i, j): return H("group-key", [sorted((i, j)), [seeds[m] for m, U in enumerate(HOLD) if i in U and j in U]], 32)
def own_key(seeds, i): return H("own-key", [i, [seeds[m] for m, U in enumerate(HOLD) if i in U]], 32)
def offer_values(gid, i, kii, name, b): return H("offer", [gid, i, kii, name, b], 112)
def gate(k, ssid, j, i): return H("gate", [k, ssid, j, i], 32)
def cover(ssid, l, j, g): return H("cover", [ssid, l, j, g], 48)
def pad(gid, j, sd, k): return uniform(H("commit-pad", [gid, j, sd, k], 32), (6, 256), 1 << BITS)
def mask(key, lb, k): return uniform(H("mask", [key, lb, k], 32), (5, 256), Q)
def session(gid, mu, S_, cms, total, hds): return H("bound-session", [gid, mu, S_, cms, total, hds])
def sized(x, n): return isinstance(x, bytes) and len(x) == n
def listed(xs, count, n): return isinstance(xs, list) and len(xs) == count and all(sized(x, n) for x in xs)


def fold(xs, size=32):
    out = bytes(size)
    for x in xs:
        out = xor(out, x)
    return out


class Once:
    """Winternitz chains of 32 bytes with w = 16, on a digest of 48 bytes with its checksum. A key is 99 starts and a tweak, here called name, and a signature ends with it.
    Two plays cut the digest or the chain values short, so that a search ends."""

    def __init__(o, p):
        o.gid, o.in_digest, o.in_chains = p.rec["gid"], p.keeps("tweak in the digest"), p.keeps("tweak in the chains")
        o.apart = p.keeps("starts apart from the tweak")
        o.size, o.bits = getattr(p.net, "digest_bytes", 48), getattr(p.net, "chain_bits", 256)

    def digest(o, i, hd, name, ssid): return H("once", [o.gid, i, hd, name if o.in_digest else b"", ssid], o.size)

    def digits(o, i, hd, name, ssid):
        x = o.digest(i, hd, name, ssid)
        d = [y for b in (x if o.size == 48 else H("longer", [x], 48)) for y in (b >> 4, b & 15)]
        c = sum(15 - y for y in d)
        return d + [c >> 8, c >> 4 & 15, c & 15]

    def chain(o, i, name, n, x, a, b):
        for at in range(a, b):
            x = hashlib.shake_256(b"chain/" + o.gid + bytes([i, n, at]) + (name if o.in_chains else b"") + x).digest(32)
            x = x if o.bits == 256 else (int.from_bytes(x, "little") % (1 << o.bits)).to_bytes(32, "little")
        return x

    def key(o, i, v): return [H("once-key", [o.gid, i, v, n], 32) for n in range(100)] if o.apart else o.grown(H("once-key", [o.gid, i, v, 99], 32))
    def grown(o, name): return [H("start", [name, n], 32) for n in range(99)] + [name]
    def handle(o, i, key): return H("handle", [o.gid, i, key[99], [o.chain(i, key[99], n, x, 0, 15) for n, x in enumerate(key[:99])]], 48)
    def sign(o, i, hd, key, ssid): return [o.chain(i, key[99], n, x, 0, d) for n, (x, d) in enumerate(zip(key, o.digits(i, hd, key[99], ssid)))] + [key[99]]
    def holds(o, i, hd, ssid, sig): return H("handle", [o.gid, i, sig[-1], [o.chain(i, sig[-1], n, x, d, 15) for n, (x, d) in enumerate(zip(sig[:-1], o.digits(i, hd, sig[-1], ssid)))]], 48) == hd


def record(rho, t, phi, salt, origin, digests, form):
    t1 = ml.power2round(t)[0]
    return dict(rho=rho, t=t, t1=t1, phi=phi, salt=salt, origin=origin, digests=digests, form=form, pk=rho + ml.pack(t1, 10), gid=H("group", [form, rho, t, phi, salt, origin, digests]))


def share(rec, seeds, i, S_):
    return sum(piece(s, rec["salt"], m)[:5] % Q * pow(len(set(HOLD[m]) & set(S_)), -1, Q) % Q for m, s in seeds.items() if i in HOLD[m]) % Q * GRID % Q


def picks(gid, S_, mu, ssid, sds, total):
    out = []
    for k in range(K):
        x = (total[k] - sum(pad(gid, j, sd, k) for j, sd in zip(S_, sds))) % (1 << BITS)
        w1 = ml.high(((2 * x + T) * Q >> (BITS + 1)) % Q)
        out.append((w1,) + ml.challenge(mu, w1))
    return H("label", [ssid, [p[1] for p in out]]), out


class Host(Party):
    """What signers and runs share: a source, a copy, and what a fall shows."""

    def __init__(s, net, i, rule):
        super().__init__(net, i)
        s.i, s.supply, s.left, s.disk = i, [], [], []
        s.source = None if s.keeps(rule) else net.rng.bytes(32)  # without the rule: a generator in memory that erases its old state at each draw

    def draw(s, size):
        if s.supply or not s.source:
            return s.supply.pop(0) if s.supply else s.net.rng.bytes(size)
        out, s.source = H("out", [s.source], size), H("next", [s.source], 32)
        return out

    def clone(s):
        c = copy.copy(s)
        c.__dict__ = {k: v if k in ("net", "rec", "A", "desc") else copy.deepcopy(v) for k, v in s.__dict__.items()}
        return c

    def fall(s):
        """All byte strings and all lists of 100 strings in memory and on the disk."""
        strings, keys, todo = set(), [], [v for k, v in s.__dict__.items() if k not in ("net", "A")]
        while todo:
            x = todo.pop()
            if isinstance(x, bytes):
                strings.add(x)
            elif isinstance(x, dict):
                todo += list(x.values())
            elif isinstance(x, (list, tuple)):
                keys += [x] if listed(x, 100, 32) else []
                todo += list(x)
        return strings, keys


def base(ok):
    if not ok:
        raise Refused("base")


class Signer(Host):
    def __init__(s, net, rec, i, seeds):
        super().__init__(net, i, "source of a signer")
        s.rec, s.seeds, s.A, s.offers, s.states, s.approvals, s.names = rec, seeds, ml.expand_a(rec["rho"]), {}, {}, [], set()

    def tag(s, hd, l, j):
        """The tag from l toward j."""
        return H("handle-tag", [pair(s.seeds, l, j), s.rec["gid"] if s.keeps("gid in a tag") else b"", hd if s.keeps("handle in a tag") else b"",
                                [l, j] if s.keeps("ends in a tag") else sorted((l, j))], 32)

    def wipe(s, st, act):
        if s.keeps(act):
            for rule, field in (("wipe v", "v"), ("wipe chains", "key")):
                if s.keeps(rule):
                    st.pop(field, None)

    def use(s, table, at, act, work):
        """Takes an offer or a state out for one step. A refusal uses it up, and what is not wiped stays in memory."""
        st = table.pop(at)
        try:
            return work(st)
        except Refused:
            s.wipe(st, act)
            s.left.append(st)
            raise

    def tick(s):
        for table in (s.offers, s.states):
            for at in list(table):
                st = table.pop(at)
                s.wipe(st, "wipe at the timer")
                s.left.append(st)

    @step("gid", "name", "form?", "fresh?")
    def offer(s, gid, name, form=None, fresh=None):
        base(gid == s.rec["gid"][:16] and sized(name, 16) and name not in s.names)
        s.names.add(name)
        form = s.rec["form"] if s.keeps("form of the key") or form is None else form
        b = s.draw(48) if s.keeps("own bytes") or fresh is None else fresh
        out = offer_values(s.rec["gid"], s.i, own_key(s.seeds, s.i), name, b)
        st = dict(form=form, v=out[:64], hd=out[64:])
        if form == "bound":
            s.offers[name] = st
            return dict(hd=st["hd"], tags={})
        st["key"] = Once(s).key(s.i, st["v"])
        st["hd"] = Once(s).handle(s.i, st["key"])
        if not s.keeps("erase bytes"):
            s.left.append(b)
        if not s.keeps("memory only"):
            s.disk.append(dict(st))
        s.offers[name] = st
        return dict(hd=st["hd"], tags={l: s.tag(st["hd"], s.i, l) for l in range(N) if l != s.i})

    @step("name", "signers", "hds", "tags", "taggers?")
    def commit(s, name, signers, hds, tags, taggers=None):
        base(name in s.offers and s.i in signers and len(hds) == len(signers) and hds[signers.index(s.i)] == s.offers[name]["hd"])
        kept = None if s.keeps("one Commit") else copy.deepcopy(s.offers[name])

        def work(st):
            base(len(signers) == T and rising(signers) and set(signers) <= set(range(N)) and listed(hds, T, 48) and sized(tags, 32))
            if st["form"] != "bound":
                who = signers if s.keeps("tags of all") or taggers is None else taggers
                s.need(tags=lambda: tags == fold(s.tag(hd, l, s.i) for l, hd in zip(signers, hds) if l != s.i and l in who))
            gid = s.rec["gid"]
            tk = H("bound-token", [gid, s.i, st["v"], signers, hds, s.draw(48)])
            sd, y = H("seed", [tk], 48), [normal(H("nonce", [tk, k], 32), (32 * V, V)) for k in range(K)]
            st.update(S=signers, hds=hds, tk=tk, sd=sd, y=y, cm=H("commit", [gid, s.i, sd]), at="reveal")
            s.states[name] = st
            w = [image(s.A, x) for x in y]
            return dict(cm=st["cm"], sw=np.array([((x + (x >> 10) >> (23 - BITS)) + pad(gid, s.i, sd, k)) % (1 << BITS) for k, x in enumerate(w)]))
        try:
            return s.use(s.offers, name, "wipe at a refusal", work)
        finally:
            if kept:
                s.offers[name] = kept

    @step("name", "cms", "total")
    def reveal(s, name, cms, total):
        st = s.states.get(name)
        base(st and st["at"] == "reveal" and len(cms) == T and cms[st["S"].index(s.i)] == st["cm"] and s.approvals)

        def work(st):
            base(listed(cms, T, 64) and total.shape == (K, 6, 256) and total.min() >= 0 and total.max() < 1 << BITS)
            gid, mu = s.rec["gid"], ml.message_hash(s.rec["pk"], s.approvals.pop())
            ssid, others = session(gid, mu, st["S"], cms, total, st["hds"]), [l for l in st["S"] if l != s.i]
            sig = None if st["form"] == "bound" else Once(s).sign(s.i, st["hd"], st["key"], ssid)
            s.wipe(st, "wipe at Reveal")
            st.update(cms=cms, total=total, mu=mu, ssid=ssid, at="flag")
            s.states[name] = st
            return dict(sd=xor(st["sd"], fold((cover(ssid, l, s.i, gate(pair(s.seeds, l, s.i), ssid, l, s.i)) for l in others), 48)),
                        gates={l: gate(pair(s.seeds, s.i, l), ssid, s.i, l) for l in others}, sig=sig)
        return s.use(s.states, name, "wipe at a refusal", work)

    @step("name", "sds", "gates", "sigs", "ssid?", "hds?", "signed?")
    def flag(s, name, sds, gates, sigs, ssid=None, hds=None, signed=None):
        base(name in s.states and s.states[name]["at"] == "flag")
        st, gid = s.states.pop(name), s.rec["gid"]
        base(listed(sds, T, 48) and sized(gates, 32))
        s.need(gates=lambda: gates == fold(gate(pair(s.seeds, l, s.i), st["ssid"], l, s.i) for l in st["S"] if l != s.i))
        if st["form"] != "bound":
            ssid = st["ssid"] if s.keeps("own ssid") or ssid is None else ssid
            hds = st["hds"] if s.keeps("kept handles") or hds is None else hds
            who = [l for l in st["S"] if l != s.i and (s.keeps("signatures of all") or signed is None or l in signed)]
            base(isinstance(sigs, dict) and set(sigs) == set(st["S"]) - {s.i})
            s.need(length_of_a_signature=lambda: all(listed(x, 100, 32) for x in sigs.values()),
                   signatures=lambda: all(Once(s).holds(l, hds[st["S"].index(l)], ssid, sigs[l]) for l in who))
        base(all(H("commit", [gid, j, sd]) == cm for j, sd, cm in zip(st["S"], sds, st["cms"])))
        st["lb"], st["picks"] = picks(gid, st["S"], st["mu"], st["ssid"], sds, st["total"])
        st.update(bits=[int.from_bytes(H("coin", [st["tk"], st["lb"], k], 8), "little") < PASS * 2**64 for k in range(K)], at="respond")
        s.states[name] = st
        return dict(bits=st["bits"])

    @step("name", "ks")
    def respond(s, name, ks):
        base(name in s.states and s.states[name]["at"] == "respond")
        st = s.states.pop(name)
        base(1 <= len(ks) <= 2 and rising(ks) and set(ks) <= set(range(K)) and all(st["bits"][k] for k in ks))
        x = share(s.rec, s.seeds, s.i, st["S"])
        return {k: (st["y"][k][:5] + ml.mul(st["picks"][k][2], x) + sum((1 if l > s.i else -1) * mask(pair(s.seeds, s.i, l), st["lb"], k) for l in st["S"] if l != s.i)) % Q for k in ks}


def uncover(ssid, S_, out):
    return [xor(out[j]["sd"], fold((cover(ssid, l, j, out[l]["gates"][j]) for l in S_ if l != j), 48)) for j in S_]


def to_flag(S_, out, sds, j): return dict(sds=sds, gates=fold(out[l]["gates"][j] for l in S_ if l != j), sigs={l: out[l]["sig"] for l in S_ if l != j})


def sign(rec, procs, msg, name):
    """An honest coordinator runs one session. It gives a signature or None."""
    S_, gid, mu = sorted(procs), rec["gid"], ml.message_hash(rec["pk"], msg)
    off = {j: p.offer(gid=gid[:16], name=name) for j, p in procs.items()}
    hds = [off[j]["hd"] for j in S_]
    com = {j: p.commit(name=name, signers=S_, hds=hds, tags=fold(off[l]["tags"].get(j, bytes(32)) for l in S_ if l != j)) for j, p in procs.items()}
    cms, total = [com[j]["cm"] for j in S_], sum(com[j]["sw"] for j in S_) % (1 << BITS)
    for p in procs.values():
        p.approvals.append(msg)
    out = {j: p.reveal(name=name, cms=cms, total=total) for j, p in procs.items()}
    ssid = session(gid, mu, S_, cms, total, hds)
    sds = uncover(ssid, S_, out)
    bits = {j: p.flag(name=name, **to_flag(S_, out, sds, j))["bits"] for j, p in procs.items()}
    ks, pk = [k for k in range(K) if all(b[k] for b in bits.values())][:2], picks(gid, S_, mu, ssid, sds, total)[1]
    z = {j: p.respond(name=name, ks=ks) for j, p in procs.items()} if ks else {}
    for k in ks:
        w1, ct, c = pk[k]
        sig = ml.finish(ml.expand_a(rec["rho"]), rec["t1"], w1, ct, c, ml.centre(sum(z[j][k] for j in S_) - ml.mul(c, rec["phi"][:5] * GRID % Q)))
        if sig and ml.verify(rec["pk"], msg, sig):
            return sig
