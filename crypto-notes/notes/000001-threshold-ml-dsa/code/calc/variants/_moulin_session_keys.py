"""Parties of unaided Moulin with the two variants of proofs/resets-lift-moulin-unaided.md, section 8. The plays are in moulin_session_keys_inputs.py.

A host has a disk, a caller and processes. A process takes messages, and its memory is the dict m, so an erasure is a deletion and a copy is a copy of m.
A is the variant with named origins, and B the variant with session keys. Tests of the base protocol refuse under the name "base" and are never dropped.
"""
import copy
import hashlib

import numpy as np

from _inputs_kit import H, Net, Party, Refused, plain, rising, step, xor

q = 8380417
P = 240 * q * 2 ** 13 + 1
p0, p1, p2, p3 = 2 ** 50 - 591, 2 ** 34 - 143, 2 ** 34 - 207, 2 ** 46 - 1103
Q1, Q2, Q3, UPS, GAP, n, ATTEMPTS, LIFE = p0 * p1 * p2 * p3, p0 * p1 * p2, p1 * p2, 29 * 2 ** 54, 2 ** 40, 32, 2, 10
BL, ROWS = 6, {"seed": 3, "last": n + 3}      # values for C9; masks of the row that each call of Reveal opens in a key generation or resharing
DEALT = (P, n + BL), (q, n + 3)


def tail(*parts): return repr(plain(parts)).encode()
def prf(key, size, *parts): return hashlib.shake_256(key + tail(*parts)).digest(size)
def arr(x): return np.array([int(v) for v in x], object)
def cut(b, m, count): return arr(int.from_bytes(b[32 * t:32 * t + 32], "little") % m for t in range(count))
def vals(key, m, count, *parts): return cut(prf(key, 32 * count, *parts), m, count)
def small(key, width, *parts): return arr(np.rint(np.random.default_rng(list(prf(key, 16, *parts))).normal(0, width, n)))
def cen(x, m): return arr(v - m if v > m // 2 else v for v in x % m)
def mul(a, b): c = np.convolve(a, b); return c[:n] - np.append(c[n:], 0)
def fit(x, m, count=n): return isinstance(x, np.ndarray) and x.shape == (count,) and all(0 <= v < m for v in x)
def same(a, b): return plain(a) == plain(b)
def fmul(a, b): c = np.convolve(a, b); return arr([c[0] + 7 * c[3], c[1] + 7 * c[4], c[2]]) % P      # modulo Y^3 - 7
def unit(k): return arr(int(t == k) for t in range(3))
def weights(sid, sd): return np.array([[b - 128 for b in prf(H("weights", sid, sd), n, k)] for k in range(3)], object)
def factors(call, cw): return ([cw[:, i] % P for i in range(n)] if call == "last" else []) + [unit(k) for k in range(3)]


def mine(rank, size, count):
    """1 where the hidden slot of key coordinate l and mask i goes to this rank. Mask i lies in mask ciphertext i mod 2, its pairs have the numbers 3(i mod 2) + l, and pair k goes to rank k mod size."""
    return np.array([[int((3 * (i % 2) + l) % size == rank) for i in range(count)] for l in range(3)], object)


def low(at0, lists, T, m):
    """C9 and C11: the points at 0, 1, 2, ... have degree below T."""
    pts = [at0] + [lists[j] for j in sorted(lists)]
    for _ in range(T):
        pts = [b - a for a, b in zip(pts, pts[1:])]
    return all((x % m == 0).all() for x in pts)


def table(g, m): return np.array([[pow(g, (2 * r + 1) * c, m) for c in range(n)] for r in range(n)], object)
SLOT, NTT = table(pow(7, (P - 1) // (2 * n), P), P), table(pow(1753, 256 // n, q), q)
BACK = np.array([[pow(int(NTT[r, c]), -1, q) * pow(n, -1, q) % q for r in range(n)] for c in range(n)], object)
A, KA, V = vals(b"crs", Q1, n, "ct"), vals(b"crs", Q2, n, "ka"), vals(b"crs", Q3, n, "w")
def slots(x): return SLOT.dot(x) % P
def over(x, c): return BACK.dot(NTT.dot(x) % q * arr(pow(int(v), -1, q) for v in NTT.dot(c) % q) % q) % q


def lag(i, S, m):
    out = 1
    for j in S:
        out = out * j * pow(j - i, -1, m) % m if j != i else out
    return out


def challenge(msg, W):
    r, c = np.random.default_rng(list(H("pick", msg, W))), arr([0] * n)
    c[r.choice(n, 8, replace=False)] = [int(v) for v in r.choice([1, -1], 8)]
    return c


class Known(set):
    """The keys that the adversary knows. A key comes in as soon as all keys that it follows from are in."""

    def __init__(k): k.waiting = {}
    def update(k, xs): [k.add(x) for x in xs]

    def add(k, x):
        todo = [x]
        while todo:
            y = todo.pop()
            if y not in k:
                set.add(k, y)
                todo += [c for ps, c in k.waiting.pop(y, ()) if all(p in k for p in ps)]


class World(Net):
    """Ideal parts: a KEM whose secret key gives the seed, as in ML-KEM; products; the final check; the rows of the cover. bits cuts pair keys for a search."""

    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.bits, w.mac, w.pads, w.ups, w.rows, w.made, w.known = 256, None, {}, {}, {}, {}, Known()

    def close(w): return w.known

    def rule(w, parents, child):
        missing = [p for p in parents if p not in w.known]
        for p in missing:
            w.known.waiting.setdefault(p, []).append((tuple(parents), child))
        if not missing:
            w.known.add(child)

    def F(w, key, *label, size=32, also=()):
        out = prf(key, size, *label)
        w.rule((key, *also), out)
        return out

    def encaps(w, ek, seed):
        ct = H("ct", ek, seed)
        w.kem[ek, ct] = w.F(seed, "ss", ek)
        if ek in w.sks:
            w.rule((w.sks[ek],), seed)
        return ct, w.kem[ek, ct]

    def short(w, k): return k if w.bits == 256 else (int.from_bytes(k, "little") % 2 ** w.bits).to_bytes(32, "little")

    def true(w, sid, S, i, own, handles, sums, Ko, opened):
        """The final check: the sums are those of well-formed uploads, one for each signer, with the own one at its place, and the key step and the sums for C9 are true on them."""
        ups = [w.ups.get((sid, j, handles.get(j))) for j in S]
        if None in ups or handles[i] != own or not all((sum(u[0][t] for u in ups) % m == sums[t]).all() for t, m in enumerate((Q1, Q2, Q2))):
            return False
        near = all(abs(d) <= len(S) * 2 ** 40 for d in cen((Ko << 41) - sum(keystep(u[1], *sums[1:]) for u in ups), Q2))
        return near and (opened is None or same(opened[1], sum(u[1]["bl"] + opened[0].dot(u[1]["M"]) for u in ups) % P))

    def decode(w, sid, S, handles, j):
        """Multiply and Decode: the hidden slots that go to party j, each a key coordinate times a mask plus the values hm of all signers."""
        rows = [w.ups[sid, a, handles[a]][1]["rows"] for a in S]
        total = lambda c, t: sum(x[c][t] for x in rows) % P
        return {c: (np.outer(total(c, 0), total(c, 1)) + total(c, 2)) % P * mine(S.index(j), len(S), count) for c, count in ROWS.items()}

    def cover(w, sid, dg, S, i, a):
        """Shares of phi, of row keys and of their products, one set for each digest."""
        if (dg, a) not in w.rows:
            draw = lambda c: arr(w.rng.integers(0, P, c))
            phi, key, both = {j: draw(1) for j in S}, {j: draw(n) for j in S}, {j: draw(n) for j in S}
            both[S[0]] = (both[S[0]] + sum(phi.values()) * sum(key.values()) - sum(both.values())) % P
            w.rows[dg, a] = phi, key, both
        return tuple(x[i].copy() for x in w.rows[dg, a])

    def strip(w, msg):
        """The pad of a recorded message as far as the adversary can form it. A key that it cannot form is replaced by a guess."""
        known, (i, m, count, edges) = w.close(), w.pads[H(msg)]
        return zero(i, m, count, [(j, k if k in known else w.rng.bytes(32), parts) for j, k, parts in edges])


def zero(i, m, count, edges): return sum((vals(k, m, count, *parts) * (1 if j > i else -1) for j, k, parts in edges), arr([0] * count)) % m
def chash(com, whole=True): return H("committee", com if whole else {**com, "form": ""})


def upload(net, e, sid, i):
    """The engine's round 1 on the coin key e, which anyone can run. It gives the secrets and the fields."""
    sk, uk, rk, e0, e1, e3 = (small(e, 4.2, x) for x in ("sk", "uk", "rk", "e0", "e1", "e3"))
    nz, piece = small(e, 7.66 * P, "nz"), prf(e, 64, "piece")
    sa = (mul(A, sk) + nz) % Q1
    res = cen(sa, p0)
    up = (sa - res) % Q1, (mul(KA, sk) + e0) % Q2, (UPS * sk - mul(KA, uk) + e1) % Q2
    rest = UPS * (small(e, 2 ** 40.5, "lk") - mul(sk, sk)) + small(e, 2 ** 40.5, "fk") - mul(e1, sk) - mul(e0, uk)
    wide = vals(e, q, n + 3, "wide")
    rows = {c: (vals(e, P, 3, "key", c), wide if c == "last" else vals(e, P, 3, "sd"), vals(e, P, 3 * count, "hm", c).reshape(3, count)) for c, count in ROWS.items()}
    own = dict(sk=sk, uk=uk, rk=rk, rest=rest, M=slots(nz - res), bl=vals(e, P, BL, "bl"), wide=wide, rows=rows, handle=H(up), piece=piece, com=H("commit", sid, i, piece))
    net.ups[sid, i, H(up)] = up, dict(own)
    return own, dict(up=up, Ub=(mul(V, rk) + GAP * sk + e3) % Q3, com=own["com"])


def keystep(own, Ka, Kb): return mul(Kb, own["sk"]) + mul(Ka, own["uk"]) + own["rest"]


class Host:
    def __init__(h, net, i, corrupt=False, cap=10 ** 6, reserve=0):
        h.net, h.i, h.corrupt, h.procs, h.cache, h.clock, h.next = net, i, corrupt, [], [], 0, None
        dk, h.ek = net.pair("kem")
        h.disk = dict(dk=dk, hk=net.rng.bytes(64), com=None, shares={}, saved=[])
        h.count, h.cap, h.reserve, h.consents, h.told = {}, cap, reserve, set(), None      # the caller
        if corrupt:
            h.read()

    def string(h):
        """The source. next holds a string that is served once in place of a fresh one."""
        x, h.next = h.next or h.net.rng.bytes(64), None
        h.last = x
        if h.corrupt:
            h.net.tell(x)
        return x

    def read(h, memory=False):
        """A read of the disk, or of the whole machine. It gives the disk."""
        h.net.show([h.disk, [p.m for p in h.procs] + h.cache if memory else []])
        return h.disk

    def fall(h):
        h.corrupt = True
        return h.read(True)

    def tick(h, t=LIFE):
        h.clock += t
        for p in h.procs:
            if p.m and "B" in h.disk["com"]["form"] and p.keeps("time limit") and h.clock >= p.m["until"]:
                p.end()

    def proc(h, new=False):
        h.procs.append(Proc(h, new))
        return h.procs[-1]


def twin(p):
    x = p.h.proc(p.new)
    x.m = copy.deepcopy(p.m)
    return x


class Proc(Party):
    def __init__(s, h, new):
        super().__init__(h.net, (h.i, new), False)
        s.h, s.new, s.me, s.m = h, new, h.i + 128 * new, {}

    def base(s, ok, ends=True):
        if not ok:
            if ends:
                s.end()
            raise Refused("base")

    def need(s, **tests):
        try:
            super().need(**tests)
        except Refused:
            s.end()
            raise

    def at(s, stage, nxt):
        s.base(s.m.get("stage") == stage, False)
        s.m["stage"] = nxt
        return s.m

    def end(s):
        s.m = {} if s.keeps("the end erases") else {"until": s.m.get("until", 0), "key": s.m.get("key")}

    def view(s, *common): s.m["dg"] = H("view", s.m["dg"], common)

    def tool(s, j, rule, *parts):
        """Key and input of a tag, an encryption or a pad toward j."""
        m = s.m
        if j in m["stored"] and (j not in m["key"] or not s.keeps(rule)):
            return m["stored"][j], parts
        kind = {"tags": "tags", "encrypt": "encrypt", "stored": "stored"}.get(rule, "pads")
        return m["key"][j], parts + ((m["origin"][j],) if j in m["origin"] and s.keeps("origin in " + kind) else ())

    def pad(s, val, rule, mod, *inp, keep=True, form=lambda x: x):
        edges = [(j, *s.tool(j, rule, rule, min(s.me, j), max(s.me, j), *inp)) for j in s.m["S"] if j != s.me]
        out = form((val + zero(s.me, mod, len(val), edges)) % mod)
        if keep:
            s.net.pads[H(out)] = (s.me, mod, len(val), edges)
        return out

    def tag(s, name, a, b, x):
        k, parts = s.tool(a + b - s.me, "tags", "echo", name, a, b, s.m["dg"], x)
        return prf(k, 32, *parts)

    def tags(s, name, to, x=b""): return {j: s.tag(name, s.me, j, x) for j in to if j != s.me}
    def echo(s, name, frm, tags, xs={}): s.base(tags == {j: s.tag(name, j, s.me, xs.get(j, b"")) for j in frm if j != s.me})
    def crypt(s, a, b):
        k, parts = s.tool(a + b - s.me, "encrypt", "encrypt", s.m["sid"], a, b)
        return vals(k, *DEALT[0], *parts, "P"), vals(k, *DEALT[1], *parts, "q")

    @step("task", "form?")
    def start(s, task, form=None):
        h, d, kind, S = s.h, s.h.disk, task["kind"], task["S"]
        s.base(not s.m, False)
        old, new = (h.told[0], d["com"]) if s.new else (d["com"], h.told if kind == "move" else None)
        share = d["shares"].get(task["name"])
        whole = s.keeps("the hash names the variants")
        s.base(task["com"] == chash(old, whole) and task["new"] == (new and chash(new, whole)) and rising(S) and len(S) >= old["T"] and 1 <= S[0] and S[-1] <= len(old["eks"]), False)
        s.base(s.new or h.i in S and (share is not None if kind != "keygen" else not d["shares"] and len(S) == len(old["eks"])), False)
        word = (kind, task["name"], task["new"])
        s.base(kind == "batch" or word in h.consents, False)
        R = [128 + j for j in range(1, len(new["eks"]) + 1)] if new else []
        given = form is not None and not s.keeps("variants from the record")
        inner = form if given else old["form"]
        outer = form if given else (new if s.keeps("new pairs follow the new committee") else d["com"])["form"] if new else None
        fresh = kind == "keygen" or s.new or "B" in inner and (kind == "batch" or s.keeps("pairs inside S"))
        peers = [j for j in (S if fresh else []) + R if j != s.me]
        h.consents.discard(word)
        st = h.string()
        s.m = dict(stage=0, until=h.clock + LIFE, task=task, S=S, R=R, old=old, newc=new, peers=peers, share=share, st=st, nonce=prf(d["hk"], 64, "nonce", st, task),
                   forms={j: outer if max(j, s.me) > 128 else inner for j in peers}, stored=dict(share["keys"]) if share and not s.new else {}, key={}, origin={})
        return s.m["nonce"]

    @step("nonces", "eks?")
    def named(s, nonces, eks=None):
        m, net = s.at(0, 1), s.net
        s.base(sorted(nonces) == m["S"] + m["R"] and nonces[s.me] == m["nonce"])
        m["sid"] = H("sid", m["task"], nonces)
        m["dg"], st = H("view", m["sid"], nonces), m.pop("st")
        m["early"], m["late"] = (net.F(s.h.disk["hk"], "coins", st, m["sid"], x, size=64, also=(st,)) for x in ("early", "late"))
        out, m["own"], h = {"cts": {}}, {}, s.h
        keys = {j: (m["newc"] if j > 128 else m["old"])["eks"][j % 128 - 1] for j in m["peers"]}
        if "B" in h.disk["com"]["form"]:
            top = max((h.count.get(ek, 0) + 1 for ek in keys.values()), default=0)
            late = top > h.cap - h.reserve and (m["task"]["kind"] == "batch" or s.keeps("each kind needs a word"))
            word = ("word", m["sid"]) if s.keeps("the word names the session") else min((w for w in h.consents if w[0] == "word"), default=None)
            s.need(count=top <= h.cap, reserve=not late or word in h.consents)
            h.consents.discard(word)
            h.count.update({ek: h.count.get(ek, 0) + 1 for ek in keys.values()})
        for j, ek in keys.items():
            if j in m["stored"] and eks and not s.keeps("keys from the record"):
                ek = eks[j]
            number = j if s.new or not m["R"] or s.keeps("number of a seed") else j % 128
            m["own"][j] = net.encaps(ek, net.F(m["early"], "kem", number))
            out["cts"][j] = m["own"][j][0]
            net.made[ek] = net.made.get(ek, set()) | {out["cts"][j]}
        if net.mac:
            out["macs"] = {j: s.mac(s.me, j, out["cts"][j]) for j in m["peers"] if j in m["stored"]}
        if not s.new:
            own, sent = upload(net, m["early"], m["sid"], s.me)
            m.update({x: v for x, v in own.items() if m["task"]["kind"] != "batch" or x not in ("bl", "wide", "rows")}), out.update(sent)
        if s.gets():
            m["four"] = prf(m["early"], 64, "four")
            out["four"] = H("commit", m["sid"], s.me, "toss-4", m["four"])
        return out

    def gets(s): return s.new or s.m["task"]["kind"] == "keygen"
    def to(s): return s.m["R"] or s.m["S"]

    def listing(s, lists, m, count, own):
        """C3 and C2 on a list with one entry for each receiver."""
        s.base(sorted(lists) == s.to() and all(fit(x, m, count) for x in lists.values()) and (not s.gets() or same(lists[s.me], own)))

    def mac(s, a, b, ct): return prf(s.m["stored"][a + b - s.me], 32, "mac", a, b, ct, s.m["sid"] if s.net.mac == "sid" else "")

    @step("coms", "ct", "Ka", "Kb", "cts", "fours?", "origin?", "macs?")
    def keyed(s, coms, ct, Ka, Kb, cts, fours=None, origin=None, macs=None):
        m, net, me = s.at(1, 2), s.net, s.me
        s.base(fit(ct, Q1) and fit(Ka, Q2) and fit(Kb, Q2) and sorted(cts) == m["peers"] and all(len(c) == 32 for c in cts.values()))
        s.base(sorted(coms) == m["S"] and (s.new or coms[me] == m["com"]))
        s.base(fours is None if m["task"]["kind"] == "batch" else sorted(fours or ()) == s.to() and (not s.gets() or fours[me] == H("commit", m["sid"], me, "toss-4", m["four"])))
        s.base(not net.mac or macs == {j: s.mac(j, me, cts[j]) for j in m["peers"] if j in m["stored"]})
        first = m["task"]["com"] if m["task"]["kind"] == "keygen" else H("task", m["task"])
        for j in m["peers"]:
            (mine, ss), got, inside = m["own"][j], net.decaps(s.h.disk["dk"], cts[j]), j in m["stored"]
            ctx = (first, mine, cts[j]) if me < j else (first, cts[j], mine)
            terms = [net.F(ss, "pair", me, j, ctx), net.F(got, "pair", j, me, ctx)]
            if inside and not s.keeps("both secrets"):
                terms = [terms[me > j]]
            if inside and s.keeps("the stored key enters"):
                terms.append(net.F(m["stored"][j], "session", min(me, j), max(me, j), m["sid"], ctx))
            k = terms[0]
            for t in terms[1:]:
                k = xor(k, t)
            m["key"][j] = net.short(k)
            net.rule(terms, m["key"][j])
            if "A" in m["forms"][j]:
                m["origin"][j] = H("origin", ctx if s.keeps("origin names both ciphertexts") else ctx[:2])
                if origin and not s.keeps("origin formed"):
                    m["origin"][j] = origin[j]
            if inside and not s.keeps("secrets stay in the session"):
                s.h.cache += [ss, got]
        if any(j in m["stored"] for j in m["peers"]) and not s.keeps("memory only"):
            s.h.disk["saved"].append(dict(m["key"]))
        del m["own"]
        m.update(sums=(ct, Ka, Kb), coms=coms, fours=fours)
        s.view(coms, fours, ct, Ka, Kb)
        out = {"tags": s.tags("toss-1", m["S"] + m["R"], m.get("piece", b""))}
        if s.new:
            return out
        out["piece"] = m["piece"]
        out["Ko"] = s.pad(keystep(m, Ka, Kb), "prep", Q2, m["dg"], form=lambda x: (x + 2 ** 40) >> 41)
        if m["task"]["kind"] != "batch":
            T, out["dealt"] = (m["newc"] or m["old"])["T"], {}
            for j in s.to():
                pt = [(c + sum(vals(m["early"], mod, len(c), "deal", mod, d) * (j % 128) ** d for d in range(1, T))) % mod for c, mod in ((np.append(m["M"], m["bl"]), P), (m["wide"], q))]
                if j == me:
                    m["mine"] = pt
                else:
                    out["dealt"][j] = [(x + y) % mod for x, y, mod in zip(pt, s.crypt(me, j), (P, q))]
        return out

    @step("tags", "pieces", "Ko", "handles", "dealt")
    def checked(s, tags, pieces, Ko, handles, dealt):
        batch = s.m.get("task", {}).get("kind") == "batch"
        m = s.at(2, "check" if batch else "four")
        s.base(fit(Ko, 2 ** 84) and sorted(dealt) == [j for j in m["S"] if s.gets() and j != s.me] and all(fit(x, *DEALT[0]) and fit(y, *DEALT[1]) for x, y in dealt.values()))
        s.echo("toss-1", m["S"] + m["R"], tags, pieces)
        s.base({j: H("commit", m["sid"], j, x) for j, x in pieces.items()} == m["coms"])
        wide = cen(Ko << 41, Q2)
        ms = (2 * wide + UPS) // (2 * UPS)
        s.base(s.new or max(map(abs, [*ms, *(wide - UPS * ms)])) <= len(m["S"]) * 27 * 2 ** 38)      # E1
        m.update(pieces=pieces, Ko=Ko, handles=handles)
        s.view(pieces, Ko, handles)
        if batch:
            return s.respond()
        if not s.gets():
            return {}
        pts = [[x - y for x, y in zip(dealt[j], s.crypt(j, s.me))] for j in dealt] + ([m["mine"]] if "mine" in m else [])
        m["f"] = [sum(p[t] for p in pts) % mod for t, mod in enumerate((P, q))]
        return {"four": m["four"], "tags": s.tags("toss-4", m["S"] + m["R"], m["four"])}

    @step("four", "tags", "slots")
    def listed(s, four, tags, slots):
        m = s.at("four", "nine")
        s.base(sorted(slots) == ([] if s.new else sorted(ROWS)) and all(x.shape == (3, ROWS[c]) and fit(x.ravel(), P, x.size) for c, x in slots.items()))
        s.base(sorted(four) == s.to() and (not s.gets() or four[s.me] == m["four"]))
        s.echo("toss-4", s.to(), tags, four)
        s.base({j: H("commit", m["sid"], j, "toss-4", x) for j, x in four.items()} == m["fours"])
        s.view(four)
        cv, out = vals(H("toss-4", m["sid"], four), P, BL * n).reshape(BL, n), {}
        m["cv"] = cv
        if not s.new:
            m["rows"] = {c: (key, mask, (slots[c] * mine(m["S"].index(s.me), len(m["S"]), ROWS[c]) - hm) % P) for c, (key, mask, hm) in m["rows"].items()}
            out["sums"] = s.pad(m["bl"] + cv.dot(m["M"]), "prep", P, 4, m["dg"])
        if s.gets():
            out["nine"] = m["nine"] = (m["f"][0][n:] + cv.dot(m["f"][0][:n])) % P
        return out

    @step("nine", "sums")
    def answered(s, nine, sums):
        m = s.at("nine", "check")
        s.base(fit(sums, P, BL))
        s.listing(nine, P, BL, m.get("nine"))
        s.base(low(sums, nine, (m["newc"] or m["old"])["T"], P))
        m["opened"] = m["cv"], sums
        s.view(nine, sums)
        return s.respond()

    def respond(s):
        """Respond of the final check. The response leaves before the check."""
        m, out = s.m, {}
        if not s.new:
            out["an"] = m["an"] = small(m["early"], 500, "mask") + mul(challenge(m["sid"], m["pieces"]), m["rk"])
        for x in ("early", "sk", "uk", "rk", "rest"):
            m.pop(x, None)
        return out

    @step("ans")
    def proved(s, ans):
        m = s.at("check", 3)
        s.base(sorted(ans) == m["S"] and (s.new or same(ans[s.me], m["an"])))
        s.base(s.new or s.net.true(m["sid"], m["S"], s.me, m["handle"], m["handles"], m["sums"], m["Ko"], m.get("opened")))
        s.view(ans)
        return {"tags": s.tags("final", m["S"])}

    def keep(s, sh, sq, among):
        m, keys = s.m, {}
        s.base(m["dg"] not in s.h.disk["shares"] and (s.new or not s.h.disk["shares"]))
        for j in among:
            if j != s.me:
                k, parts = s.tool(j, "stored", "stored", min(s.me, j), max(s.me, j), m["sid"])
                keys[j % 128] = s.net.short(s.net.F(k, *parts))
                s.net.rule((k,), keys[j % 128])
        s.h.disk["shares"][m["dg"]] = dict(sh=sh[:n] % P, sq=sq[:n] % q, keys=keys)
        name = m["dg"]
        s.end()
        return name

    @step("tags")
    def loaded(s, tags):
        s.base(not s.new, False)
        m = s.at(3, 4)
        s.echo("final", m["S"] + m["R"], tags)
        if m["task"]["kind"] == "keygen":
            return s.reveal("seed")
        share, dg = m.pop("share"), m["dg"]
        out = {"D": s.pad(lag(s.me, m["S"], P) * share["sh"] - m.pop("M"), "load", P, dg)}
        piece = lag(s.me, m["S"], q) * share["sq"]
        if m["R"]:
            out["dq"] = s.pad(piece - m["wide"][:n], "load", q, dg, "q")
            return out
        m["s1"] = s.pad(piece, "share", q, dg)
        m["left"] = {a: (s.pad(vals(m["late"], q, n, "y", a), "nonce-pad", q, dg, a, keep=False), vals(m["late"], P, 4, "w", a), *s.net.cover(m["sid"], dg, m["S"], s.me, a)) for a in range(ATTEMPTS)}
        return out

    @step("D", "dq?")
    def ready(s, D, dq=None):
        m = s.at(3 if s.new else 4, 5)
        s.base(fit(D, P) and (fit(dq, q) if m["R"] else dq is None))
        s.view(D, dq)
        m.update(D=D, dq=dq)
        return s.reveal("seed") if m["R"] else True

    def reveal(s, call):
        """Round 1 of Reveal: the share of the element that the row opens."""
        m = s.m
        m["stage"] = call
        return {} if s.new else {"y": s.pad(sum(a * x for a, x in zip(factors(call, m.get("cw")), m["rows"][call][1])), "reveal", P, m["dg"])}

    @step("y", "lists?", "tags?")
    def commit(s, y, lists=None, tags=None):
        call = s.m.get("stage")
        s.base(call in ROWS, False)
        m = s.at(call, call + "-commit")
        s.base(fit(y, P, 3) and (lists is not None) == (call == "last" and not m["R"]) and (tags is not None) == (call == "last" and s.new))
        if lists is not None:
            s.listing(lists, q, 3, m["list"])
        if tags is not None:
            s.echo("weights", m["S"], tags)
        s.view(y, lists)
        m.update(dict(cw=weights(m["sid"], y)) if call == "seed" else dict(xi=y, lists=lists))
        if s.new:
            return {}
        key, _, both = m["rows"].pop(call)
        delta = sum(fmul(a, both[:, i]) for i, a in enumerate(factors(call, m["cw"]))) - fmul(y, key)
        val = s.pad(delta, "check", P, m["dg"], keep=False)
        m["open"] = prf(m["late"], 64, "check-rnd", m["dg"], val), val
        m["com"] = H("commit", m["sid"], s.me, call, *m["open"])
        return {"com": m["com"], "tags": s.tags(call + "-commit", m["S"], m["com"])}

    @step("coms", "tags?")
    def opened(s, coms, tags=None):
        call = str(s.m.get("stage")).removesuffix("-commit")
        m = s.at(call + "-commit", call + "-open")
        if not s.new:
            s.base(sorted(coms) == m["S"] and coms[s.me] == m["com"])
            s.echo(call + "-commit", m["S"], tags, coms)
        m["coms"] = coms
        s.view(coms)
        if s.new:
            return s.eleven() if call == "last" else {}
        return {"open": m["open"], "tags": s.tags(call + "-open", m["S"], m["open"])}

    def eleven(s):
        f = s.m["f"][1]
        s.m["list"] = (s.m["cw"].dot(f[:n]) + f[n:]) % q
        return {"list": s.m["list"]}

    def summed(s, call, opens, tags):
        """C3, C2, C4, C5 and C6 on the openings of the check shares."""
        m = s.at(call + "-open", call + "-done")
        if not s.new:
            s.base(sorted(opens) == m["S"] and all(len(x) == 2 and fit(x[1], P, 3) for x in opens.values()) and same(opens[s.me], m["open"]))
            s.echo(call + "-open", m["S"], tags, opens)
            s.base({j: H("commit", m["sid"], j, call, *x) for j, x in opens.items()} == m["coms"] and not (sum(x[1] for x in opens.values()) % P).any())
        return m

    @step("opens", "tags?")
    def second(s, opens, tags=None):
        m = s.summed("seed", opens, tags)
        s.view(opens)
        out = s.reveal("last")
        return out if s.new else dict(out, tags=s.tags("weights", m["R"])) if m["R"] else dict(out, **s.eleven())

    @step("opens", "tags?", "lists?")
    def closed(s, opens, tags=None, lists=None):
        m = s.summed("last", opens, tags)
        s.base((lists is not None) == bool(m["R"]))
        if m["R"]:
            s.listing(lists, q, 3, m.get("list"))
        s.base(low(cen(m["xi"], P), lists or m["lists"], (m["newc"] or m["old"])["T"], q))
        s.view(opens, lists)
        if not m["R"]:
            return s.keep(*m["f"], m["S"])
        if s.new:
            return {}
        out = {"tags": s.tags("crs-seed", m["R"])}
        s.end()
        return out

    @step("tags")
    def stored(s, tags):
        s.base(s.new, False)
        m = s.at("last-done", "end")
        s.echo("crs-seed", m["S"], tags)
        return s.keep(m["f"][0][:n] + m["D"], m["f"][1][:n] + m["dq"], m["R"])

    @step("attempt", "msg")
    def sign1(s, attempt, msg):
        m = s.m
        s.base(m.get("stage") == 5 and attempt in m["left"] and ("sign", m["sid"], msg) in s.h.consents, False)
        s.h.consents.discard(("sign", m["sid"], msg))
        m.update(stage=6, msg=msg, now=m["left"].pop(attempt), rq=H("sign", m["dg"], attempt, msg))
        return s.pad(m["now"][1], "online", P, 1, m["rq"])

    @step("W")
    def sign2(s, W):
        m = s.at(6, 7)
        s.base(fit(W, P, 4))
        m.update(c=challenge(m["msg"], W), rq=H("view", m["rq"], W))
        return s.pad(-m["now"][2], "online", P, 3, m["rq"])

    @step("delta")
    def sign3(s, delta):
        m = s.at(7, 5)
        s.base(fit(delta, P, 1))
        y, _, _, key, both = m.pop("now")
        out = s.pad((y + mul(m.pop("c"), m["s1"])) % q + both + delta[0] * key, "online", P, 4, H("view", m.pop("rq"), delta))
        if not m["left"]:
            s.end()
        return out
