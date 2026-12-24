"""The base of two programs. That of specs/glaze-lasting.md takes the engine's steps, and that of specs/glaze-lasting-levers.md takes Check
on samples (section 6 of specs/glaze-lasting-samples.md) and dealt stores. Both take vectors and tags. Each party tests tags, digits, K2, K3 and K9 on the honest messages."""
import importlib.util
import json
import os
import sys
from functools import cache
from types import SimpleNamespace as Named

sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "lasting", "reference"))
from arrays import *

spec = importlib.util.spec_from_file_location("samples", os.path.join(os.path.dirname(os.path.abspath(__file__)), "check.py"))
samples = importlib.util.module_from_spec(spec)
spec.loader.exec_module(samples)
S, LANES, BETA, join = hashed("glaze-samples"), 5, 36 * 2**140, samples.join_q


class Vectors(Vectors):
    def __init__(v, name, sid, count, rank):
        v.a, v.rank = np.array([draw(H("vector", name, sid, le(j, 2)), N * rank, Q).reshape(N, rank).T for j in range(count)]), rank

    def times(v, hat): return coefficients(v.inner(hat).reshape(-1, N)).reshape(-1)
    def adjoint(v, g): return flip(coefficients((v.a * values(flip(g).reshape(-1, 1, N))).sum(0) % Q)) % Q


vectors = cache(Vectors)


@cache
def matrix(sid, total, index, n):
    rows = []
    for r in range(48):
        s, row = toss(sid, 1, total, index, r), []
        while len(row) < n:
            x = np.frombuffer(s.read(4 * (n - len(row))), "<u4").astype(np.int64)
            x = x[x >> 1 < SIZES[733]]
            row += list(np.searchsorted(np.array(SIZES, np.int64), x >> 1, "right") * (1 - 2 * (x & 1)))
        rows.append(row)
    return np.array(rows, np.int64)


def short(G, room):
    """K2 with this number for 2^28."""
    A, L = (6 * room * np.eye(48, dtype=int).astype(object) - 5 * G.dot(G.T).astype(object)) * 2**40, np.zeros((48, 48), object)
    for j in range(48):
        d = A[j, j] - 2**42 - L[j, :j].dot(L[j, :j])
        if d <= 0:
            return False
        L[j, j] = isqrt(d)
        for i in range(j + 1, 48):
            x = A[i, j] - L[i, :j].dot(L[j, :j])
            L[i, j] = abs(x) // L[j, j] * (1 if x >= 0 else -1)
            if abs(L[i, j]) > 2**36:
                return False
    rest = A - L.dot(L.T)
    return all(2 * rest[i, i] >= abs(rest[i]).sum() and rest[i, i] >= 0 for i in range(48))


def times(beta, x):
    """The product modulo X^5 - X - 4."""
    out = [0] * (2 * LANES - 1)
    for a in range(LANES):
        for b in range(LANES):
            out[a + b] = out[a + b] + beta[a] * x[b]
    for e in range(2 * LANES - 2, LANES - 1, -1):
        out[e - LANES + 1] = out[e - LANES + 1] + out[e]
        out[e - LANES] = out[e - LANES] + 4 * out[e]
    return obj(out[:LANES]) % Q


class Session:
    """One party. memory holds member, form, name, sid, share and os, and by partner the tags (proves) and the digits and keys (verifies)."""
    room, reach = 2**28, 2**114

    def __init__(p, memory, members, opened, groups, sid, secret):
        p.m, p.i, p.S, p.opened, p.groups, p.sid, p.d = memory, memory.member.party, members, opened, groups, sid, Draws(secret, sid)
        p.pairs, p.place, p.s, p.keyed = Pairs(memory.member.keys, p.i, members), members.index(p.i), len(members), N * memory.form.rank
        p.o, p.lam = p.pairs.others, {j: weight([x + 1 for x in members], j + 1, 0) for j in members}
        p.toward, p.on, p.hat = {h: memory.proves[h] for h in p.o}, {j: memory.verifies[j] for j in p.o}, values(memory.share.reshape(-1, N)).reshape(-1)
        p.a = p.vectors()
        p.n = N * len(p.a.a)

    def vectors(p): return vectors(p.m.name, p.sid, len(p.opened) // N, p.m.form.rank)
    def tag(p, a, b, step, context, m): return p.pairs.tag(a, b, step, context, m)
    def hand(p, h, step, context, m): return m + p.tag(p.i, h, step, context, m)

    def handed(p, j, step, context, m):
        assert m[-32:] == p.tag(j, p.i, step, context, m[:-32])
        return m[:-32]

    def bracket(p, j, places, x): return samples.inner((j, 1, 0), len(p.m.os) // N, places, x, p.m.sid + p.sid)
    def each(p, name, chain): return np.concatenate([p.d.chain(name, j, CHAINS[chain], N) for j in range(p.n // N)])
    def sums(p, context, j, h, before, list): return S("sums", context, bytes([j, h]), before, pack(list, 132)).read(64)

    def sampled(p, pad):
        """The summed integers of Upload, with res and ph."""
        nz = p.each("nz", "nz")
        sa = (p.ax + nz + pad) % Q
        p.res = sa % 2**57 - 2**56
        p.ph = nz - p.res
        return sa >> 57

    def read(p, total): return (total * 2**57 + p.s * 2**56) % Q

    def project(p, total, dg):
        """The message of step 3, on the total of toss 1. It does not read dg."""
        p.G = matrix(p.sid, total, 0, p.n)
        p.z = p.y + p.G.dot(p.ph)
        assert short(p.G, p.room)
        return pack(p.z + 2**72, 73)

    def projected(p, sent):
        """The common part of the reply, after K3."""
        total = sum(unpack(m, 73, 48) for m in sent)
        p.Z = total - p.s * 2**72
        assert (p.Z - p.z).dot(p.Z - p.z) <= (p.s - 1) * BETA
        return pack(total, 73 + (p.s - 1).bit_length())

    def multiply(p, dg):
        """The integers of step 6, at bt bits."""
        hw, pm = np.concatenate([p.d.mod("hm", j, N, P) for j in range(p.n // N)]) * ~p.opened, p.each("pm", "pm")
        ct, ph, ax = (values(x.reshape(-1, N) % Q).reshape(-1) for x in (p.ct, p.ph, p.ax))
        x = (p.lam[p.i] * p.a.quadratic(p.hat[p.keyed:]) - 2 * ct * ax - ph * ph + ct * ct * (p.place == 0)) % Q
        p.slots, p.squares = slots(p.ph), -N * hw % P
        x = coefficients(x.reshape(-1, N)).reshape(-1) + near(pm, from_slots(p.slots**2 % P) + unslot(hw)) + p.pairs.zero("glaze-lasting/product", p.n, dg)
        return top_bits(x % Q, bt(p.s))

    def multiplied(p, back):
        """back holds the decoded slots, of which the party reads its own hidden ones."""
        p.squares = (p.squares + back * (~p.opened & (np.arange(p.n) % p.s == p.place))) % P

    def check(p, group, claims, vw):
        """The messages of Check by partner. A claim is a list of slots with factors, and a value."""
        p.cx = H("check", vw, bytes([group]), b"".join(le(len(t), 2) + b"".join(le(x, 2) + le(f, 6) for x, f in t) + le(v, 6) for t, v in claims)).read(64)
        s = cshake("glaze-lasting/lanes", p.cx)
        chi, p.w, p.group = draw(s, LANES * len(claims), P).reshape(LANES, -1), np.zeros((LANES, p.n), object), group
        for column, (terms, _) in zip(chi.T, claims):
            for slot, factor in terms:
                p.w[:, slot] += column * factor
        p.t, p.beta, p.phi = chi.dot(obj(v for _, v in claims)) % P, draw(s, LANES, Q), np.array([phi(x % P) for x in p.w])
        p.Wl, out = -np.array([p.a.adjoint(x % Q) for x in p.phi]), {}
        for h in p.o:
            omega = pack((p.lifted(p.val[h]) - p.phi.dot(p.ax)) % Q, 132)
            out[h] = p.hand(h, 12, p.cx, omega + p.sums(p.cx, p.i, h, omega, (p.lifted(join(p.tags[h])) + p.lam[p.i] * p.Wl.dot(p.toward[h].joined)) % Q))
        return out

    def accept(p, sent):
        """The digit tests and K9 on the messages by sender."""
        lw = p.zeta[p.i][p.group, 0] + times(p.beta, p.zeta[p.i][p.group, 1]) + p.phi.dot(p.rest)
        for j in p.o:
            m, end = p.handed(j, 12, p.cx, sent[j]), p.on[j]
            omega = unpack(m[:83], 132, LANES)
            assert m[83:] == p.sums(p.cx, j, p.i, m[:83], (p.lifted(join(p.keys[j])) + p.lam[j] * p.Wl.dot(end.joined) - join(end.digits) * omega) % Q)
            lw = lw + omega
        lw = cen(lw, Q)
        assert max(abs(lw)) <= len(p.o) * p.reach and not any((lw + p.w.dot(p.slots) - p.t) % P)


toward = lambda sent, h: {j: m[h] for j, m in sent.items() if j != h}
rising = lambda parts: b"".join(parts[h] for h in sorted(parts))


def products(by, dg):
    """Step 6 at all parties: the messages and the decoded slots."""
    all = list(by.values())
    bits, sent = bt(len(all)), [p.multiply(dg) for p in all]
    back, a = decode(sum(sent) % 2**bits, bits), sum(p.slots for p in all) % P
    for p in all:
        p.multiplied(back)
    assert not any((back * all[0].opened + sum(p.squares for p in all) - a * a) % P)
    return [pack(x, bits) for x in sent], back


def checked(by, group, count, vw):
    """Check on the true claims of the tests: the messages."""
    a = sum(p.slots for p in by.values()) % P
    terms = [[((7 * i + 101 * j) % len(a), (i * j - 5) % P) for j in range(1 + i % 4)] for i in range(count)]
    sent = {i: p.check(group, [(t, sum(f * a[x] for x, f in t) % P) for t in terms], vw) for i, p in by.items()}
    for p in by.values():
        p.accept(toward(sent, p.i))
    return [rising(x) for x in sent.values()]


stream = lambda seed, what, a, b: TurboSHAKE256.new(data=seed + bytes([a, b]) + what.encode(), domain=1)


def dealt(rank, own, deep, low, t, members, seed):
    """The stores of src/deal.rs by party. A member has party and keys."""
    sk, s = obj((b & 1) - (b >> 1 & 1) for b in stream(seed, "key", 0, 0).read(N * rank)), stream(seed, "shares", 0, 0)
    hat = values(sk.reshape(-1, N))
    v = np.concatenate([sk] + [coefficients(hat[a] * hat[b] % Q) for a in range(rank) for b in range(a, rank)])
    poly = obj((num(s.read(17)) & 2**132 - 1) % Q for _ in range(t * len(v))).reshape(-1, t)
    poly[:, 0] = v
    all = {m.party: Named(member=m, form=Named(rank=rank), name=stream(seed, "name", 0, 0).read(64), sid=stream(seed, "sid", 0, 0).read(64),
                          share=poly.dot(obj((m.party + 1) ** e for e in range(t))) % Q, os=samples.Quick(stream(seed, "own", m.party, 0)).spread(132, N * own),
                          proves={}, verifies={}) for m in members}
    tenths = isqrt(1327**2 * (4**low * sum(x * x for x in range(-2 ** (deep - 1), 2 ** (deep - 1))) + sum(x * x for x in range(2**low))))
    for j, h in ((j, h) for j in all for h in all if h != j):
        s = samples.Quick(stream(seed, "pair", j, h))
        digits = obj((s.next() >> 64 - deep - low) - 2 ** (deep + low - 1) for _ in range(20))
        long, joined = s.spread(tenths, 20 * N * own).reshape(20, -1), s.residues(N * rank)
        all[j].proves[h] = Named(long=long, joined=joined)
        all[h].verifies[j] = Named(long=np.outer(digits, all[j].os) - long, joined=(joined + join(digits) * all[j].share[:N * rank]) % Q, digits=digits)
    return all
