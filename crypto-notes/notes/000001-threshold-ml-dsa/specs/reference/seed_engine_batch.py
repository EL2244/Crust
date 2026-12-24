"""Batches and runs for seed_engine.py: Algorithms 1, 2, 5 and 7, bundles and parts. Messages and replies are bytes."""
import functools
import numpy as np
from seed_engine_rings import *
from seed_engine_program import *

class Reader:
    def __init__(s, x): s.x, s.at = x, 0
    def take(s, n):
        need(s.at + n <= len(s.x), "Malformed", "too short")
        s.at += n
        return s.x[s.at - n:s.at]
    def values(s, R, n): return R.unpack(s.take(R.size(n)), n)
    def end(s): need(s.at == len(s.x), "Malformed", "too long")
def xor_all(xs, n=32): return functools.reduce(xor, xs, bytes(n))

def join(P, rid):  # step 5 of Algorithm 1
    mac = lambda me, j, v: P.keys.pair(me, j + v - me, "join", rid + le(1, j) + le(1, v)).read(32)
    sent = [b"".join(mac(j, j, v) for v in P.targets if v != j) for j in P.targets]
    toward = lambda v: [x[32 * [u for u in P.targets if u != j].index(v):][:32] for j, x in zip(P.targets, sent) if j != v]
    replies = [xor_all(toward(v)) for v in P.targets]
    need(all(x == xor_all(mac(v, j, v) for j in P.targets if j != v) for v, x in zip(P.targets, replies)), "Test", "Join")
    return sent, replies

# ---------- Algorithm 5 (Verdict) ----------
class Verdict:
    def __init__(s, P, check, g): s.P, s.rings, s.g, s.own = P, check.rings, g, {}
    def m(s, v, j):  # m^v_j, ring by ring
        P = s.P
        out = [c.term(v, j) if j in P.prep else c.R.zero(1) for c in s.rings]
        for l in sorted(set(P.prep) | {v}):
            if l != j:
                st = P.keys.pair(j, l, "verdict", le(1, v) + s.g, use="pads")
                out = [(c.R.add if j < l else c.R.sub)(x, c.R.draw(st, 1)) for c, x in zip(s.rings, out)]
        return out
    def pack(s, m): return b"".join(c.R.pack(x) for c, x in zip(s.rings, m))
    def send(s, j): return b"".join(s.pack(s.m(v, j)) for v in s.P.targets if v != j) if j in s.P.prep else b""
    def sums(s, readers):  # the coordinator reads all messages, and gives the sums toward each target
        got = {(j, v): [readers[j].values(c.R, 1) for c in s.rings] for j in s.P.prep for v in s.P.targets if v != j}
        return {v: s.pack([total(c.R, [got[j, v][i] for j in s.P.prep if j != v]) for i, c in enumerate(s.rings)]) for v in s.P.targets}
    def test(s, v, reader):
        return all([not c.R.add(reader.values(c.R, 1), x).any() for c, x in zip(s.rings, s.m(v, v))])

# ---------- Algorithm 2 (round r), with bundles, parts and seals ----------
class Round:
    def __init__(s, P, r):
        s.P, s.r, s.g, s.places = P, r, P.g[r - 1], [pl for pl in P.places if pl.round == r]
        s.verdict = next((Verdict(P, c, s.g) for c in P.checks if P.run and c.round == r), None)
        packed = [pl for pl in s.places if pl.packed]
        rings = [P.bits, Zq, Zp] + sorted({pl.ring for pl in packed if isinstance(pl.ring, Power)}, key=lambda R: -R.bits)
        s.bundles = []  # the ring, its places, and the count of points
        for R in rings:
            mine = [pl for pl in packed if pl.ring is R]
            n = -(-max(sum(pl.n for pl in mine if pl.slot == t) for t in range(P.keys.slots)) // R.planes)
            if mine: s.bundles.append((R, mine, -(-n // 8) * 8 if R is P.bits else n))
        s.parts = P.parts.get(r, [])
        whole = lambda pl: pl.kind not in ("input", "note", "cut") and not pl.packed and set(P.guards) <= set(pl.senders)
        free = lambda pl: pl.kind == "open" and P.after_verdict(r) if P.run else r == 1 or P.lean and pl.packed
        s.Z = sorted({j for pl in s.places if P.guards and (pl.sealing or not whole(pl) and not free(pl)) for j in pl.senders})
    def bundle(s, R, places, n, j, covers):
        P, K = s.P, s.P.keys
        out = R.zero(n)
        for t in range(K.slots):
            x = fill(R, np.concatenate([R.zero(0)] + [pl.x(j)[t] for pl in places if pl.slot == t]), n * R.planes)
            out = R.add(out, R.scale(I(R.field, K.slots, t, j), total(R, [R.scale(R.z(b), x[b * n:][:n]) for b in range(R.planes)])))
        label = {P.bits: "cover-bits", Zq: "cover-residues", Zp: "cover-short"}.get(R, "cover-ring")
        for B, k in K.keys[j].cover.items():
            st = covers.setdefault((B, label), F(k, label, K.name + le(4, B) + le(1, s.r) + s.g, "covers"))
            outside = [l for l in range(K.N) if not B >> l & 1]
            out = R.add(out, R.scale(z_B(R.field, K.slots, outside, j), R.from_planes(R.draw(st, n * R.planes))))
        return R.pack(R.to_planes(out))
    def tag(s, me, l, j): return s.P.keys.pair(me, l + j - me, "seal-tag", le(2, s.r) + s.g + le(1, l) + le(1, j)).read(32)
    def seal(s, j, x, tags): return xor(x, H("seal", le(4, number(s.P.guards)) + le(2, s.r) + le(1, j) + s.g + b"".join(tags)).read(len(x)))
    def send(s, j):
        P, out, pads, covers = s.P, [], {}, {}
        if j in P.prep: out += [s.bundle(*b, j, covers) for b in s.bundles]
        for pl in s.places:
            if pl.packed or j not in pl.senders: continue
            R, d = pl.ring, pl.x(j)
            if pl.kind in ("keep", "open", "loose"): d = R.value(total(R, [R.scale(L(R.field, pl.senders, t, j), x) for t, x in d.items()]))
            for l in pl.senders:
                if l != j and pl.kind not in ("input", "note"):
                    pad = R.draw(pads.setdefault(l, P.keys.pair(j, l, "pad", le(2, s.r) + s.g, False, "pads")), pl.n)
                    d = R.vadd(d, pad if j < l else R.vneg(pad))
            if pl.cut:
                void = (d == Q - 1).reshape(-1, pl.cut.group).any(1)
                COUNT["void group"] += int(void.sum())
                out += [pack(void, 1), pack(np.where(np.repeat(void, pl.cut.group), 0, d // ((Q - 1) >> pl.cut.cell)), pl.cut.cell)]
            else: out.append(R.pack(d))
            s.own[id(pl), j] = out[-2 if pl.cut else -1]  # its own list
        x = b"".join(out) + (s.verdict.send(j) if s.verdict else b"")
        if j in s.Z: x = s.seal(j, x, [s.tag(j, l, j) for l in P.guards if l != j])
        return x + b"".join(s.tag(j, j, v) for v in s.Z if v != j and j in P.guards)
    def lists(s, pl): return pl.senders if pl.cut or pl.kind in ("input", "note") else []
    def list_size(s, pl): return -(-pl.n // pl.cut.group // 8) if pl.cut else pl.ring.size(pl.n)
    def sum_size(s, pl): return (pl.n * pl.cut.reply + 7) // 8 if pl.cut else 0 if s.lists(pl) else pl.ring.size(pl.n)
    def h(s, i, get): return digest("part", le(2, s.r) + s.g + le(1, i) + b"".join(map(get, s.parts[i][1])))
    def coordinate(s, sent):  # step 5: the reply to each target
        P, K, tags, lists, sums = s.P, s.P.keys, {}, {}, {}
        for l in P.guards:
            to = [j for j in s.Z if j != l]
            x, sent[l] = sent[l][len(sent[l]) - 32 * len(to):], sent[l][:len(sent[l]) - 32 * len(to)]
            tags.update({(l, j): x[32 * i:32 * i + 32] for i, j in enumerate(to)})
        toward = {j: [tags[l, j] for l in P.guards if l != j] for j in s.Z}
        read = {j: Reader(s.seal(j, x, toward[j]) if j in s.Z else x) for j, x in sent.items()}
        for R, places, n in s.bundles:
            got = {j: R.from_planes(read[j].values(R, n * R.planes)) for j in P.prep}
            for t in range(K.slots):
                x, at = R.to_planes(total(R, [R.scale(L(R.field, P.prep, t, j), got[j]) for j in P.prep])), 0
                for pl in places:
                    if pl.slot == t: sums[id(pl)], at = R.pack(x[at:at + pl.n]), at + pl.n
        for pl in s.places:
            if pl.cut:
                cells = []
                for j in pl.senders:
                    lists[id(pl), j] = read[j].take(s.list_size(pl))
                    cells.append(unpack(read[j].take((pl.n * pl.cut.cell + 7) // 8), pl.n, pl.cut.cell).astype(np.int64))
                k = pl.cut.cell - pl.cut.reply
                sums[id(pl)] = pack((sum(cells) + pl.cut.offset + (2**k >> 1) >> k) % 2**pl.cut.reply, pl.cut.reply)
            elif s.lists(pl): lists[id(pl), pl.senders[0]], sums[id(pl)] = read[pl.senders[0]].take(s.list_size(pl)), b""
            elif not pl.packed: sums[id(pl)] = pl.ring.pack(total(pl.ring, [read[j].values(pl.ring, pl.n) for j in pl.senders], pl.ring.vadd))
        verdict = s.verdict.sums(read) if s.verdict else {}
        for x in read.values(): x.end()
        reply = {}
        for v in P.targets:
            x = b"".join(b"".join(lists[id(pl), j] for j in s.lists(pl) if j != v) + sums[id(pl)] for pl in s.places
                         if (pl.kind != "loose" or pl.target == v) and not (pl.part and pl.part >> v & 1))
            x += b"".join(s.h(i, lambda pl: sums[id(pl)]) for i, (Z, _) in enumerate(s.parts) if v in Z) + verdict.get(v, b"")
            reply[v] = x + (xor_all(toward[v]) if v in s.Z and any(v in s.lists(pl) for pl in s.places) else b"")
        return reply
    def take(s, v, reply):  # step 6: target v reads its reply, and gives the input of the chain
        P, read, e, got = s.P, Reader(reply), b"", {}
        for pl in s.places:
            if pl.kind == "loose" and pl.target != v or pl.part and pl.part >> v & 1: continue
            lists = [s.own[id(pl), v] if j == v else read.take(s.list_size(pl)) for j in s.lists(pl)]
            x = got[id(pl)] = read.take(s.sum_size(pl))
            if pl.cut:
                value = unpack(x, pl.n, pl.cut.reply)
                pl.void = np.concatenate([unpack(y, pl.n // pl.cut.group, 1) for y in lists])
            else: value = pl.ring.unpack(b"".join(lists) + x, pl.n)
            if pl.reply is None: pl.reply = value
            need((pl.reply == value).all(), "Test", "views part")
            if pl.kind != "loose" and not pl.part: e += b"".join(lists) + x
        e += b"".join(read.take(64) if v in Z else s.h(i, lambda pl: got[id(pl)]) for i, (Z, _) in enumerate(s.parts))
        if s.verdict: need(s.verdict.test(v, read), "Test", "Verdict")
        if v in s.Z and any(v in s.lists(pl) for pl in s.places):
            need(read.take(32) == xor_all(s.tag(v, l, v) for l in P.guards if l != v), "Test", "seal")
        read.end()
        return e
    def run(s):
        P, s.own = s.P, {}
        sent = {j: s.send(j) for j in P.targets}
        reply = s.coordinate(dict(sent))
        views = {s.take(v, reply[v]) for v in P.targets}
        need(len(views) == 1, "Test", "views part")
        st = H("chain", le(2, s.r) + s.g + views.pop(), "coins")
        P.g.append(st.read(64))
        P.coins = st
        return list(sent.values()), list(reply.values())
