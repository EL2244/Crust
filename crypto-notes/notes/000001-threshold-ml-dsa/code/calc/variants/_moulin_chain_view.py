"""Settings, lists, views and the ideal runs for moulin_chain_inputs.py, with the tests of Table A on blocks."""
from collections import defaultdict
from functools import lru_cache

from _inputs_kit import *

E, D = 8, 2      # blocks in an epoch; the gap


def sizes(lines): N = len(lines); T = N - (N - 1) // 3; return T, (T - 1) // 2
def at(c, x): return sum((v * pow(x, k, PRIME) for k, v in enumerate(c)), Lin())
def tr_of(pk): return H("tr", pk)
@lru_cache(None)
def dsc(desc): return H(desc)
def framed(setting, h, d): return (0, setting["chain"] + setting["gen"], h.to_bytes(8, "little") + d)
def due(setting, h): return h >= setting["launch"] * E and (h % E == E - 1 or bool(setting["step"]) and h % setting["step"] == 0)


def base(ok):
    """A test with no name of its own, whose refusal is filed as base. No row drops the call, but some rows change what it compares, such as a count or a list of keys."""
    if not ok:
        raise Refused("base")


def coefficients(pts):
    out = [Lin()] * len(pts)
    for a, v in pts.items():
        c, w = [1], 1
        for b in pts:
            if a != b:
                c, w = [(x - b * y) % PRIME for x, y in zip([0] + c, c + [0])], w * (a - b) % PRIME
        out = [o + v * (x * pow(w, -1, PRIME)) for o, x in zip(out, c)]
    return out


class Viewer(Party):
    """Holds a setting and a view. A line is (name, KEM key, link key, vote key), and a description is (hash of the setting, lines)."""

    def __init__(s, net, name, setting):
        super().__init__(net, name)
        s.setting, s.sid, s.view, s.tr = setting, H(setting), {}, None

    def lasts(s): return sorted(h for h, b in s.view.items() if (h == 0 or h % E == E - 1 if s.keeps("last blocks by height") else b["voters"]))
    def height(s): return max(s.view, default=-1)

    def committee(s, lines):
        keys = [l[1] for l in lines if l[1]]
        return not s.keeps("a committee") or 4 <= len(lines) <= 128 and len(set(keys)) == len(keys) and len({l[0] for l in lines}) == len(lines)

    def votes(s):
        """For each list that counts and has voted, the last block from which it has."""
        out, was = {}, None
        for h in s.lasts():
            v = s.view[h]["voters"]
            if v != was and s.committee(v) and ((s.sid, v) not in out or not s.keeps("first vote")):
                out[s.sid, v] = h
            was = v
        return out

    def named(s): return {(s.sid, s.view[h][k]) for h in s.lasts() for k in ("voters", "next") if s.committee(s.view[h][k])}

    def first(s):
        b = s.view.get(max(s.setting["launch"] * E - 1, 0))
        if b is None and not s.keeps("the launch"):
            b = s.view[s.lasts()[-1]]
        return b and s.committee(b["voters"]) and (s.sid, b["voters"]) or None

    def coming(s):
        """The newest next committee that counts."""
        seen, was, out = set(), None, None
        for h in s.lasts():
            v, n = s.view[h]["voters"], s.view[h]["next"]
            fresh = v == was and fresh or v not in seen
            seen, was = seen | {v}, v
            if s.committee(n) and (n not in seen or n == v and fresh or not s.keeps("no return as next")):
                out = (s.sid, n)
        return out

    def target(s): return s.coming() if s.tr else s.first()

    def put(s, b, h=None):
        h = b["height"] if h is None else h
        s.need(genesis_digest=h > 0 or H(b) == s.setting["gen"], no_gap=all(x in s.view for x in [0] * (h > 0) + list(range(E - 1, h, E))))
        s.view.setdefault(h, b)
        return True

    @step("block")
    def from_node(s, block): return s.put(block)

    @step("block", "votes", "digest?", "keys?")
    def from_peer(s, block, votes, digest=None, keys=None):
        h = block["height"]
        if h > 0:
            below = [x for x in s.lasts() if x < h]
            base(below)
            lines = s.view[below[-1]]["voters"]
            key = {l[0]: l[3] for l in lines} if s.keeps("voters from the view") or keys is None else keys
            d = H(block) if s.keeps("digest of a block") or digest is None else digest
            kinds = ["finalize"] if s.keeps("votes that finalize") else ["finalize", "notarize"]
            good = [n for n, sig in votes if n in key and any(s.net.valid(key[n], sig, k, s.setting["gen"], h, d) for k in kinds)]
            count = len(set(good) if s.keeps("distinct voters") else good)
            base(count > 0)
            s.need(quorum_of_votes=count >= sizes(lines)[0])
        return s.put(block)

    @step("block", "child", "height?")
    def older(s, block, child, height=None):
        base(child in s.view)
        s.need(parent_digest=s.view[child]["parent"] == H(block))
        return s.put(block, child - 1 if s.keeps("height from the bytes") or height is None else height)


class Ideal:
    """Key generation, resharing and signing as sections 2 to 5 of specs/moulin-majority-ahead.md give them. A run ends only if each number whose KEM key the adversary lacks has taken the task. Points and rows travel under pads from ciphertexts to the listed keys."""

    def __init__(I, net): I.net, I.joined, I.out, I.keys, I.sharings, I.said, I.approved = net, defaultdict(dict), {}, {}, {}, set(), defaultdict(dict); I.made = {}
    def theirs(I, line): return line[1] is not None and I.net.sks.get(line[1]) in I.net.close()

    def seal(I, ek, values):
        ct, ss = I.net.encaps(ek, I.net.rng.bytes(32))
        return I.net.show((ct, tuple(v + p for v, p in zip(values, I.net.stream(ss, len(values), "pad")))))

    def whole(I, rid, task):
        inv = task["inv"]
        return all(1 <= j <= len(inv[side][1]) and ((side, j) in I.joined[rid] or I.theirs(inv[side][1][j - 1])) for side, S in (("old", task["S"]), ("new", task["S2"])) for j in S)

    def finish(I, task, fake=None):
        """fake is the value that a move shares if no honest old party takes part. The public key of a move always comes from the task."""
        rid, inv, net = H(task), task["inv"], I.net
        if rid in I.out or not I.whole(rid, task):
            return None
        hid = net.rng.bytes(32)
        if inv["kind"] == "keygen":
            sk, pk = net.pair("sig")
            c = [net.secret(1)[0], *net.stream(hid, sizes(inv["old"][1])[1], "share")]
            I.keys[pk] = (sk, c[0])
            I.sharings[rid] = dict(secret=c[0], pk=pk, M=None)
            I.out[rid] = {j: dict(name=rid, pk=pk, point=at(c, j)) for j in task["S"]}
            [I.seal(inv["old"][1][j - 1][1], [at(c, j)]) for j in task["S"]]
        elif inv["kind"] == "move":
            held = [x for (side, j), x in I.joined[rid].items() if side == "old" and not I.theirs(inv["old"][1][j - 1])]
            if not held:
                net.tell(hid)
            secret = I.sharings[held[0]]["secret"] if held else Lin(fake)
            sheet, rows = I.rows(hid, rid, inv, task["S2"], task["pk"], secret)
            I.out[rid] = {j: dict(sheet=sheet, row=rows[j]) for j in task["S2"]}
            [I.seal(inv["new"][1][j - 1][1], rows[j]) for j in task["S2"]]
        else:
            I.out[rid] = {}
        return I.out[rid]

    def rows(I, hid, rid, inv, S2, pk, secret):
        lines = inv["new"][1]
        f = sizes(lines)[1]
        x = I.net.stream(hid, (f + 1) ** 2, "M")
        M = [[x[min(a, b) * (f + 1) + max(a, b)] for b in range(f + 1)] for a in range(f + 1)]
        rows = {j: tuple(at([M[a][b] for a in range(f + 1)], j) for b in range(f + 1)) for j in range(1, len(lines) + 1)}
        sheet = dict(rid=rid, old=inv["old"], new=inv["new"], S2=S2, pk=pk, offset=I.net.show(secret - M[0][0]),
                     hashes={(j, u): H("cell", at(rows[j], u)) for j in S2 for u in rows if u != j})
        I.sharings[H(sheet)], I.made[rid] = dict(secret=secret, pk=pk, M=rows), rows
        return sheet, rows

    def true(I, name, j, kept):
        x = I.sharings.get(name)
        return bool(x and H(kept["sheet"]) == name and x["pk"] in I.keys and x["secret"] == I.keys[x["pk"]][1] and x["M"].get(j) == kept["row"])

    def sign(I, task, M):
        rid, inv = H(task), task["inv"]
        x = I.sharings.get(inv["name"])
        agreed = all(I.approved[rid].get(j) == M or I.theirs(inv["old"][1][j - 1]) for j in task["S"])
        if rid in I.out and agreed and x and x["pk"] in I.keys and x["secret"] == I.keys[x["pk"]][1]:
            return I.net.sign(I.keys[x["pk"]][0], M)
