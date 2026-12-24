"""The late-binding form of proofs/rime-wider-adaptive.md, beside controls that drop the test on the set, on the handle or on the own bit, or rule B2.

Run: python3 rime-wider-late-sessions.py   (about half a minute)

1. A toy of one session at 7 of 10, with real hashes, veils, pads and masks on eight coefficients. The rest is ideal or small: an image is a product with a fixed vector and
   holds no noise, a challenge is a number from 1 to 7, the play sets the accept bit, a share does not depend on the set, and no verifier runs.
   variants/late_ramp_inputs.py plays the same moves at full size, up to a stock verifier.
2. A search of all schedules on one tag and one attempt, against Lemma 1 and the step on releases in Corollary 4 (a) and (c). It runs on stages and not on values,
   at T = 5 and f = 2, and the three signers that never fall move as one and accept.
"""
import hashlib
import itertools
import random
import sys
from collections import deque

Q, DIM, BITS, T, RUNS = 8380417, 8, 10, 7, 20
rng, failed = random.Random(1), []
need = lambda ok, what: failed.extend([] if ok else [what])


def H(label, *parts, size=32):
    h = hashlib.shake_256(label.encode())
    for p in parts:
        p = p if isinstance(p, bytes) else repr(p).encode()
        h.update(len(p).to_bytes(4, "little") + p)
    return h.digest(size)


A = [rng.randrange(Q) for _ in range(DIM)]
vec = lambda b, m: [int.from_bytes(b[10 * x:10 * x + 10], "little") % m for x in range(DIM)]
comb = lambda u, v, s, m: [(a + s * b) % m for a, b in zip(u, v)]
total = lambda vs, m: [sum(c) % m for c in zip(*vs)]
cell = lambda y: [(w + (w >> 10)) >> 23 - BITS for w in y]
image = lambda y: [a * x % Q for a, x in zip(A, y)]
pad = lambda j, sd, tag: vec(H("commit-pad", j, sd, tag, size=80), 1 << BITS)
value = lambda key, lb, j, i, bit: H("bits", key, lb, j, i, bit)
near = lambda u, v, d: max(min((a - b) % (1 << BITS), (b - a) % (1 << BITS)) for a, b in zip(u, v)) <= d


def label(S, cms, sm, tag, sds):
    """The opened cells, the challenge and lb. All come from public values."""
    cells = comb(sm, total([pad(j, sds[j], tag) for j in S], 1 << BITS), -1, 1 << BITS)
    c = H("challenge", [a >> BITS - 4 for a in cells])[0] % 7 + 1
    return cells, c, H("label", H("session", S, [cms[j] for j in S], sm, tag, size=64), c, size=64)


class Party:
    """One attempt per session. drop names the tests that this build leaves out. A refusal returns None."""
    def __init__(self, i, keys, drop):
        self.i, self.keys, self.drop, self.x, self.unused = i, keys, drop, [rng.randint(-3, 3) for _ in range(DIM)], set()

    def pairwise(self, v, label, under, S):
        for j in set(S) - {self.i}:
            v = comb(v, vec(H(label, self.keys[frozenset((self.i, j))], under, size=80), Q), 1 if j > self.i else -1, Q)
        return v

    def offer(self):
        hd = H("handle", rng.randbytes(48), size=64)
        self.unused.add(hd)
        return hd

    def commit(self, S, hds):
        if len(set(S)) != T or self.i not in S or (hds[self.i] not in self.unused and "handle" not in self.drop):
            return None
        self.unused.discard(hds[self.i])
        tag, sd, y = H("image", S, [hds[j] for j in S], size=64), rng.randbytes(48), [rng.randint(-500, 500) for _ in range(DIM)]
        sw = comb(cell(self.pairwise(image(y), "veil", tag, S)), pad(self.i, sd, tag), 1, 1 << BITS)
        return dict(S=S, tag=tag, sd=sd, y=y, cm=H("commit", self.i, sd, tag, size=64), sw=sw)

    def reveal(self, st, S, cms, sm):
        if len(set(S)) != T or cms[self.i] != st["cm"] or (S != st["S"] and "set" not in self.drop):
            return None
        st.update(S=S, cms=cms, sum=sm)
        return st["sd"]

    def flag(self, st, sds, bit):
        assert all(H("commit", j, sds[j], st["tag"], size=64) == st["cms"][j] for j in st["S"])
        (st["open"], st["c"], st["lb"]), st["bit"] = label(st["S"], st["cms"], st["sum"], st["tag"], sds), bit
        return {i: value(self.keys[frozenset((self.i, i))], st["lb"], self.i, i, bit) for i in st["S"] if i != self.i}

    def respond(self, st, bits, values):
        if not (bits[self.i] if "own" in self.drop else st["bit"]):
            return None
        if any(not bits[j] or values[j] != value(self.keys[frozenset((self.i, j))], st["lb"], j, self.i, bits[j]) for j in st["S"] if j != self.i):
            return None
        return self.pairwise([(y + st["c"] * x) % Q for y, x in zip(st["y"], self.x)], "mask", st["lb"], st["S"])


def start(drop):
    keys = {frozenset(p): rng.randbytes(32) for p in itertools.combinations(range(1, 11), 2)}
    P, S = {i: Party(i, keys, drop) for i in range(1, 11)}, tuple(range(1, 8))
    hds = {i: P[i].offer() for i in S}
    st = {i: P[i].commit(S, hds) for i in S}
    return keys, P, S, hds, st, {i: st[i]["cm"] for i in S}, total([st[i]["sw"] for i in S], 1 << BITS)


def session(drop, refuses, read):
    """All seven reveal and flag. If 7 refuses, the coordinator claims its bit. A read of the memory of 7 gives its pair keys, and so the values on this bit."""
    keys, P, S, hds, st, cms, sm = start(drop)
    sds = {i: P[i].reveal(st[i], S, cms, sm) for i in S}
    sent = {i: P[i].flag(st[i], sds, int(i != 7 or not refuses)) for i in S}
    cells, _, lb = label(S, cms, sm, H("image", S, [hds[j] for j in S], size=64), sds)
    if read:
        sent[7] = {i: value(keys[frozenset((7, i))], lb, 7, i, 1) for i in S[:-1]}
    got = [i for i in S if P[i].respond(st[i], dict.fromkeys(S, 1), {j: sent[j][i] for j in S if j != i}) is not None]
    return f"{len(got)} respond" + (", and the opened cells are those of the summed image" if len(got) == T and near(cells, cell(image(total([st[i]["y"] for i in S], Q))), T) else "")


def swap(drop):
    """Party 7 reveals. The others are sent a set with corrupt 8, whose part is the cell of 7. The play ends at the release."""
    keys, P, S, hds, st, cms, sm = start(drop)
    tag, sd7, sd8, S2 = H("image", S, [hds[j] for j in S], size=64), P[7].reveal(st[7], S, cms, sm), rng.randbytes(48), S[:-1] + (8,)
    cms[8] = H("commit", 8, sd8, tag, size=64)
    sm = comb(comb(sm, pad(7, sd7, tag), -1, 1 << BITS), pad(8, sd8, tag), 1, 1 << BITS)
    sds = {i: P[i].reveal(st[i], S2, cms, sm) for i in S[:-1]} | {8: sd8}
    if None in sds.values():
        return "refused at Reveal"
    lb = label(S2, cms, sm, tag, sds)[2]
    sent = {i: P[i].flag(st[i], sds, 1) for i in S[:-1]} | {8: {i: value(keys[frozenset((8, i))], lb, 8, i, 1) for i in S[:-1]}}
    z = total([P[i].respond(st[i], dict.fromkeys(S2, 1), {j: sent[j][i] for j in S2 if j != i}) for i in S[:-1]] + [P[8].pairwise([0] * DIM, "mask", lb, S2)], Q)
    bare = z == total([[y + st[i]["c"] * x for y, x in zip(st[i]["y"], P[i].x)] for i in S[:-1]], Q)
    return "released, on the image of the nonces of 1 to 7" if bare and near(st[1]["open"], cell(image(total([st[i]["y"] for i in S], Q))), T) else "no release"


def twice(drop):
    """Party 7 is asked to commit a second time on the same list of handles, and each state is asked to reveal."""
    keys, P, S, hds, st, cms, sm = start(drop)
    P[7].offer()
    a, b = st[7], P[7].commit(S, hds)
    if b is None:
        return "refused at Commit"
    tag = H("image", S, [hds[j] for j in S], size=64)
    cells = [comb(s["sw"], pad(7, P[7].reveal(s, S, cms | {7: s["cm"]}, sm), tag), -1, 1 << BITS) for s in (a, b)]
    return "the difference of two single images shows" if near(comb(*cells, -1, 1 << BITS), cell(image(comb(a["y"], b["y"], -1, Q))), 2) else "hidden"


print(f"1. The toy, {RUNS} runs each")
for what, run, want in (
        ("an honest session", lambda: session((), False, False), "7 respond, and the opened cells are those of the summed image"),
        ("a corrupt party swapped in at Reveal", lambda: swap(()), "refused at Reveal"),
        ("   control: Reveal takes a new set", lambda: swap(("set",)), "released, on the image of the nonces of 1 to 7"),
        ("a second Commit on one list", lambda: twice(()), "refused at Commit"),
        ("   control: Commit does not test its handle", lambda: twice(("handle",)), "the difference of two single images shows"),
        ("party 7 refuses, and the coordinator claims its bit", lambda: session((), True, False), "0 respond"),
        ("   control: the memory of 7 is read, with no control of it", lambda: session((), True, True), "6 respond"),
        ("   the own bit is read from the request", lambda: session(("own",), True, False), "1 respond")):
    got = {run() for _ in range(RUNS)}
    print(f"   {what}: {'; '.join(sorted(got))}")
    need(got == {want}, what)

# 2. T = 5 and f = 2. L stands for three signers that never fall, 4 and 5 complete the set of the tag, and 6 lies outside it.
# A session is a set, the places that list the true digest, and a name for the message. A stage is 0 committed, 1 revealed,
# 2 flagged, 3 responded, 4 dropped before Flag or 5 dropped after it. A label is fixed by the session.
# Each party has one state, and each digest that is not the true one has its preimage in time.
TAG = "L45"


def search(falls, b2=True, keep=True, own=True, first="", lemma=False, opens=False):
    """The number of states seen, and the first schedule with a release that is waived or lies on no open tag (with lemma: that breaks Lemma 1).
    With opens only releases on an open tag count, so that the signer who is left out has revealed."""
    sessions = [(S, R, "a") for S in ([TAG] if keep else [TAG, "L46", "L56"]) for n in (1, 2, 3) for R in itertools.combinations(S.replace("6", ""), n)] + [(TAG, tuple(TAG), "b")]
    count = 0
    for b4, b5 in itertools.product((0, 1), repeat=2):
        bit, init = {"L": 1, "4": b4, "5": b5}, (((0, None),) * 3, frozenset(first), None)
        seen, todo = {init}, deque([(init, ())])
        while todo:
            (ps, C, opened), trace = todo.popleft()
            d, count = dict(zip(TAG, ps)), count + 1
            for s in {s for g, s in ps if g == 3}:
                if all(d[p] == (3, s) for p in s[0] if p not in C):
                    waived = opened is None or any(d[p][1] != s or not bit[p] for p in opened)
                    named = opened is not None and any(p in C and (d[p][1] != s or not bit[p]) for p in opened)
                    if (opened or not opens) and ((opened is None or waived != named) if lemma else waived):
                        return count, " ".join(trace) + f" (bits {b4}, {b5})"
            steps = []
            for p in (p for p in TAG if p not in C):
                g, s = d[p]
                if g == 0:
                    steps += [(p, 1, x, f"{p}:reveal({x[0]},{''.join(x[1])},{x[2]})") for x in sessions if p in x[1]]
                if g == 1 and all(j in C or d[j][1] for j in s[1]):
                    steps.append((p, 2, s, f"{p}:flag"))
                if g == 2 and (bit[p] or not own) and (not b2 or all(j in C or (j in d and d[j][1] == s and d[j][0] in (2, 3, 5) and bit[j]) for j in s[0] if j != p)):
                    steps.append((p, 3, s, f"{p}:respond"))
                if g in (1, 2):
                    steps.append((p, g + 3, s, f"{p}:drop"))
            nxt = [(tuple((g, s) if x == p else d[x] for x in TAG), C, a) for p, g, s, a in steps]
            for j in (j for j in "456" if j not in C and len(C) < 2 and falls):
                if falls == "any" or not any(p != j and p not in C and d[p][0] in (1, 2) and j in d[p][1][0] for p in TAG):
                    nxt.append((ps, C | {j}, f"{j}:falls"))
            for ps2, C2, a in nxt:
                H_ = tuple(p for p, x in zip(TAG, ps2) if p not in C2)
                state = (ps2, C2, opened or (H_ if all(x[1] for p, x in zip(TAG, ps2) if p not in C2) else None))
                if state not in seen:
                    seen.add(state)
                    todo.append((state, trace + (a,)))
    return count, None


print("2. All schedules: states seen; the first that fails")
for what, runs, bad in (
        ("Lemma 1, any falls, with B2 and without", [dict(falls="any", lemma=True, b2=b) for b in (True, False)], False),
        ("   control: Reveal takes a new set", [dict(falls="any", lemma=True, keep=False, opens=True)], True),
        ("   control: no B2, and the own bit is read from the request", [dict(falls="any", lemma=True, b2=False, own=False)], True),
        ("   with B2, and the own bit is read from the request", [dict(falls="any", lemma=True, own=False)], False),
        ("no waived release if all falls are quiet (Corollary 4 (a))", [dict(falls="quiet")], False),
        ("   control: any falls", [dict(falls="any")], True),
        ("   control: no B2", [dict(falls="quiet", b2=False)], True),
        ("   control: Reveal takes a new set", [dict(falls="quiet", keep=False, opens=True)], True),
        ("no waived release if all falls come first, with B2 and without (Corollary 4 (c))",
         [dict(falls=None, b2=b, first=c) for b in (True, False) for n in (0, 1, 2) for c in itertools.combinations("456", n)], False),
        ("   control: Reveal takes a new set", [dict(falls=None, keep=False, first="6", opens=True)], True)):
    got = [search(**r) for r in runs]
    hit = next((t for n, t in got if t), None)
    print(f"   {what}: {sum(n for n, t in got):,}; {hit or 'none'}")
    need(bool(hit) == bad, what)
print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
sys.exit(bool(failed))
