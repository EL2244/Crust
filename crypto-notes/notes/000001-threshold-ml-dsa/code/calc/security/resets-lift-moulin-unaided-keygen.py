"""Unaided Moulin, key generation under copies: a version with a chosen shift, a search over the keys of many copies, and resumptions on fresh strings.

Run: python3 resets-lift-moulin-unaided-keygen.py
Plays three moves of proofs/resets-lift-moulin-unaided.md (sections 2 and 7) on the messages of specs/moulin-unaided.md, sections 3 and 6, at the true q, P and sizes.
Real: nonces, coins, pairwise keys, tosses 1 and 4, echoes, pads, Deal with C9, the conversion with C11, the stored share, and the verifier of FIPS 204.
Ideal: the KEM, the engine's program (one public tie that turns uniform shares into shares of K), its final check, and C6 in each Reveal, whose echoes are one tag.
K is s1 and s2, uniform in [-4, 4], and then uniform values. Wide integers are rounded normals. Tosses 2 and 3, C7, C8 and C10 are left out.
"""
import copy
import hashlib

import numpy as np

from _mldsa65 import Q, apply, expand_a, forges, pack, power2round, report

P, NK, N1, NS = 240 * Q * 2**13 + 1, 5895, 1280, 2816


def flat(x):
    if isinstance(x, np.ndarray):
        return b"a" + x.astype(np.int64).tobytes()
    if isinstance(x, dict):
        return flat(sorted(x.items()))
    if isinstance(x, (list, tuple)):
        return b"".join(len(y).to_bytes(4, "little") + y for y in map(flat, x))
    return x if isinstance(x, bytes) else repr(x).encode()


def prf(size, *parts): return hashlib.shake_256(flat(parts)).digest(size)
def H(*parts): return prf(64, "hash", *parts)
def values(m, count, *parts): return (np.frombuffer(prf(8 * count, *parts), "<u8") % np.uint64(m)).astype(np.int64)
def dot(rows, x, m): return np.array([int(v) % m for v in rows.astype(object).dot(x.astype(object))], np.int64)
def centred(x): return np.where(x % P > P // 2, x % P - P, x % P)
def same(a, b): return flat(a) == flat(b)
def vectors(sid, pieces): return values(P, 6 * NK, "toss", sid, 4, sum(int.from_bytes(x[:64], "little") for x in pieces.values()) % 2**512).reshape(6, NK)
def weights(sid, sd): return np.frombuffer(prf(21 * N1, "weights", sid, sd), np.uint8).astype(np.int64).reshape(21, N1) - 128
def tag(key, name, a, b, dg, x=b""): return prf(32, key, "echo", name, a, b, dg, x)


def low(points, T, m):
    """Points at 0, 1, 2, ... have degree below T if their differences of order T vanish."""
    return not (np.diff(np.array(points), T, axis=0) % m).any()


def at_zero(points, m):
    total = 0
    for i, x in points.items():
        weight = 1
        for j in points:
            weight = weight * j * pow(j - i, -1, m) % m if j != i else weight
        total = total + weight * x.astype(object)
    return (total % m).astype(np.int64)


class Refused(Exception):
    pass


class World:
    """The committee and the ideal parts. bits cuts the pairwise keys for a search."""

    def __init__(w, seed, T, N, bits=256):
        w.rng, w.T, w.S, w.bits, w.kem, w.coins, w.traces = np.random.default_rng(seed), T, list(range(1, N + 1)), bits, {}, {}, {}
        w.dk, w.hk = ({i: w.rng.bytes(64) for i in w.S} for _ in range(2))
        w.ek = {i: H("ek", x) for i, x in w.dk.items()}
        w.task = ("keygen", H("committee", T, w.ek), w.S)

    def encaps(w, ek, seed):
        w.kem[ek, H("ct", ek, seed)] = prf(32, "ss", ek, seed)
        return H("ct", ek, seed), w.kem[ek, H("ct", ek, seed)]

    def decaps(w, dk, ct): return w.kem.get((H("ek", dk), ct)) or prf(32, "reject", dk, ct)

    def shares(w, early):
        """What the upload on this coin key shares: the carrier of K, the masks R with their six blinds, 21 bare masks and the late seed."""
        w.coins[H("upload", early)] = early
        return {name: values(P, count, early, name) for name, count in (("r", NK), ("R", NK + 6), ("mb", 21), ("sd", 12))}

    def truth(w, handles):
        early = [w.coins[handles[j]] for j in w.S]
        out = {name: sum(w.shares(e)[name] for e in early) % P for name in ("r", "R", "mb", "sd")}
        out["K"] = np.concatenate([(values(9, NS, "s", early) - 4) % P, values(P, NK - NS, "rest", early)])
        return out

    def key(w, handles, rho):
        s = centred(w.truth(handles)["K"][:NS])
        return (apply(expand_a(rho), s[:N1].reshape(5, 256)) + s[N1:].reshape(6, 256)) % Q

    def good(w, i, sid):
        paths = sorted(w.traces.get((i, sid), ()), key=len)
        return all(b[:len(a)] == a for a, b in zip(paths, paths[1:]))


class Process:
    """The memory of one party in one session, with the image of its disk. A process that the adversary runs may be given keys toward its peers."""

    def __init__(s, w, i, hk=None):
        s.w, s.i, s.hk, s.consent, s.stored, s.round, s.trace, s.given, s.sid = w, i, hk or w.hk[i], True, None, 0, (), {}, None
        s.peers, s.honest = [j for j in w.S if j != i], hk is None

    def copy(s):
        w, s.w = s.w, None
        c = copy.deepcopy(s)
        s.w = c.w = w
        return c

    def need(s, name, ok):
        if not ok:
            s.round = None
            raise Refused(name)

    def take(s, common, private=None):
        out = getattr(s, "round%d" % s.round)(common, private)
        s.round, s.trace = s.round + 1, s.trace + (H(common, private),)
        if s.sid and s.honest:
            s.w.traces.setdefault((s.i, s.sid), set()).add(s.trace)
        return out

    def view(s, common): s.dg = H("view", s.dg, common)
    def tags(s, name, x=b""): return {j: tag(s.key[j], name, s.i, j, s.dg, x) for j in s.peers}
    def echo(s, name, tags, xs={}): s.need("C4", tags == {j: tag(s.key[j], name, j, s.i, s.dg, xs.get(j, b"")) for j in s.peers})
    def padded(s, x, label): return (x + sum(values(P, len(x), s.key[j], label, min(s.i, j), max(s.i, j), s.dg) * (1 if j > s.i else -1) for j in s.peers)) % P
    def stream(s, a, b): return values(P, NK + 6, s.key[a + b - s.i], "encrypt", s.sid, a, b, "P"), values(Q, N1 + 21, s.key[a + b - s.i], "encrypt", s.sid, a, b, "q")
    def opens(s, k, pieces): s.need("C5", {j: H("commit", s.sid, j, k, x) for j, x in pieces.items()} == {j: c[k] for j, c in s.commits.items()})

    def round0(s, task, string):
        s.need("C1", s.consent and s.stored is None and task == s.w.task)
        s.consent, s.task, s.string, s.nonce = False, task, string, prf(64, s.hk, "nonce", string, task)
        return dict(nonce=s.nonce)

    def round1(s, c, _):
        s.need("C2", c["nonce"][s.i] == s.nonce)
        s.sid = H("sid", s.task, c["nonce"])
        s.dg, s.early = H("view", s.sid, c), prf(64, s.hk, "coins", s.string, s.sid, "early")
        s.own, s.piece = s.w.shares(s.early), {k: prf(128, s.early, "piece", k) for k in (1, 4)}
        s.sent = {j: s.w.encaps(s.w.ek[j], prf(32, s.early, "kem", j)) for j in s.peers}
        s.mine = dict(commit={k: H("commit", s.sid, s.i, k, x) for k, x in s.piece.items()}, upload=H("upload", s.early))
        return dict(s.mine, ct={j: x[0] for j, x in s.sent.items()})

    def round2(s, c, p):
        s.need("C2", all(c[f][s.i] == s.mine[f] for f in s.mine))
        s.commits, s.handles, s.key = c["commit"], c["upload"], dict(s.given)
        for j in set(s.peers) - set(s.given):
            (ct, ss), got = s.sent[j], p["ct"][j]
            ctx = (s.task[1], ct, got) if s.i < j else (s.task[1], got, ct)
            k = int.from_bytes(prf(32, ss, "pair", s.i, j, ctx), "little") ^ int.from_bytes(prf(32, s.w.decaps(s.w.dk[s.i], got), "pair", j, s.i, ctx), "little")
            s.key[j] = (k % 2**s.w.bits).to_bytes(32, "little")
        s.view(c)
        s.wide = np.rint(np.random.default_rng(list(prf(16, s.early, "wide"))).normal(0, 2**36, N1 + 21)).astype(np.int64)
        point = lambda j: [(x + sum(values(m, len(x), s.early, "deal", m, d) * j**d for d in range(1, s.w.T))) % m for x, m in ((s.own["R"], P), (s.wide, Q))]
        s.f = point(s.i)
        return dict(piece=s.piece[1], tag=s.tags("toss-1", s.piece[1]), dealt={j: [(x + y) % m for x, y, m in zip(point(j), s.stream(s.i, j), (P, Q))] for j in s.peers})

    def round3(s, c, p):
        s.need("C2", c["piece"][s.i] == s.piece[1])
        s.echo("toss-1", p["tag"], c["piece"])
        s.opens(1, c["piece"])
        s.view(c)
        for j in s.peers:
            s.f = [(x + y - z) % m for x, y, z, m in zip(s.f, p["dealt"][j], s.stream(j, s.i), (P, Q))]
        return dict(piece=s.piece[4], tag=s.tags("toss-4", s.piece[4]))

    def round4(s, c, p):
        s.need("C2", c["piece"][s.i] == s.piece[4])
        s.echo("toss-4", p["tag"], c["piece"])
        s.opens(4, c["piece"])
        s.view(c)
        s.cv, s.tie = vectors(s.sid, c["piece"]), c["tie"]
        s.K = (s.own["r"] + s.tie * (s.i == 1)) % P
        s.list = (s.f[0][NK:] + dot(s.cv, s.f[0][:NK], P)) % P
        return dict(sums=s.padded(s.own["R"][NK:] + dot(s.cv, s.own["R"][:NK], P), "prep 4"), list=s.list)

    def round5(s, c, _):
        s.need("C2", same(c["list"][s.i], s.list))
        s.need("C9", low([c["sums"]] + [c["list"][j] for j in s.w.S], s.w.T, P))
        s.view(c)
        s.sums = c["sums"]
        return dict(diff=s.padded(s.K - s.own["R"][:NK], "prep 5"))

    def round6(s, c, _):
        s.view(c)
        t, s.diff = s.w.truth(s.handles), c["diff"]
        s.need("C13", same(s.tie, (t["K"] - t["r"]) % P) and same(s.sums, (t["R"][NK:] + dot(s.cv, t["R"][:NK], P)) % P) and same(s.diff, (t["K"] - t["R"][:NK]) % P))
        return dict(tag=s.tags("final"))

    def round7(s, c, p):
        s.echo("final", p["tag"])
        s.view(c)
        return dict(conv=s.padded(np.concatenate([s.K[:N1], s.own["mb"]]) - s.wide, "load"))

    def round8(s, c, _):
        s.view(c)
        s.dq, s.db = centred(c["conv"][:N1]), c["conv"][N1:]
        return dict(sd=s.padded(s.own["sd"], "reveal"))

    def round9(s, c, _):
        s.view(c)
        s.sd, s.cw = c["sd"], weights(s.sid, c["sd"])
        s.dg = H("weights", s.dg, s.cw)
        return dict(tag=s.tags("seed"))

    def round10(s, c, p):
        s.echo("seed", p["tag"])
        s.need("C6", same(s.sd, s.w.truth(s.handles)["sd"]))
        s.view(c)
        s.list = (s.f[1][N1:] + dot(s.cw, s.f[1][:N1], Q)) % Q
        return dict(xi=s.padded(dot(s.cw, s.K[:N1], P) + s.own["mb"] - s.db * (s.i == 1), "reveal"), list=s.list)

    def round11(s, c, _):
        s.need("C2", same(c["list"][s.i], s.list))
        s.view(c)
        s.last = c
        return dict(tag=s.tags("key"))

    def round12(s, c, p):
        s.echo("key", p["tag"])
        t, rho, x = s.w.truth(s.handles), prf(32, "rho", s.sd), s.last
        s.need("C6", same(x["xi"], (dot(s.cw, t["K"][:N1], P) + t["mb"] - s.db) % P) and same(x["t"], s.w.key(s.handles, rho)))
        s.need("C11", low([(centred(x["xi"]) - dot(s.cw, s.dq, Q)) % Q] + [x["list"][j] for j in s.w.S], s.w.T, Q))
        s.view(c)
        s.need("C1", s.stored is None)
        s.stored = dict(name=s.dg, sh=(s.f[0][:NK] + s.diff) % P, sq=(s.f[1][:N1] + s.dq) % Q, pk=rho + pack(power2round(x["t"])[0], 10), keys={j: prf(32, k, "stored", s.sid) for j, k in s.key.items()})
        return dict(tag=s.tags("stored"))


def answer(w, sent, seen):
    """The true reply to a round: lists, sums and handed entries. The tie and t come from the ideal engine."""
    common, private = {}, {i: {} for i in sent}
    for field in next(iter(sent.values())):
        if field in ("ct", "tag", "dealt"):
            for i in sent:
                private[i][field] = {j: m[field][i] for j, m in sent.items() if j != i}
        else:
            common[field] = sum(m[field] for m in sent.values()) % P if field in ("sums", "diff", "conv", "sd", "xi") else {j: m[field] for j, m in sent.items()}
    if "piece" in common and "dealt" not in private[1]:
        common["tie"] = (w.truth(seen["upload"])["K"] - w.truth(seen["upload"])["r"]) % P
    if "xi" in common:
        common["t"] = w.key(seen["upload"], prf(32, "rho", seen["sd"]))
    seen.update(common)
    return common, private


def run(w, ps, sent=None, seen=None, upto=13, change=lambda r, i, private: private):
    """Rounds up to a given one. It gives the last messages, the common values so far, the replies and a copy of each process before each reply."""
    seen, log = {} if seen is None else seen, {}
    sent = sent or {i: p.take(w.task, w.rng.bytes(64)) for i, p in ps.items()}
    for r in range(ps[1].round, upto):
        common, private = answer(w, sent, seen)
        log[r] = {i: (p.copy(), common, private[i]) for i, p in ps.items()}
        sent = {i: p.take(common, change(r, i, private[i])) for i, p in ps.items()}
    return sent, seen, log


def attempt(play):
    try:
        return play(), ""
    except Refused as e:
        return False, ", refused by " + e.args[0]


def shifted(private, shift, cv, cw):
    """The string of one dealer, moved by the shift. With vectors and weights, the blinds move so that both lists stay."""
    d, e = shift
    d = np.concatenate([d, -dot(cv, d, P) if cv is not None else np.zeros(6, np.int64)])
    e = np.concatenate([e, -dot(cw, e, Q) if cw is not None else np.zeros(21, np.int64)])
    x, y = private["dealt"][1]
    return dict(private, dealt={**private["dealt"], 1: [(x + d) % P, (y + e) % Q]})


def version(seed, copied=True, modulo="Pq", fit="Pq"):
    """3 of 5, nobody corrupt. Party 4 gets the string of dealer 1 with a shift that the coordinator chooses: as a copy after the run, or in the run itself."""
    w = World(seed, 3, 5)
    ps = {i: Process(w, i) for i in w.S}
    shift = values(P, NK, "shift", seed) * ("P" in modulo), values(Q, N1, "shift", seed) * ("q" in modulo)
    if not copied:      # toss 4 and the late seed are still closed, so the blinds fit a guess
        guess = vectors(b"", {1: w.rng.bytes(64)}), weights(b"", w.rng.bytes(64))
        run(w, ps, change=lambda r, i, x: shifted(x, shift, *guess) if (r, i) == (3, 4) else x)
        return True
    _, seen, log = run(w, ps)
    sid, c = H("sid", w.task, seen["nonce"]), log[3][4][0]
    cv, cw = vectors(sid, log[4][4][1]["piece"]) if "P" in fit else None, weights(sid, seen["sd"]) if "q" in fit else None
    for r in range(3, 13):
        c.take(log[r][4][1], shifted(log[r][4][2], shift, cv, cw) if r == 3 else log[r][4][2])
    a, b, K = ps[4].stored, c.stored, w.truth(seen["upload"])["K"]
    whole = lambda x: (same(at_zero({2: ps[2].stored["sh"], 3: ps[3].stored["sh"], 4: x["sh"]}, P), K), same(at_zero({2: ps[2].stored["sq"], 3: ps[3].stored["sq"], 4: x["sq"]}, Q), centred(K[:N1]) % Q))
    return [w.good(i, sid) for i in w.S] == [i != 4 for i in w.S] and a["name"] == b["name"] and same([(b["sh"] - a["sh"]) % P, (b["sq"] - a["sq"]) % Q], list(shift)) and whole(a) == (True, True) and whole(b) == (False, False)


def search(seed, copies, bits=20, tries=16000):
    """2 of 3, party 3 corrupt. Party 2 never steps, and the adversary runs a process in its place. Copies of party 1 take one ciphertext each on one digest, and tag one input."""
    w = World(seed, 2, 3, bits)
    ps = {1: Process(w, 1), 2: Process(w, 2, w.rng.bytes(64)), 3: Process(w, 3, w.hk[3])}
    sent, seen, _ = run(w, ps, upto=2)
    common, private = answer(w, sent, seen)
    shown = {}
    for _ in range(copies):
        c = ps[1].copy()
        out = c.take(common, dict(ct={2: w.encaps(w.ek[1], w.rng.bytes(32))[0], 3: private[1]["ct"][3]}))
        shown[out["tag"][2]] = c, out
    sid = H("sid", w.task, seen["nonce"])
    dg = H("view", H("view", sid, dict(nonce=seen["nonce"])), common)
    for tried, k in enumerate(w.rng.choice(2**20, tries, replace=False), 1):
        key = int(k).to_bytes(32, "little")
        if tag(key, "toss-1", 1, 2, dg, out["piece"]) in shown:
            c, out = shown[tag(key, "toss-1", 1, 2, dg, out["piece"])]
            break
    TRIES.append(tried)
    ps[1], ps[2].given, ps[3].given = c, {1: key, 3: bytes(32)}, {2: bytes(32)}
    run(w, ps, {1: out, 2: ps[2].take(common, private[2]), 3: ps[3].take(common, private[3])}, seen)
    s1 = centred(at_zero({j: ps[j].stored["sh"] for j in (2, 3)}, P)[:N1]).reshape(5, 256)
    return w.good(2, sid) and forges(c.stored["pk"], s1, w.rng)


def resumed(seed, copied=True, times=6):
    """2 of 3, nobody corrupt. Each party is copied while it holds its approval, and each copy draws a fresh string."""
    w = World(seed, 2, 3)
    first, made = {i: Process(w, i) for i in w.S}, []
    for _ in range(times):
        ps = {i: p.copy() for i, p in first.items()} if copied else first
        for p in ps.values():
            p.round, p.trace = 0, ()
        run(w, ps, upto=13 if copied else 2)
        made.append((ps[1].sid, ps[1].sent[2][0], ps[1].key[2], ps[1].stored["pk"]) if copied else ())
    return all(len(set(x)) == times for x in zip(*made)) and all(w.good(i, sid) for i, sid in w.traces)


def alone(seed, upto, times=6):
    """Party 1 alone is copied, and the adversary runs processes in the places of 2 and 3, whose keys toward 1 it has to guess."""
    w = World(seed, 2, 3)
    first, made = Process(w, 1), []
    for _ in range(times):
        ps = {1: first.copy(), 2: Process(w, 2, w.rng.bytes(64)), 3: Process(w, 3, w.rng.bytes(64))}
        ps[2].given, ps[3].given = {1: w.rng.bytes(32), 3: bytes(32)}, {1: w.rng.bytes(32), 2: bytes(32)}
        run(w, ps, upto=upto)
        made.append((ps[1].sid, ps[1].sent[2][0], ps[1].key[2]))
    return all(len(set(x)) == times for x in zip(*made)) and all(w.good(i, sid) for i, sid in w.traces)


TRIES = []
for seed in (1, 2, 3):
    for kind, text, play in (
            ("event", "a copy of one receiver, which alone is hit, stores a version under the same name with a chosen shift modulo P and q, and it spoils both sharings", lambda: version(seed)),
            ("control", "the blinds modulo P do not move", lambda: version(seed, fit="q")),
            ("control", "the blinds modulo q do not move", lambda: version(seed, fit="P")),
            ("control", "no copy, a shift modulo P in the run", lambda: version(seed, False, "P")),
            ("control", "no copy, a shift modulo q in the run", lambda: version(seed, False, "q"))):
        got, why = attempt(play)
        report(kind, f"{text}, seed {seed}{why}", got, ("stored", "not stored"))
for seed in (1, 2, 3):
    for kind, text, play in (
            ("event", "256 copies, keys of 20 bits", lambda: search(seed, 256)),
            ("control", "one copy, keys of 20 bits", lambda: search(seed, 1)),
            ("control", "256 copies, keys of 256 bits", lambda: search(seed, 256, 256))):
        got, why = attempt(play)
        report(kind, f"{text}, seed {seed}: {TRIES[-1]} keys tried{why}", got, ("forgery under the key that the copy stored", "no forgery"))
for kind, text, play in (
        ("event", "six resumptions of one party on one approval: six identifiers, ciphertexts and pair keys, and it is not hit", lambda: alone(1, 3)),
        ("control", "the same up to the echo of toss 1, where an identifier starts", lambda: alone(1, 4)),
        ("event", "six resumptions of all three parties on one approval each: six stored public keys as well, and nobody is hit", lambda: resumed(1)),
        ("control", "no copy, a second start", lambda: resumed(1, False))):
    got, why = attempt(play)
    report(kind, text + why, got, ("seen", "stopped"))
