"""Opened sums on the key on small groups, as messages between parties (proofs/glaze-menu.md, section 3).

Run: python3 glaze_menu_sharing_toy.py   (about five minutes)
1. It changes the parties of _group_keys_parties.py where the sums change them, at 4 of 6 and 5 of 8, with their ideal parts, among them the key check. Sums are exact linear forms,
which show more than their bytes (glaze_menu_sharing_bytes.py plays the moves on the key with bytes). There is one kind for each size, the largest is kept, numbers and weights
are those of this file, seeds are not chained, and no party tests (O) on its numbers. Each play must fail under all rules and work with the rule of its row dropped.
Rules whose rows stand only in group_keys_inputs.py are left to it. 2. At 17 of 25 a dealt key on groups of five has copies, sums and bytes at full size, with rounded normal values
for the samplers. Its rests meet the computed variance, which they miss with no sums. It signs for the stock ML-DSA-65 verifier under an ideal coin, and one signer answers for the whole key.
"""
import sys
from itertools import combinations
from math import comb

import _group_keys_parties as P
from _group_keys_parties import *

Forms.rows.update({9: (5, 8, 4, 5), 10: (5, 8, 4, 8), 11: (5, 8, 4, 6)})
R, plain_rest, plain_body, plain_read = P.Reader, P.Reader.rest, P.Reader.body, P.Reader.read


def coded(net, m, h, d, build=""):
    """The numbers c of a build for sets of d parties."""
    c = {z: 1 for z in range(d + 1, (h if net.on("no windows") else m) + 1)}
    return c | {d: -sum(comb(m - d, z - d) for z in c) + (build == "c")}


def digest(net, m, h, build=""): return H("numbers", [coded(net, m, h, d, build) for d in range(1, min(4, h))])      # the part of cd on the numbers c


def numbers(s, d):
    c = coded(s.net, s.m, s.h, d, s.build)
    return s.d.get("c", {}).get(d, c) if not s.keeps("own c") else c


def read(s, d, version=None):
    plain_read(s, d, version)
    s.need(c_in_cd=d["cd_c"] == digest(s.net, s.m, s.h, s.build))
    s.top = min(3, s.h - 1)


def total(s, i, Q):
    """The sum for the set Q, which holds i."""
    c, rest = numbers(s, len(Q)), [j for j in range(s.N) if j not in Q]
    sets = [tuple(sorted(Q + x)) for z in c if z < max(c) or s.net.on("all supersets") for x in combinations(rest, z - len(Q))]
    if getattr(s, "slip", None) in sets and len(Q) == 1:      # a passing fault leaves one term out, once
        sets.remove(s.slip)
        s.slip = None
    return sum(s.copy(i, Z, W) * c[len(Z)] for Z in sets for W in s.windows(Z) if set(Q) <= set(W))


def sender(s, Q): return Q[sum(Q) % len(Q)]
def sent(s): return [Q for d in range(1, s.top) for Q in combinations(range(s.N), d)]
def kept(s, i): return {Q: s.sum(i, Q) for d in range(1, s.top + 1) for Q in combinations(range(s.N), d) if i in Q}
def foreign(x, i): return {Q: y for Q, y in x.items() if i not in Q}


def rest(s, i, S, row, size=None):
    w = lambda Q: s.told or 1 + len(S) + 2 * (i in Q) + 5 * len(set(Q) & set(S)) + 11 * len(Q)
    return plain_rest(s, i, S, row, size) - sum(x * w(Q) for Q, x in (foreign(s.list, i) | s.kept[i]).items()) if s.list is not None else plain_rest(s, i, S, row, size)


def body(s, i, kid, share): return plain_body(s, i, kid, share) | dict(sums=H("sums", foreign(s.list, i)), kept=s.kept[i])
R.read, R.sum, R.sender, R.sent, R.own, R.rest, R.body, R.told, R.list = read, total, sender, sent, kept, rest, body, 0, None


class Summed(Run):
    @step("every", "parts")
    def three(s, every, parts):
        s.turn(3)
        s.base(len(every) == s.N, sorted(parts) == s.others, *(s.opens(l, x[0], 0) == s.cms[l] for l, x in enumerate(every)))
        if s.keeps("sums after same"):
            s.need(same=all(parts[j] == s.same(j, s.i, s.out[j]) for j in s.others))
        s.salt, s.third, s.at = flow(64, "toss", s.sid, [x[0] for x in every])[32:], (every, parts), 3.5
        s.slip = s.bend.get("slip")
        s.kept = {s.i: s.own(s.i)}
        s.need(bytes_twice=lambda: H(s.own(s.i)) == H(s.kept[s.i]))
        return ({Q: s.kept[s.i][Q] + s.bend.get("sum", 0) for Q in s.sent() if s.sender(Q) == s.i},), {}

    @step("every", "parts")
    def mid(s, every, parts):
        s.turn(3.5)
        got = foreign({Q: x for y in every for Q, x in y[0].items()}, s.i)
        s.base(sorted(got) == sorted(foreign(dict.fromkeys(s.sent()), s.i)), *(len(x) == s.a.n1 + s.a.n2 for x in got.values()))
        s.got, s.list, s.at = got, (got if s.keeps("check after sums") else None), 3
        out = Run.three.__wrapped__(s, *s.third)
        s.list = got
        return out

    def agree(s, i, j, e):
        """It also hashes the sums that i sent for the sets without j. A cheater hashes what it has sent to j."""
        places = [Q for Q in s.sent() if s.sender(Q) == i and j not in Q] if s.net.on("sums in agree") else []
        more = s.bend.get("sum", 0) + s.bend.get("split", 0) * (j + 1)
        return H(Run.agree(s, i, j, e), [s.kept[i][Q] + more if i == s.i else s.got[Q] for Q in places])

    def store(s, t, more):
        out = Run.store(s, t, more)
        if s.keeps("step 13 writes the list") or s.corrupt:
            s.host.disk["list", s.kid, s.i] = wire(s.got)
        return out


class Holder(Host):
    @step("row", "set", "sums?", "kept?", "weight?")
    def keys(s, row, set, sums=None, kept=None, weight=None):
        x = s.held(s.disk, ("string", s.kid, s.i))["string"]["body"]
        sums = s.held(s.disk, ("list", s.kid, s.i)) if sums is None else sums
        s.need(digest_of_sums=H("sums", sums) == x["sums"])
        s.list, s.kept = sums, {s.i: x["kept"] if s.keeps("kept from the store") or kept is None else kept}
        s.told = 0 if s.keeps("weights on sums") else weight or 0
        seen = {v for v in s.net.verdicts}
        out = Host.keys.__wrapped__(s, row, set)
        s.net.fresh = getattr(s.net, "fresh", 0) + (not s.corrupt and s.net.verdicts[-1] not in seen)
        return out


class Many(Group):
    def __init__(g, net, rows, *a, **change):
        T, N, h = net.table.rows[rows[0]]["cls"]
        super().__init__(net, rows, *a, cd_c=digest(net, N - T + 1, h), **change)

    def go(g, first, hook=None, last=None):
        for no, name in enumerate(("two", "three", "mid", "four", "five"), start=2):
            if None in g.sent[-1]:
                return False
            g.sent.append([g.net.show(getattr(g.runs[j], name)(**dict(zip(("every", "parts"), (hook or (lambda no, j, *x: x))(name, j, *g.reply(no, j)))))) for j in g.all])
        return g.finish()

    def file(g, j): return foreign({Q: x for y in g.sent[2] for Q, x in y[0][0].items()}, j)      # the sums as their senders sent them


P.Run, P.Host = Summed, Holder
TRIPLES, FOURS, FIVE = ((3,), (1, 3, 5)), ((9,), (0, 2, 4, 6)), ((5,), (0, 2, 4, 6))      # FIVE has sets with several windows
def each(body, *where, **more): return [lambda net, x=x: body(net, *x, **more) for x in where or (TRIPLES, FOURS, FIVE)]
def sign_all(g, told=lambda j: {}): return [g.sign(g.d["rows"][0], S) for S in list(combinations(g.all, g.T))[::5] if g.keys(g.d["rows"][0], S, {j: told(j) for j in S})]
def made(g, **k): return g.generate(**k) and ([p.restart() for p in g.p], g.load())[1]


def shows(net, rows, C, builds={}, slip=False, **change):
    g = Many(net, rows, C, builds=builds, **change)
    return made(g, **(dict(bends={g.good[0]: dict(slip=tuple(g.good[:2]))}) if slip else {})) and bool(sign_all(g)) and g.shows(True)


def relay(net, rows, C, lost=False):
    """No party is corrupt. The coordinator moves the lists, and True says that a key stands, signs on the lists of the disks and refuses the sent ones.
    Or it hands out no list after the restart, and True says that no set signs before it returns the sent lists, and that all sign then."""
    g = Many(net, rows)
    move = lambda name, j, every, parts: ([({Q: x + 1 for Q, x in y[0].items()},) for y in every] if name == "mid" and lost else every, parts)
    signs = lambda *told: (lambda x: bool(x) and None not in x)(sign_all(g, *told))
    true = lambda j: dict(sums=g.file(j))
    return made(g, hook=move) and (signs() and not sign_all(g, true) if lost else not sign_all(g) and signs(true))


def unseen(net, rows, C, told=None):
    """A verdict of Keys on a rest that no check has read."""
    g = Many(net, rows, C)
    if not made(g):
        return False
    moved = lambda j: {Q: y + 1 for Q, y in g.file(j).items()}
    zeros = lambda j: {Q: g.a.zeros(g.a.n1 + g.a.n2) for d in range(1, min(4, g.h)) for Q in combinations(g.all, d) if j in Q}
    sign_all(g, lambda j: {} if told is None else dict(sums=moved(j)) if told == "sums" else dict(kept=zeros(j)) if told == "kept" else dict(weight=7))
    return getattr(net, "fresh", 0) > 0


def swapped(net, rows, C):
    """The coordinator puts parcels of its own between honest parties, so that their sums would show their own copies."""
    g = Many(net, rows, C)

    def hook(name, j, every, parts):
        if name == "two" and j in g.good:
            for l in set(parts) & set(g.good):
                net.tell(coins := net.rng.bytes(32))
                ct, ss = net.encaps(g.d["keys"][j][1], coins)
                box = [xor(ZERO, net.F(ss, "pad", g.did, l, j, every[l], ct, U)) for U in g.runs[j].between(l, j)]
                parts[l] = ct, box, H("tag", g.did, l, j, every[l], (ct, ss), box)
        return every, parts
    return g.generate(hook=hook)


def honest(rows, C, lie=False):
    def run(net):
        g = Many(net, rows, C)
        split = lambda name, j, every, parts: ([({Q: x + (j + 1) * (l in C) for Q, x in y[0].items()},) for l, y in enumerate(every)] if name == "mid" else every, parts)
        ok = made(g, **(dict(bends={c: dict(sum=3, split=1) for c in C}, hook=split) if lie else {}))
        [p.restart() for p in g.p]
        todo = [(r, S) for r in rows for S in list(combinations(g.all, net.table.rows[r]["size"]))[::3]]
        signed = ok and g.load() and all(g.keys(r, S) and g.sign(r, S) is not None for r, S in todo)
        return signed and not (net.refused or g.barred(range(g.T)) or g.shows(True) or g.shows() or g.over() or getattr(net, "fresh", 0))
    return run


TABLE = (("own c", "the numbers c from the own code; a description names others, and the key shows beside the offsets", each(shows, c={1: {1: 1, 2: 1}})),
         ("c in cd", "cd holds the numbers c; a build with other numbers shows the key beside the offsets", each(shows, builds={0: "c"}, *(((3,), (1, 3, 5)), ((9,), (1, 2, 4, 6))))),
         ("all supersets", "a sum reads all sets that hold P, up to h; else the key shows beside the offsets", each(shows)),
         ("no windows", "a sum reads no set of over h parties; else the key shows beside the offsets", each(shows, FIVE)),
         ("check after sums", "the check reads the sums that the run took; else Keys gives a verdict on a rest that no check read", each(unseen)),
         ("bytes twice", "sums are formed twice before they leave; a passing fault shows the key beside the offsets", each(shows, slip=True)),
         ("sums in agree", "agree hashes the sent sums; else a key stands on lists that no party sent, and the true list fails each digest", each(relay, lost=True)),
         ("step 13 writes the list", "step 13 writes the list; else no set signs until the coordinator returns it", each(relay)),
         ("digest of sums", "the digest of the sums in the own string; else Keys gives a verdict on a rest that no check read", each(unseen, told="sums")),
         ("kept from the store", "kept sums from the own string; the same", each(unseen, told="kept")),
         ("weights on sums", "weights on sums from the own code; the same", each(unseen, told="weight")))
IDLE = (("sums after same", "(G4) before the sums leave", each(swapped)), ("sums after same, same", "(G4), beside the root in agree", each(swapped)))
HONEST = [honest(*x) for x in (((3, 4), (1, 3, 5)), ((9, 10, 11), (0, 2, 4, 6)), ((5,), (1, 2, 5, 7)), ((9, 11), (0, 1, 2, 3)), ((3,), (0, 2, 4)),
                                ((3, 4), (1, 3, 5), True), ((9, 11), (0, 2, 4, 6), True), ((5,), (0, 2, 4, 6), True))]


def full(plan):
    """A dealt key on groups of five with kept sums. It gives the variance of rests over the computed one, with and without sums, for each size of set, and the signatures that verify."""
    import _glaze_sized as sized
    from _glaze_menu_sharing import WBITS, Opened
    from _sized_real import ML, P1, UNIT, Real
    k, rho, by = Opened(5, "17", "kept"), np.repeat([5.141, 1.702], [1280, 1536]), {r.no: r for r in sized.ROWS}
    copy = lambda Z, W: np.rint(rng_of("copy", Z, W).standard_normal(2816) * rho * 32 * float(k.alpha[len(Z)]) ** 0.5)
    sums = {(v, Q): 0 for v, (d, _) in enumerate(k.sums) for Q in combinations(range(25), d)}
    for Z in (Z for z in range(1, 6) for Z in combinations(range(25), z)):
        x = copy(Z, Z)
        for v, (d, _) in enumerate(k.sums):
            for Q in combinations(Z, d):
                sums[v, Q] = sums[v, Q] + k.c[v][len(Z) - d] * x
    step = [np.repeat([k.step(v, 5.141), k.step(v, 1.702)], [1280, 1536]) for v in range(len(k.sums))]
    sums = {a: np.clip(np.rint(x / step[a[0]]), -127, 127) for a, x in sums.items()}
    parts = [np.floor((copy((i,), (i,)) / 32 + rng_of("psi", i).standard_normal(2816) * 9 * 8 ** 0.5) / 9 + 0.5).astype(np.int64) for i in range(25)]
    key, ratios, signed = sum(parts), {}, []
    for no, count in plan:
        r = by[no]
        row = dict(fmt=65, size=r.signers, T=17, N=25, dev=(r.dev1, r.dev2, r.dev0), m1=r.m1, rho=(5.141, 1.702), B=r.big_b, D0=r.d0 / 1e4)
        for turn in range(count):
            S = tuple(sorted(rng_of("set", no, turn).permutation(25)[:r.signers].tolist()))
            w, on, out = k.weights(len(S)), k.on(len(S)), {}
            for i in S:
                x = sum(float(g) * copy(Z, W) / 32 for (Z, W), g in k.rest(i, S, w).items())
                kind = lambda v, Q: (v, int(i in Q), len(set(Q) & set(S) - {i}), len(set(Q) - set(S)))
                y = x - rho * sum(on.get(kind(*a), 0) * b for a, b in sums.items()) / 2 ** WBITS
                ratios.setdefault(len(S), []).append([((z / rho) ** 2).mean() / k.variance(len(S)) for z in (y, x)])
                out[i, S] = (key * 2520 * (i == S[0]), np.rint(y * 2520) / 2520)
            a = Real(None, row, [S])
            a.deal = lambda rng, out=out: (key, 2520, out)
            pub, _ = a.make(0, None)
            mu, at = a.digest(pub, b"m"), 0
            while True:
                at += 1
                ys = {i: a.nonce(pub, a.out[i, S][0], (no, turn, at, i), (no, turn, at, i, 1), True) for i in S}
                pick = a.steer(pub, row, mu, sum(y[1] for y in ys.values()) % 2048)
                if pick is None or not a.fit(row, pick[1]):
                    continue
                v = sum(a.score(a.out[i, S][0], (no, turn, at, i), pick[1]) for i in S) + a.coin(int.from_bytes(H("coin", no, turn, at), "little"))
                if 0 <= v - UNIT * r.level / 1000 < UNIT * 3.5 and a.combine(pub, row, pick, [a.respond(ys[i][0], pick[1], a.out[i, S][1], 0) for i in S], b"m"):
                    break
            signed += a.taken
    return [np.mean(x, 0) for x in ratios.values()], signed


if __name__ == "__main__":
    import group_keys_inputs as first
    named = lambda *tables: {r for rows in tables for x in rows for r in x[0].split(", ")}
    bad, left = [], named(first.ROUNDS, first.STORE, first.TIES, first.IDLE) - named(TABLE, IDLE)
    def check(name, holds): print(("ok   " if holds else "FAIL ") + name, flush=True); bad.extend([] if holds else [name])
    class Some(set):
        def add(s, x): return None if x in left else super().add(x)
    class Here(World):
        def __init__(n, *a): super().__init__(*a); n.met = Some()
    controls(check, TABLE, IDLE, HONEST, Here)
    if "small" not in sys.argv:
        (few, many), signed = full(((49, 2), (50, 4)))
        check("17 of 25 on groups of five: rests of 17 signers have %.3f of the computed variance and %.3f with no sums, and rests of 25 have %.3f and %.3f; %d of %d signatures by 17 and 25 signers pass the stock ML-DSA-65 verifier"
              % (*few, *many, sum(signed), len(signed)), all(abs(x - 1) < 0.015 and y > 1.03 for x, y in (few, many)) and all(signed) and len(signed) == 6)
    sys.exit(1 if bad else 0)
