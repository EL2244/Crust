"""The honest coordinator of proofs/tables-large-robust.md, for tables_robust_toy.py. lie(step, j, value, context) plays the cheaters."""
from _robust_lists import *


class Lead(Holders):
    def __init__(s, *a, cheats=(), lie=None, **k):
        super().__init__(*a, **k)
        s.cheats, s.lie, s.named, s.late, s.events, s.n = set(cheats), lie or (lambda step, j, x, c: x), set(), set(), [], Box(lists=0, struck=0, long=0, many=0, disputes=0, batches=0, missed=0, refused=0, vain=0)
        s.side, s.beside = None, True      # a list that has started beside a long release

    def live(s): return [j for j in range(s.M) if j not in s.named | s.late]
    def ask(s, step, who, fn, ctx=None, need=True):
        out = {j: s.lie(step, j, fn(j), ctx) if j in s.cheats else fn(j) for j in who}
        if need and any(x is None for x in out.values()): raise Event("late", [j for j, x in out.items() if x is None], "silent at " + step)
        return {j: x for j, x in out.items() if x is not None}

    def name(s, who, why):
        if who: raise Event("named", who, why)

    def agree(s, label, shown):
        for j in shown:
            for l in shown:
                if j < l and shown[j].get(l) != shown[l].get(j):
                    s.KS.settle(j, l, label, {j: shown[j].get(l, b""), l: shown[l].get(j, b"")}, lambda st, x, y: s.lie(st, x, y, (l if x == j else j, label)) if x in s.cheats else y)

    def single(s, pts, bits, why):
        off = s.locate(pts, bits)
        assert off is not None, why
        s.name(off, "a false point of " + why)

    def bend(s, j, a): return s.lie("bend", j, 0, a) if j in s.cheats else 0
    def subs(s, j, who, label):
        x = super().subs(j, who, label)
        return s.lie("subkeys", j, x, label) if j in s.cheats else x

    def batch(s):
        who = s.live()
        b, s.n.batches = s.outputs(who), s.n.batches + 1
        fix = s.ask("fix", who, lambda j: {a.i: s.bind(b, j, a.i, b.st[j].eta[a.i], s.term(b, j, a) if j in a.R[1] else {}) for a in b.items})
        coin = s.rng.bytes(32)
        roots = s.ask("root", who, lambda j: s.root(b, j, coin), (b, coin))
        K = sorted(s.rng.permutation(s.size[0])[:s.size[1]].tolist())
        macs = {j: s.last(b, j, K) for j in who}
        got = s.ask("audit", who, lambda j: s.lock1(b, j, xor([macs[l][j] for l in who if l != j])), b)
        s.name([j for j in who if H("lock", b.rid, j, 0, got[j][0]) != b.notes[j]], "a false string")
        s.name([j for j in who if s.tree(b, j, got[j][2]) != roots[j]], "leaves that miss the root")
        for a in (b.items[i] for i in K):
            x = {j: got[j][1][a.i] for j in who}
            if not (all(s.fits({j: x[j].px[p] for j in who}, s.f + b.k - 1, 17) for p in (0, 1)) and s.fits({j: x[j].pmu for j in who}, s.dz, 0)):
                s.ask("open x", who, lambda j: s.open_x(b, j))      # the replay from streams and slices runs in the toy for batches
                s.name([j for j in who if (x[j].pmu != a.pmu[j]).any() or any((x[j].px[p] != a.px[p][j]).any() for p in (0, 1))], "a false point in the audit")
            s.name([j for j in who if s.bind(b, j, a.i, x[j].eta, x[j].term) != fix[j][a.i]], "keys that miss their hash")
            s.agree(("term", b.rid, a.i), {j: x[j].term for j in a.R[1]})
            s.name([j for j in a.R[1] if got[j][2][a.i] != s.leaf(b, j, a.i, x[j].salt, Holders.commit(Plain(s), b, a, j, coin, x[j].eta, x[j].term, x[j].px, x[j].pmu)[0])], "noise that misses its leaf")
        assert all(s.take(b, j, 0, {l: got[l][0] for l in who}) for j in who)
        some = who[-s.f - 1:]
        e = (s.through(np.array([s.send_e(b, j) for j in some]), some, [])[0] & M17).ravel()[:2816].astype(I)
        panel = who[:s.f + b.k]
        sent = {j: s.send_e2(b, j, e, panel) for j in panel}
        two = s.ask("lock 2", who, lambda j: s.lock2(b, j))
        s.name([j for j in who if H("lock", b.rid, j, 1, two[j]) != got[j][0]], "a false string")
        assert all(s.take(b, j, 1, two) for j in who)
        s.finish_batch(b, s.ask("commit", who, lambda j: s.send_commit(b, j), b), sent, K, {j: got[j][2] for j in who})

    def finish_batch(s, b, msg, sent, K, leaves=None):
        new = [a for a in b.items if a.i not in K]
        if leaves: s.name([j for j, m in msg.items() if any(s.leaf(b, j, i, *x) != leaves[j][i] for i, x in m.items())], "a Commit that misses its leaf")
        for a in new:
            a.pu = (a.pu + s.fill(sum(x[a.i] for x in sent.values()) % 2 ** 17, s.R.w)) & M17
            assert ((s.through(a.pu[:s.f + 1], range(s.f + 1), [])[0] & M17).ravel()[:256] == a.u % 2 ** 17).all()
            a.e, J = sum(msg[j][a.i][1][0] for j in a.R[0]) % q, sum(msg[j][a.i][1][-1] for j in a.R[1])
            a.w = rd(((q * (2 * (J % 2 ** s.r) + len(a.R[1])) + 2 ** s.r >> s.r + 1) + s.K.A.times(a.e)) % q)
            a.Y = sum(b.st[j].msg[a.i][1] for j in a.R[1])
        s.ready += new; s.made += len(new)

    def attempt(s):
        while True:
            s.ready = [a for a in s.ready if len(set(a.prep) & set(s.live())) >= s.T]
            if s.ready: return s.ready.pop(0)
            s.batch()

    def kit(s, kind=""):
        s.kits, s.prep = [x for x in s.kits if set(s.live()) <= set(x.prep)], s.live()
        return super().kit(kind)

    def votes(s, step, who, fn, v):
        x = s.ask(step, who, fn, v, False)
        return lambda j: {l: m[j] for l, m in x.items() if j in m}

    def dispute2(s, v, first_, second):
        a, S, who = v.a, v.S, s.around(v)
        s.n.disputes += 1
        got = s.votes("burn", who, lambda j: s.burn(j, 2, v), v)
        x = s.ask("open 2", who, lambda j: s.opens(j, a, got(j)), v)
        for what, bits in (("coin", 1), ("blind", 1), ("point", 64))[:2 + bool(v.pick)]: s.single({j: getattr(x[j], what) for j in who}, bits, what)
        s.agree(("list", s.d1(v)), {j: x[j].list for j in S})
        s.name([j for j in S if (s.m1(v, j, x[j].coin, x[j].list) != first_[j]).any()], "a false term of the coin")
        if v.pick:
            s.name([j for j in S if isinstance(second[j], str)], "none on a coin with a pick")
            s.agree(("wrap", s.d2(v)), {j: x[j].wrap for j in S})
            s.name([j for j in S if any((y != z).any() for y, z in zip(s.m2(v, j, x[j].coin, x[j].blind, x[j].point, x[j].key, x[j].wrap), second[j]))], "a false message of Number")
            raise AssertionError("a dispute on d2 with no name")

    def soft(s, found, fn):
        """A name does not end a dispute on d3. It is kept, and the others go on."""
        try: fn()
        except Event as e: found.append(e)

    def dispute3(s, v, third):
        a, S, who, d, found = v.a, v.S, s.around(v), s.d3(v), []
        s.n.disputes += 1
        gone = lambda x, why: found.append(Event("late", x, why)) if x else None
        left = lambda x: [j for j in x if not any(j in e.who for e in found)]
        gone([j for j in S if j not in third], "silent at release")
        one = s.votes("burn", left(S), lambda j: s.burn(j, 3, v), v)
        two = s.votes("burn", [j for j in who if j not in S], lambda j: s.burn(j, 3, v, one(j)), v)
        x = s.ask("open 3", left(who), lambda j: s.opens(j, a, {**one(j), **two(j)}), v, False)
        gone([j for j in left(who) if j not in x], "silent at open 3")
        for what in ("b", "short"): s.soft(found, lambda: s.single({j: getattr(x[j], what) for j in left(x)}, 1, what))
        s.soft(found, lambda: s.agree(("refuse", d), {j: x[j].refuse for j in left(S)}))
        s.soft(found, lambda: s.name([j for j in left(S) if (s.refuse(v, j, x[j].b, x[j].short, x[j].refuse) != third[j][3]).any()], "a false term of the refusal"))
        Bp = s.poly({j: x[j].b for j in left(x)}, left(x)) & U(1)
        if (Bp[0] == s.plain(1)).all():
            got = s.votes("vouch", left(x), lambda j: s.vouch(j, a, Bp), v)
            y = s.ask("open 4", left(x), lambda j: s.opens2(j, a, got(j)), v, False)
            gone([j for j in left(x) if j not in y], "silent at open 4")
            s.soft(found, lambda: s.release(v, {j: z.z for j, z in y.items()}))
            s.soft(found, lambda: s.single({j: y[j].blind for j in left(y)}, 1, "blind"))
            s.soft(found, lambda: s.agree(("lock", d), {j: y[j].lock for j in left(S)}))
            s.soft(found, lambda: s.name([j for j in left(S) if any((p != r).any() for p, r in zip(s.m3(v, j, x[j].b, y[j].blind, y[j].z, y[j].key, y[j].lock), third[j]))], "a false message of Release"))
        assert found, "a dispute on d3 with no name"
        for e in found: (s.named if e.how == "named" else s.late).update(e.who)
        last = [e for e in found if e.how == "named"] or found      # one event, on the parties of one kind
        if "kinds" in s.drop: last = found
        raise Event(last[-1].how, [j for e in last for j in e.who], last[-1].why)

    def around(s, v): return [j for j in s.live() if j in v.a.prep and j in v.kit.prep]
    def out(s, v, Z, who):
        sig = s.K.finish(v.msg, centre(s.slots(Z, who) + v.a.e, q) + v.pick[0], *v.pick[1:4])
        s.n.refused += sig is False      # the format holds and the verifier refuses
        return sig

    def release(s, v, Z):
        sets = s.candidates(Z)
        s.n.many += len(sets) > 1
        good = [(x, sig) for x in sets for sig in [s.out(v, Z, x)] if sig]
        v.sig = good[0][1] if good else v.sig
        s.name([j for j in Z if not any(j in x for x in ([good[0][0]] if good and "candidates" in s.drop else sets))], "a false point of the response")

    def begin(s, msg, kind="", S=None):
        a, kit = s.attempt(), s.kit(kind)
        can = [j for j in s.live() if j in a.prep and j in kit.prep]
        s.n.lists += 1
        return Box(S=sorted(S or s.rng.permutation(can)[:s.T].tolist()), mu=message_representative(s.K.pk, msg), a=a, kit=kit, msg=msg, sig=None, b=None)

    def dismiss(s, v):
        """The list ends, and parties outside it are told to spend its items."""
        for j in range(s.M):
            s.held[j].pop(v.a.id, None)
            s.mark[j][v.a.id] = s.mark[j][v.kit.id] = "spent"
            if "erased items" not in s.drop: s.erased[j].update((v.a.id, v.kit.id))

    def run(s, msg, kind="", S=None):
        (v, first_), s.side = s.side or (s.begin(msg, kind, S), None), None
        s.v, s.known, a, kit, S = v, {}, v.a, v.kit, v.S
        one = s.ask("list", S, lambda j: first_[j] if first_ else s.step1(j, S, msg, a, kit), v)
        v.star = xor(list(one.values()))
        v.pick = s.choose(v)
        two = s.ask("number", S, lambda j: s.step2(j, a, v.star), v)
        if v.pick is None or any(isinstance(x, str) for x in two.values()): return s.dispute2(v, one, two)
        d, keys_ = s.d2(v), dict(zip(S, xor([x[0] for x in two.values()])))
        pts = {j: (two[j][2] ^ raw(8 * s.R.w, "wrap", d, j, keys_[j])).view(U) for j in S}
        if any((s.tag("wrap", d, j, keys_[j]) != two[j][1]).any() for j in S) or not s.fits(pts, s.f, 64): return s.dispute2(v, one, two)
        v.P = s.poly(pts, S)
        v.D = int(v.P[0] @ s.R.tr)
        v.b, a.tests = kit.b[first(v.D)], a.tests + 1
        assert v.D == (s.number(a, kit, *v.pick[3:])[0] + kit.rho) % 2 ** 64
        honest = {j: s.step3(j, a, v.P, keys_[j]) for j in S}
        v.seen = {j: x[:3 + ("link" in s.drop)] for j, x in honest.items() if x}      # what a cheater reads on the links
        three = s.ask("release", S, lambda j: honest[j], v, "go on" in s.drop)
        if len(three) < s.T: return s.dispute3(v, three)
        d, v.keys = s.d3(v), dict(zip(S, xor([x[0] for x in three.values()])))
        if any((s.tag("lock", d, j, v.keys[j]) != three[j][1]).any() for j in S):
            return s.dispute3(v, three) if xor([x[3] for x in three.values()]).any() else None
        Z = {j: (three[j][2] - qstream(v.keys[j].tobytes(), ("lock", d, j), len(three[j][2]))) % q for j in S}
        v.sig = s.out(v, Z, S) if s.fits(Z, s.dz, 0) else None
        if v.sig: return
        s.n.long += 1
        if s.beside and s.ready:
            w = s.begin(msg)
            s.side = w, {j: s.step1(j, w.S, msg, w.a, w.kit) for j in w.S}
        got = s.votes("show", S, lambda j: s.show(j, a, v.keys[j]), v)
        rest = [h for h in s.around(v) if h not in S]
        more = s.ask("witness", rest, lambda h: s.witness(h, v, got(h)), v, False)
        s.late.update(h for h in rest if h not in more)      # also beside a name
        s.release(v, {**Z, **more})
        if len(more) < len(rest): raise Event("late", [h for h in rest if h not in more], "silent at witness")
        s.n.missed += not v.sig
        s.beside &= not v.sig or "beside" in s.drop      # after a signature with no event the next list waits

    def sign(s, msg, kinds="", S=None):
        """Lists until a signature stands. kinds picks the verdicts of the first lists."""
        for i in count():
            s.v = None
            try: s.run(msg, kinds[i:i + 1], S if i < len(kinds) else None)
            except Event as e:
                (s.named if e.how == "named" else s.late).update(e.who)
                s.events.append(e)
            if s.v:
                v = s.v      # a pass is struck out if the true response would verify and no signature came
                s.n.struck += bool(v.b and not v.sig and s.K.finish(msg, centre(v.a.Y[:1280] + times(v.pick[3], s.K.s[:1280]), q) + v.pick[0], *v.pick[1:4]))
                s.dismiss(v)
                if s.side and (v.sig or not set(s.side[0].S) <= set(s.live())):
                    s.dismiss(s.side[0])
                    s.side, s.n.vain = None, s.n.vain + 1
                if v.sig: return v.sig
            assert i < 200 and len(s.live()) >= s.T

    def sound(s): return (s.named | s.late) <= s.cheats and all(j in s.cheats or l in s.cheats for j, l in s.KS.shown)


class Plain:
    """The code of an honest party, for a replay."""
    def __init__(s, g): s.g = g
    def __getattr__(s, k): return (lambda j, a: 0) if k == "bend" else getattr(s.g, k)
