"""The parties of the capped window. They read messages, their own disk and their own memory, and make the tests of Tables A to C (proofs/capped-window.md)."""
from itertools import zip_longest

from _window_parts import *

WORD, CO = 2 ** 64, "coordinator"
def two(S, K): return sum(1 << (j - 1) for j in S).to_bytes(16, "little"), bytes([K % 256])


class Dealer(Party):
    @step("N", "f", "T", "degree", "row", "reach")
    def make(s, N, f, T, degree, row, reach):
        s.need(degree=f <= degree < T <= N, row_covers_cut=row["kp"] >= reach[0] and row["km"] >= reach[1], largest_batch=row["Kmax"] * row["P"] < 2 ** row["bits"], limit_fits=(N - f) * row["B"] < row["stop"])
        return True


class Host(Party):
    """A machine with its caller. It keeps disks, the names of all keys that it has held, words, the dealers that the caller names, and a count for each batch that no resume of a process reaches."""

    def __init__(s, game, name, corrupt=False):
        super().__init__(game.net, name, corrupt)
        s.game, s.disks, s.held, s.words, s.dealers, s.marks = game, {}, set(), set(), set(), {}

    @step("link", "record", "places", "kid?")
    def take(s, link, record, places, kid=None):
        own = H("kid", link, record)
        kid = own if s.keeps("kid formed") or kid is None else kid
        s.need(named_dealer=link in s.dealers, one_deal=kid not in s.held)
        s.held.add(kid)
        first = (H("link", kid), (0,) * record["row"]["roots"], frozenset(), 0)
        for i, (share, pair) in places.items():
            s.disks[kid, i] = dict(fixed=dict(kid=kid, rec=record, i=i, share=share, pair=pair), state=first, past=[first], fail=False)
        return kid

    def approved(s, kid, i, kind, a=b"", b=b""):
        """A word is (kid, number, step, field, field)."""
        same = lambda w: w[3:] == (a, b) if s.keeps("fields apart") else w[3] + w[4] == a + b
        return any((w[0] == kid or not s.keeps("approval kid")) and (w[1] == i or not s.keeps("approval number")) and (w[2] == kind or not s.keeps("approval step")) and same(w) for w in s.words)


class Holder(Party):
    """One process. It reads its disk once, at its start."""

    def __init__(s, host, kid, i):
        super().__init__(host.net, (host.name, i), host.corrupt)
        s.host, s.disk, s.game, s.alg = host, host.disks[kid, i], host.game, host.game.alg
        s.__dict__.update(s.disk["fixed"])
        s.link, s.U, s.O, s.cnt = s.disk["state"]
        s.cnt *= s.forms("count on disk")
        s.last, s.row, s.nonce, s.asker, s.b, s.ended, s.late = s.disk["state"], s.rec["row"], None, None, {}, False, None
        s.F = s.game.F.get(kid) if s.forms("engine by kid") else next(F for F in s.game.F.values() if F.rec["rho"] == s.rec["rho"])

    def forms(s, rule):
        """A rule on how all parties form a value."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def own(s, rule, mine, copy): return mine if s.keeps(rule) or copy is None else copy
    def add(s, *x): return sum(x) if s.forms("no wrap") else sum(x) % WORD
    def tag(s, label, j, *a): return s.net.F(s.pair[j], label, *a)
    def word(s, kind, *x): return s.host.approved(s.kid, s.i, kind, *x)
    def dealt(s, rid, j, i): return s.tag("dealt", j if i == s.i else i, rid if s.forms("dealt rid") else b"", (j, i) if s.forms("dealt ends") else ())

    def write(s, U, O, cnt):
        if s.disk["fail"] or s.keeps("compare") and s.disk["state"] != s.last:
            s.ended, s.nonce, s.b = True, None, {}
            return False
        s.U, s.O, s.cnt = tuple(min(x, s.row["stop"] - 1) for x in U), frozenset(O), cnt
        s.last = s.disk["state"] = (H("link", s.last[0], s.U, s.O, cnt), s.U, s.O, cnt)
        s.disk["past"].append(s.last)
        return True

    def held(s, rid, by):
        if s.ended or rid not in s.b:
            raise Refused("held")
        s.need(requester=by == s.b[rid]["by"])
        return s.b[rid]

    def mark(s, rid, b, at):
        """The duty on memory: the count of this batch is compared and raised."""
        if s.keeps("count at " + at):
            if b["mark"] != s.host.marks.get((s.kid, s.i, rid)):
                del s.b[rid]
                raise Refused("count at " + at)
            b["mark"] = s.host.marks[s.kid, s.i, rid] = b["mark"] + 1

    @step("by?")
    def hello(s, by=CO):
        if s.ended:
            raise Refused("held")
        s.nonce, s.asker = s.fresh(64), by
        return dict(kid=s.kid, i=s.i, n=s.nonce, U=s.U, O=s.O, cnt=s.cnt)

    @step("kid", "M", "S", "K", "n", "U", "O", "cnt", "roles", "rid?", "by?")      # by is the sender, which the link names
    def deal(s, kid, M, S, K, n, U, O, cnt, roles, rid=None, by=CO):
        N, f, row, every = s.rec["N"], s.rec["f"], s.row, tuple(range(1, s.rec["N"] + 1))
        size = lambda k: 1 <= k <= row["Kmax"]
        if s.ended or s.i not in M or len(n) != len(M) or not set(S) <= set(M) <= set(every):
            raise Refused("held")
        s.need(own_kid=kid == s.kid, deal_requester=by == s.asker, all_make=M == every, set_rises=rising(S), set_size=len(S) >= s.rec["T"], batch_size=size(K), batch_approved=lambda: s.word("deal", *two(S, K)),
               roles=rising(roles) and len(roles) == f + 1 and set(roles) <= set(every), own_nonce=s.nonce is not None and n[M.index(s.i)] == s.nonce,
               ledger_form=len(U) == row["roots"] and all(0 <= x < WORD for x in U + (cnt,)), sums=all(a >= b for a, b in zip(U, s.U)), triples=O >= s.O, sizes=all(size(t[2]) for t in O))
        if s.keeps("tests before keep"):
            s.need(count_up=cnt >= s.cnt)
        if s.keeps("nonce spent"):
            s.nonce = None
        named = (kid, M, K, n, roles) + tuple(x if s.forms(r) else None for r, x in (("rid S", S), ("rid ledger", (U, O)), ("rid count", cnt)))
        rid, tilted = H("rid", named) if s.forms("rid formed") or rid is None else rid, "Qa" in row
        room = all(s.add(x, row["P"] * (K + sum(t[2] for t in O))) <= limit(s.rec) + row["P"] * (not s.keeps("limit less P")) for x in U)
        under = not tilted or s.add(cnt, K) <= row["Qa"]
        if not (room and under):
            s.late = (U, O, cnt)
            if not s.corrupt and s.word("keep"):
                s.write(U, O, cnt)
        s.need(limit=room, count_up=cnt >= s.cnt, count_cap=under)
        if s.write(U, O | {(rid, S, K)}, s.add(cnt if s.corrupt or s.keeps("count of the request") else s.cnt, K) if tilted else 0):
            s.game.dealt.setdefault(rid, set()).add(s.i)
        elif s.keeps("write first"):
            raise Refused("write first")
        if not s.ended:      # the count is made after the write, and refused if it exists
            s.need(count_at_deal=(s.kid, s.i, rid) not in s.host.marks)
            s.host.marks[s.kid, s.i, rid] = 0
        J, signer = tuple(j for j in M if j not in S), s.i in S
        place = lambda k: (rid, k) if s.forms("piece place") else ()
        pieces = [s.alg.piece(s.rec, s.fresh() if signer else s.pair[s.i], "piece", place(k), s.i) for k in range(K)]
        s.F.enter(s, rid, M, S, roles, pieces)      # the functionality reads the third part of a piece, and the game the others
        if not s.ended:
            s.b[rid] = dict(S=S, J=J, by=by, mark=0, sent={}, word=None, tags=False, rep=[0] * row["roots"], att={k: dict(at="new", y=x[0]) for k, x in enumerate(pieces) if signer})
        out = dict(rid=rid, tags={l: s.dealt(rid, s.i, l) for l in M if l != s.i})
        return out if signer else out | dict(delta=[(x[0] - sum(s.hand(rid, k, s.i, l) for l in S)) % s.alg.p for k, x in enumerate(pieces)])

    @step()
    def keep(s):
        """No table lists this step: a word that comes after Deal has refused."""
        s.need(keep_in_the_act=False)
        return s.late and not s.ended and s.write(*s.late)

    def hand(s, rid, k, j, i): return s.alg.pad(s.pair[j if i == s.i else i], "hand", (rid, k) if s.forms("hand place") else (), j, i)

    @step("rid", "tags", "by?")
    def admit(s, rid, tags, by=CO):
        b = s.held(rid, by)
        if b["word"] is None or not s.keeps("one word"):
            b["word"] = s.F.word(s.i, rid)
        b["tags"] |= all(tags.get(j) == s.dealt(rid, j, s.i) for j in b["J"])
        return b["word"]

    @step("rid", "tags")
    def confirm(s, rid, tags):
        s.held(rid, CO)
        s.need(confirm_tags=all(tags.get(j) == s.dealt(rid, j, s.i) for j in s.pair if j != s.i))
        return True

    def attempt(f):
        """A repeat gets the stored reply. A refusal in a step of an attempt closes it."""
        @functools.wraps(f)
        def run(s, rid, k, by=CO, **msg):
            b, at = s.held(rid, by), (f.__name__, repr(plain(msg)))
            if s.keeps("repeat") and at in b["sent"].get(k, ()):
                return b["sent"][k][at]
            if k not in b["att"]:
                raise Refused("held")
            try:
                out = f(s, rid, k, b, b["att"][k], **msg)
            except Refused as e:
                if e.args[0] == "abort" and s.keeps("abort ends batch"):
                    b["att"].clear()
                if s.keeps("refusal closes"):
                    b["att"].pop(k, None)
                raise
            b["sent"][k] = {x: v for x, v in b["sent"].get(k, {}).items() if (at[0], x[0]) != ("top", "hash")} | {at: out}      # hash is the second half of Top
            return out
        return run

    @step("rid", "k", "ctx", "msg", "Mp?", "by?")
    @attempt
    def top(s, rid, k, b, a, ctx, msg, Mp=None):
        s.need(verdict=b["word"] == "deliver", helper_tags=b["tags"], new=a["at"] == "new", approved=lambda: s.word("top", ctx, msg), context_length=len(ctx) <= 255)
        s.mark(rid, b, "top")
        a.update(at="called", Mp=s.own("message formed", form(ctx, msg), Mp))
        s.F.top(s, rid, k, a["Mp"])
        return True

    @step("rid", "k", "w1?", "mu?", "ct?", "by?")
    @attempt
    def hash(s, rid, k, b, a, w1=None, mu=None, ct=None):
        if a["at"] != "called":
            raise Refused("order")
        w1 = s.own("top from engine", s.F.w1(s, rid, k, a["Mp"]), w1)
        if w1 is None:
            raise Refused("abort")
        ct = s.own("challenge formed", challenge(s.own("mu formed", represent(s.alg.tr(s.rec), a["Mp"]), mu), w1), ct)
        s.need(peak=max(spectrum(ct, s.row["roots"])) <= s.row["P"])
        a.update(at="top", w1=w1, ct=ct)
        return True

    @step("rid", "k", "ct?", "psi?", "m?", "by?")
    @attempt
    def low(s, rid, k, b, a, ct=None, psi=None, m=None):
        if a["at"] != "top":
            raise Refused("order")
        s.need(low_once=not a.get("ran"))
        a["ran"] = True
        psi = s.own("low from engine", s.F.low(s, rid, k, s.own("low challenge", a["ct"], ct)), psi)
        if psi is None:
            raise Refused("abort")
        m, inner = s.own("margin formed", s.row["m"], m), s.keeps("inner range")
        s.need(window=psi.min() >= s.row["kp"] * inner + 16 * m and psi.max() < Q - s.row["km"] * inner - 16 * m)
        a.update(passed=True, psi=psi)
        return True

    @step("rid", "k", "ct?", "S?", "J?", "e?", "by?")
    @attempt
    def release(s, rid, k, b, a, ct=None, S=None, J=None, e=None):
        if "ct" not in a:
            raise Refused("order")
        s.need(low_passed=a.get("passed", False))
        s.mark(rid, b, "release")
        ct, S, J, p = s.own("release challenge", a["ct"], ct), s.own("set from memory", b["S"], S), s.own("helpers formed", b["J"], J), s.alg.p
        b["rep"] = [x + y for x, y in zip(b["rep"], s.own("charge formed", spectrum(ct, s.row["roots"]), e))]
        lam = functools.reduce(lambda r, l: r * l * pow(l - s.i, -1, p) % p, [l for l in S if l != s.i], 1)
        names = ((rid, k) if s.forms("mask place") else (), (a["Mp"], a["w1"], a.get("psi")) if s.forms("mask values") else ())
        mask = lambda l: s.alg.pad(s.pair[l], "mask", names, min(l, s.i), max(l, s.i)) * (1 if l > s.i else -1) * s.forms("masks")
        z = (a["y"] + s.alg.times(ct, s.share * lam % p) + sum(s.hand(rid, k, j, s.i) for j in J) + sum(mask(l) for l in S if l != s.i)) % p
        s.F.out(s, rid, k, ct)
        if s.keeps("release closes"):
            del b["att"][k]
        else:
            a["at"] = "released"
        return z

    def told(s, rid, i, j, rep): return s.tag("report", j if i == s.i else i, rid if s.forms("tag rid") else b"", (i, j) if s.forms("tag ends") else (), rep if s.forms("tag report") else ())

    @step("rid", "by?")
    def close(s, rid, by=CO):
        if rid not in s.b and not s.keeps("own memory"):      # a new record: S from a triple on the disk, and the count of a Deal, since no count in memory is read from the store
            s.b[rid] = dict(S=next((t[1] for t in sorted(s.O) if t[0] == rid), ()), by=by, mark=0, sent={}, rep=[0] * s.row["roots"], att={})
        b = s.held(rid, by)
        s.need(signers_report=s.i in b["S"])
        s.mark(rid, b, "close")
        if s.keeps("close first"):
            del s.b[rid]
        rep = tuple(x % 2 ** s.row["bits"] for x in b["rep"])
        return dict(kid=s.kid, i=s.i, rep=rep, tags={j: s.told(rid, s.i, j, rep) for j in range(1, s.rec["N"] + 1)})

    @step("triple", "reports")
    def settle(s, triple, reports):
        (rid, S, K), who, P = triple, [r[0] for r in reports], s.row["P"]
        s.need(triple_stands=triple in s.O)
        if s.ended or not set(who) <= set(s.pair):
            raise Refused("held")
        if reports:
            s.need(enough=len(who) > s.rec["f"], distinct=len(set(who)) == len(who), of_this_set=set(who) <= set(S), report_form=all(len(r[1]) == s.row["roots"] and all(0 <= x < 2 ** s.row["bits"] for x in r[1]) for r in reports),
                   report_tags=all(t == s.told(rid, l, s.i, rep) for l, rep, t in reports if l != s.i), own_tag=all(t == s.told(rid, l, s.i, rep) for l, rep, t in reports if l == s.i))
            add = [(max if s.keeps("largest") else min)(x) for x in zip(*[r[1] for r in reports])]
            add = [min(x, K * P) if s.keeps("at most the reserve") else x for x in add]
        else:
            s.need(charge_approved=lambda: s.word("settle", rid, b"".join(two(S, K))))
            add = [K * P * s.keeps("reserve charged")] * len(s.U)
        rest = s.O - {triple} if s.corrupt or s.keeps("this triple only") else {t for t in s.O if t[0] != rid}
        return s.write([s.add(x, y) for x, y in zip_longest(s.U, add[:len(s.U)], fillvalue=0)], rest, s.cnt - K * (not s.keeps("count stays")))


class Coordinator(Party):
    """It holds no secret. These tests serve progress and its own output."""

    def __init__(s, game, kid, rec, corrupt=True):
        super().__init__(game.net, CO, corrupt)
        s.alg, s.kid, s.rec = game.alg, kid, rec

    @step("hellos", "S", "K", "roles")
    def merge(s, hellos, S, K, roles):
        s.need(hello_names=all((h["kid"], h["i"]) == (s.kid, j) for j, h in hellos.items()))
        M, hs = tuple(sorted(hellos)), list(hellos.values())
        return dict(kid=s.kid, M=M, S=S, K=K, n=tuple(hellos[j]["n"] for j in M), U=tuple(map(max, zip_longest(*[h["U"] for h in hs], fillvalue=0))), O=frozenset().union(*[h["O"] for h in hs]), cnt=max(h["cnt"] for h in hs), roles=roles)

    @step("w1", "ctx", "msg", "parts", "ct?")
    def combine(s, w1, ctx, msg, parts, ct=None):
        ct = ct or challenge(represent(s.alg.tr(s.rec), form(ctx, msg)), w1)
        sig = s.alg.sign(s.rec, w1, ct, sum(parts) % s.alg.p)
        s.need(verify=lambda: s.alg.verify(s.rec, sig, ctx, msg))
        return sig
