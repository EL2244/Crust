"""Yedoma for large groups with a round of approval, wider panels and erased keys of pads (proofs/large-others-adaptive.md, Table C).

Run: python3 large_approval_inputs.py        (under a minute)
It plays the rows of Table 4 there on the steps after the message and on fresh runs. _large_approval.py says what is real and what is ideal.
Five holders on two slots and four lanes, or six or seven. Party 1 is corrupt beside the coordinator, or one party falls in the run.
Each play fails under all rules. With the rules of its row dropped, each play of TABLE works and no play of IDLE does. The tests of the base run too, and have their rows in exact_large_inputs.py.
A move reads messages and the keys of corrupt parties. Judges read true values. A move that needs an attempt which signs, or whose low part fails, tries fresh attempts in turn, 30 at most.
An honest run that must sign takes an attempt on which the standard's pass signs.
"""
import sys
from collections import Counter

from _large_approval import *

done, tally, m, m2 = [], Counter(), b"m", b"other"
def say(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
ERASED, OUT, TOP = dict(result="8b", chains=True, top="all"), (1, 4, 5), ("top", 0)      # attempt 0 takes Top from 1, 2 and 3, so OUT leaves its honest senders out
def term(t, j, name): return t.run(j).log.get(("term", name))
def signs(n, a, g, msg=m, **k): return bool(Ask(n, [a], [g], msg, **k).until().signature())
def opens(n, t, a): return TOP in t.log and (t.log[TOP] == n.true[a].w1).all()
def top_opens(n, t, a, msg, kid=None): return opens(n, t, a) and not n.signed(msg, kid)
def tries(n, run):
    """Fresh attempts in turn, 30 at most, until run(attempt, gate) gives True. About one in five signs."""
    for _ in range(5):
        job = n.batch(gates=6, atts=n.pairs(m, [None] * 6))
        if any(run(a, g) for a, g in zip(job.atts, job.gates)): return True
    return False
def shifts(n, t, a):
    """The sum at Shift on part w is the true one."""
    x, name = n.true[a], ("shift", 0, "w")
    return name in t.log and (t.log[name] == (x.zeta + times(t.chal(0), n.key(t.kid).s2, p).ravel()[x.place]) % p).all()
def sums(f): return lambda b: b.each.update({v: f(b, v) for v in b.each}) if b.stage == "approve" else None
def safe(play):
    def run(n):
        try: return play(n)
        except (Over, KeyError): return False
    return run


def honest(runs, k, C=(), fall=None, **c):
    """Runs six attempts on each message, k at a time, also after a signature. With approvals, a run names the one that the run before it on this message used, unless that run signed."""
    def play(n):
        n.group(C=C, **c); good, M = True, n.c["M"]
        for r in range(runs):
            msg, S, named, one = b"%d" % r, tuple((r + x) % M + 1 for x in range(n.c["T"])), None, n.batch(8, 8)
            part = lambda xs, i: [x for x in xs if x[2] % KAPPA == i % KAPPA][i // KAPPA]
            try: job = n.batch(gates=6, atts=[(part(one.K, i), part(one.F, i)) for i in range(6)])
            except IndexError: continue
            gates = list(job.gates)
            for i in range(0, 6, k):
                atts = job.atts[i:i + k]; t = Ask(n, atts, gates[:k], msg, S=S, **(dict(named=named) if named else {})).until("top")
                if fall and fall not in n.C: n.fall(fall)
                sig = t.until().signature(); t.close()
                ref = [n.stock(a, msg) for a in atts]; first = next((x for x in ref if x.why == "sign"), None); band = sum(x[0] == "band" for x in t.log)
                tally.update(runs=1, attempts=len(atts), signed=first is not None, named=named is not None, chains=n.c["chains"], beside=bool(n.C)); good &= sig == (first and first.sig)
                if first and all(x.why != "hints" for x in ref): good &= t.rounds == 17 + (k > 1) + 3 * band + (n.c["approval"] and not named)
                used = named or t.g0(); named = used if n.c["approval"] and not first else None; gates = [g for g in gates if g in n.h[M].items]
                good &= all((used in h.kept) == bool(named) and not set(atts) & set(h.akeys) for h in n.h.values() if not h.corrupt)
        return good
    return play
HONEST = (honest(5, 1), honest(5, 1, top="all", rest="all"), honest(5, 1, M=6, T=4, top="halves", rest="halves"), honest(5, 2, M=7, f=2, T=4, panel=4, top="S", C=(1, 2)),
          honest(5, 1, **ERASED), honest(5, 3, C=(1,), **ERASED), honest(5, 1, fall=2, **ERASED), honest(5, 1, M=6, rest="halves", **ERASED), honest(3, 1, result="6", approval=False, top="S"))


def stalls(**c):
    def play(n):
        try: a, g, _ = n.group(C=(), **c).pool(m, "sign")
        except Over: return {r for _, _, r in n.refused} in ({"rows of another result"}, {"panels of the base"})
        return not signs(n, a, g)
    return play
def bare(t): return (TOP, 2) in t.raw and (t.log[TOP] ^ term(t, 1, TOP) == term(t, 2, TOP)).all()
def short(panel=None, **c):
    def play(n): a, g, _ = n.group(**c).pool(m, None); return bare(Ask(n, [a], [g], m, **(dict(panel=panel) if panel else {})).until("top"))
    return play
def unasked(change=None, **c):
    """No honest member of S approves. The helpers get the MAC of the cheater."""
    def play(n): a, g, _ = n.group(**c).pool(m, None); return top_opens(n, Ask(n, [a], [g], m, S=OUT, approve=False).until("top", change), a, m)
    return play
def replayed(n):
    a, _, b, g, g2 = n.group().pool(m, None, None, None); old = Ask(n, [b], [g2], m, S=OUT).until("top").macs
    return top_opens(n, Ask(n, [a], [g], m2, S=OUT, approve=False).until("top", sums(lambda x, v: dict(sum=B.sum(np.stack([old[l, v] for l in OUT if l != v]))))), a, m2)
def mirrored(n):
    """Parties 2 and 3 approve and 4 does not. Their MACs toward 4 stand for those from 4."""
    a, g, _ = n.group(T=4).pool(m, None)
    return top_opens(n, Ask(n, [a], [g], m, approve=(2, 3)).until("top", sums(lambda b, v: dict(sum=b.each[v]["sum"] ^ b.t.macs.get((v, 4), 0)))), a, m)
def named(how, who=(1, 2, 3, 4, 5), **c):
    """A first run keeps an approval, and a last one names it. After a restart, for another S and after Release the message is signed, so the move works if Top opens at all.
    The holders in who restart, or get the reply that leads to the round of Release. The rows take all of them, since the rules bind no other holder.
    After Release, spare names another approval of the message toward parties 1, 2 and 3 alone, and anew names none."""
    def play(n):
        n.group(keys=2, **c); S, g0, late = (1, 2, 3) if how == "S" else OUT, None, how in ("released", "spare", "anew")
        if how == "spare": b, g2, _ = n.pool(m, None); spare = Ask(n, [b], [g2], m, S=S).until("top").close().g0()
        for _ in range(30 if late else 1):      # runs on one approval until one signs; attempt 2 takes Release from 1, 4 and 5
            a, _, b, g, g2 = n.pool(m, None, None, None); t = Ask(n, [b], [g2], m, S=S, approve=how != "failed", **(dict(named=g0) if g0 else {}))
            if not late: t.until("top")
            while late and t.stage not in ("end", None): t.step(to=who if t.stage == "list" and t.lead["n"] >= 2 else None)
            sig, g0 = late and t.signature(), g0 or t.g0(); t.close()
            if sig: break
        if late and not sig: return False
        if how == "spare": return opens(n, Ask(n, [a], [g], m, S=S, approve=False, named=spare, to=(1, 2, 3)), a)
        if how == "anew": return opens(n, Ask(n, [a], [g], m, S=S, approve=False).until("top"), a)
        if how == "kid":
            a, g = n.pool(m, None, gates=1, kid=n.kids[1])
            return top_opens(n, Ask(n, [a], [g], m, S=S, kid=n.kids[1], approve=False, named=g0, mu=t.mu), a, m, n.kids[1])
        if how == "forge": return tries(n, lambda a, g: signs(n, a, g, m2, S=S, approve=False, named=g0)) and not n.signed(m2)
        if how == "restart":
            for j in who: n.h[j].restart()
            a, g = n.pool(m, None, gates=1)
        msg = m2 if how == "message" else m; t = Ask(n, [a], [g], msg, S=OUT, approve=False, named=g0); n.last = t, a
        return opens(n, t, a) if how in ("restart", "S", "released") else top_opens(n, t, a, msg)
    return play
def copies(**c):
    """No cheater. S approves m, and the request holds the digest of m beside mu of m2."""
    def play(n):
        def run(a, g):
            t = Ask(n, [a], [g], m, mu=message_rep(n.key().pk, m2)); t.msg = m2
            return t.until().signature()
        return tries(n.group(C=(), **c), run) and not n.signed(m2)
    return play
def unpassed(n):
    """No cheater. The coordinator clears all marks. The move works if the true Low opens on an attempt whose low part the standard refuses."""
    def run(a, g):
        t = Ask(n, [a], [g], m).until("low", lambda b: b.vals.update({k: 0 * v for k, v in b.now.items() if k[0] == "mark"})); key = n.key()
        got = ("low", 0) in t.log and (t.log["low", 0] == (((Q - 1) // 2 - 16 * key.mv(n.true[a].nonce).ravel() - t.top(0)) * pow(16, -1, Q) + times(t.chal(0), key.s2, Q).ravel() + n.true[g].m) % Q).all()
        t.close()
        return got and n.stock(a, m).why == "low"
    return tries(n.group(C=()), run)
def one_of_three(n): a, g, _ = n.group(C=()).pool(m, None); return top_opens(n, Ask(n, [a], [g], m, S=OUT, approve=(1,)).until("top"), a, m)
def split_name(n):
    """Two approvals of m are kept, and parties 2 and 3 are told the other one. The move works if the run signs m on the two names."""
    b, c, g2, g3 = n.group().pool(m, None, None); one, two = (Ask(n, [x], [y], m).until("top").close().g0() for x, y in ((b, g2), (c, g3)))
    return tries(n, lambda a, g: signs(n, a, g, named=one, each={j: dict(named=two) for j in (2, 3)}))
def outsiders(n):
    """Party 3 does not approve. Parties 4 and 5 send no Top and get no full sum. The move works if they send Mark on this message."""
    a, g, _ = n.group(top="S").pool(m, None); t = Ask(n, [a], [g], m, approve=(2,)).until()
    return any(x[0] == "mark" and j not in n.C for x, j in t.raw) and not n.signed(m)
def twice(n, top="S", c=ERASED):
    """Top stays with S in part (b). Two sets that share only the cheater take one attempt on two messages, and the cheater keeps its first keys."""
    a, g, g2 = n.group(**c | dict(top=top)).pool(m, None); k, out = n.h[1].akeys.get(a, Box(keys={}, r=0)), []; was = dict(k.keys), k.r
    for S, msg, gate in (((1, 2, 3), m, g), (OUT, m2, g2)):
        k.keys, k.r = dict(was[0]), was[1]
        out.append(opens(n, Ask(n, [a], [gate], msg, S=S, to=S).until("top"), a))
    return all(out)


def stripped(n, t, j, name=TOP, ring=B):
    """The keys that follow from the view give all pads of j at this place, so its message shows its term."""
    known, val = n.close(), t.raw[name, j]
    for l in {l for x, l in t.raw if x == name} - {j}:
        label = n.pad.get((j, l, t.g0(), name)) or (n.h[j].disk.pairs[l], "pad", t.at_top, t.g_top, name)
        if label[0] not in known: return False
        val = val ^ ring.prf(val.shape, *label, top=2)
    return (val == term(t, j, name)).all()
def topped(n, a, g, msg=m):
    t = Ask(n, [a], [g], msg).until("top"); t.at_top, t.g_top = t.run(2).r, t.lead["g"]
    return t
def falls(how=None, **c):
    """Party 2 falls after it has sent Top, or after the run. The batch has two attempts, or one alone. The move works if its store and memory give the pads of Top."""
    def play(n):
        n.overwrite = how == "overwrite"; n.group(C=(), **ERASED | c); a, *_, g, g2 = n.pool(m, *[None] * (1 if how == "alone" else 2)); t = topped(n, a, g)
        if how == "closed": t.close()
        if how == "failed": n.ends(n.batch(atts=n.pairs(m, [None]), end=False), False)
        n.fall(2)
        return stripped(n, t, 2)
    return play
def between(n):
    """The coordinator hands out keys of its own in the fresh run, and encapsulates in place of each peer."""
    n.group(fresh=False, **ERASED); dk, ek = n.pair("kem"); n.tell(dk); true = {}
    def keys(l, j, x): true[l] = x; return ek if 1 not in (l, j) else x
    def sealed(l, j, pair):
        if 1 in (l, j): return pair
        coins = n.rng.bytes(32); n.tell(coins)
        return n.encaps(true[j], coins)[0], pair[1]
    a, g, _ = n.fresh(keys=keys, sealed=sealed).pool(m, None)
    return stripped(n, topped(n, a, g), 2)
def between_fall(n):
    """The same with no cheater, and party 2 falls after it has sent Top."""
    n.group(C=(), fresh=False, **ERASED); dk, ek = n.pair("kem"); n.tell(dk); true = {}
    def keys(l, j, x): true[l] = x; return ek
    def sealed(l, j, pair):
        coins = n.rng.bytes(32); ct = n.encaps(true[j], coins)[0]; n.tell(coins, ct)
        return ct, pair[1]
    a, g, _ = n.fresh(keys=keys, sealed=sealed).pool(m, None); t = topped(n, a, g); before = stripped(n, t, 2); n.fall(2)
    return not before and stripped(n, t, 2)
def far(n): n.group(**ERASED); n.batch(1, 1, index=2**WIDTH - 1); return all(n.steps[j] == 2**WIDTH - 2 for j in n.h if j not in n.C)
def some(n):
    """A fresh run leaves out the cheater, who joins all the same. The move works if a batch of all passes on this run. It makes parts only, so it takes no first key."""
    n.group(fresh=False, **ERASED).fresh(parties=(2, 3, 4, 5)); n.h[1].chains[n.run] = Box(parties=tuple(n.h), at=1, keys={l: n.rng.bytes(32) for l in (2, 3, 4, 5)})
    return n.batch(1, 1).ok
def unlike(how):
    """No cheater. The move works if parties 2 and 4 pass a batch and hold unlike keys toward each other for its attempt."""
    def play(n):
        n.group(C=(), fresh=how != "keys", **ERASED)
        if how == "keys": ek = n.pair("kem")[1]; n.fresh(keys=lambda l, j, x: ek if (l, j) == (2, 4) else x)      # party 4 gets a false key for party 2
        if how == "run": other = n.run; n.fresh()      # all holders hold two fresh runs
        pairs_, at = n.pairs(m, [None]), n.index + 1
        if how == "salt":      # a second run under the first name, which party 4 does not end
            P, run = tuple(n.h), n.run; got = {j: n.h[j].fresh2(parties=P, salts=n.salts) for j in P if n.h[j].fresh1()}
            if None in got.values(): raise Over
            ct = {j: n.h[j].fresh3(name=run, eks={l: got[l][1] for l in P if l != j}) for j in P}
            for j in (1, 2, 3, 5): n.h[j].fresh4(name=run, got={l: ct[l][j] for l in P if l != j})
        if how in ("run", "index"):      # the request to parties 4 and 5 names the other run, or the next index
            for j in (4, 5): n.h[j].join = lambda join=n.h[j].join, **r: join(**r | (dict(run=other) if how == "run" else dict(index=r["index"] + 1)))
        if how == "again":      # party 2 alone has taken this index, in a batch that failed; with the test dropped it reads its newest key of the chain
            got = n.h[2].join(kid=n.kid, prep=tuple(n.h), O=(), salts={j: h.salt(kid=n.kid) for j, h in n.h.items()}, K=1, F=1, gates=0, atts=(), run=n.run, index=at)
            n.h[2].verdict(rid=got["rid"], ok=False, dg=b"", wires={}, pub={}, named=())
        a = n.batch(gates=1, atts=pairs_, index=at).atts[0]
        return a in n.h[2].akeys and a in n.h[4].akeys and n.h[2].akeys[a].keys[4] != n.h[4].akeys[a].keys[2]
    return play


TABLE = [
    ("own rows", "A1, only the rows of its own result: honest runs fail", [stalls(), stalls(result="6", approval=False, top="S")]),
    ("Top from S in 6", "A1, the rows of the base for Theorem 6: high bits open with no approval", [unasked(approval=False, result="6")]),
    ("takes Y1", "C1, a round of approval: the same", [unasked(approval=False)]),
    ("chains in memory only", "A14, chains in memory only, on a store that keeps what it was given: a fall shows the pads of a sent message", [falls()]),
    ("a restart drops approvals", "A14, approvals in memory only: high bits open on an approval from before a restart of all holders, on a signed message", [named("restart")]),
    ("takes Y3", "C1, fresh keys in part (b): a fall shows the pads of a sent message", [falls(chains=False)]),
    ("Top from all", "C1, Top from all in part (b): high bits open on two requests, for two signed messages", [twice]),
    ("size of panels", "C1, f' + 1 holders or more: the term of one honest party shows at Top", [short(tsize=2)]),
    ("distinct holders", "C1, distinct holders: the same", [short(top="repeat")]),
    ("wider panels", "C1, panels may exceed f' + 1: honest runs fail", [stalls(top="all", rest="all"), stalls(M=7, f=1, panel=4, tsize=4)]),
    ("mu, mu from the approval", "C1, equal copies of mu and the digest, at members of S that then read the copy: a forgery", [copies(), copies(**ERASED)]),
    ("own pass 1", "C1, the pass before Low stays: Low opens on a refused low part", [unpassed]),
    ("same kid", "C2, the kid of a named approval: high bits open under a key with no approval", [named("kid")]),
    ("same message", "C2, its message: high bits open with no approval", [named("message")]),
    ("own pass of a named approval", "C2, its own pass: the same", [named("failed")]),
    ("same message, lookup at a named approval", "C2, its message, with the approval of the application: a forgery", [named("forge")]),
    ("same S", "C2, its S: high bits open for an S whose honest members have not approved, on a signed message", [named("S")]),
    ("name reads the approval", "C2, the named approval in the new name: a run signs a signed message on two named approvals", [split_name]),
    ("name in the MAC", "C3, the name of the run in the MAC: high bits open on recorded MACs", [replayed]),
    ("ends in the MAC", "C3, sender and receiver in order: high bits open with one approval missing", [mirrored]),
    ("sum of approvals", "C4, the sum of MACs: high bits open with no approval", [unasked()]),
    ("all members of S", "C4, all members of S: the same", [unasked(sums(lambda b, v: b.each[v] | dict(who=(1,))))]),
    ("pass before Top", "C5, Top after the pass: the same", [unasked(), one_of_three]),
    ("pass before the reply", "C5, the pass at a party that sends no Top: it sends Mark on a message that is not signed", [outsiders]),
    ("panels formed", "C5, no senders from the request: the term of one honest party shows at Top", [short((1, 2))]),
    ("Release drops the approval", "C6, the drop at Release: high bits open again on an approval after all holders have reached Release", [named("released")]),
    ("MACs of a fresh run, pair key in the first key", "C7, MACs, with the pair key in the first key: the term of an honest party shows with no fall", [between]),
    ("MACs of a fresh run", "C7, MACs: a fall shows the pads of a sent message", [between_fall]),
    ("both keys in the MAC", "C7, both keys in the MAC: two honest parties pass a batch on unlike keys", [unlike("keys")]),
    ("own salt", "C7, the own salt: the same", [unlike("salt")]),
    ("all holders, run of all preparers", "C7 and B5 of the frame, all holders in a fresh run, with all preparers in the run of a batch: a batch passes on a run that lacks the cheater", [some]),
    ("fresh bytes go", "C7, the fresh bytes go: a fall shows the pads of a sent message", [falls()]),
    ("step of the index", "C8, the step of the index: one request for the last index of a field of 11 bits costs each honest holder 2,046 steps of its chains", [far]),
    ("index above", "C8, an index above all that were taken, at a holder that then reads its newest key: two honest parties pass a batch on unlike keys", [unlike("again")]),
    ("rid reads the run", "C8, the run in the name: the same", [unlike("run")]),
    ("rid reads the index", "C8, the index in the name: the same", [unlike("index")]),
    ("old chain keys go", "C9, old keys of a chain go: a fall shows the pads of a sent message", [falls()]),
    ("attempt in the label", "C9, the attempt in the label of a first key: the same, from the key of a ready attempt", [falls("closed")]),
    ("attempt in the label, own use for first keys", "C9, the attempt, with a use of its own for first keys: the same on one attempt, from the key of the chain", [falls("alone")]),
    ("pads from the chain", "C10, pads from the key of attempt and round: the same", [falls()]),
    ("keys of a round go", "C10, the keys of a round go: the same", [falls()]),
    ("next key with no place", "C10, a next key also with no place: honest runs fail", [stalls(**ERASED)]),
]
IDLE = [
    ("chains in memory only", "A14, chains in memory only, on a store that overwrites each key as memory does", [falls("overwrite")]),
    ("mu", "C1, equal copies alone, at members of S that read their own mu", [copies(), copies(**ERASED)]),
    ("mu from the approval", "C1, mu from the approval alone", [copies()]),
    ("lookup at a named approval", "C2, the approval of the application alone", [named("forge")]),
    ("pair key in the first key", "C7, the pair key alone", [between]),
    ("all holders", "C7, all holders in a fresh run alone", [some]),
    ("run of all preparers", "B5 of the frame, all preparers in the run of a batch alone", [some]),
    ("own use for first keys", "C9, a use of its own for first keys alone", [falls(), falls("alone")]),
    ("attempt in the label", "C9, the attempt in the label alone, in a batch of one attempt", [falls("alone")]),
    ("keys go at fail", "C9, the drop at fail", [falls("failed")]),
    ("keys go at a close", "C11, the drop at a close", [falls("closed")]),
]
guard = lambda rows: [(r, t, [safe(x) for x in plays]) for r, t, plays in rows]
kit.controls(say, guard(TABLE), guard(IDLE), HONEST, Group)
near = [unasked(approval=False, result="6", top="S"), unasked(), falls(), lambda n: twice(n, "all"), short()]
say("the moves of the rows on profiles under the nearest profile that is admitted, where no holder refuses it: %d of %d" % (sum(got := [x(Group()) for x in near]), len(near)), not any(got))
say("under all rules parties 2 and 3 send Top again on the signed message, and 4 and 5 refuse the request, if only 4 and 5 restart or only 1, 4 and 5 get the reply before Release",
    all(named(how, who)(n) and {j for j, f, _ in n.refused if f == "start"} == {4, 5} for how, who in (("restart", (4, 5)), ("released", OUT)) for n in [Group()]))
def goes_on(how, who): n = Group(); named(how, who)(n); t, a = n.last; return shifts(n, t.until("shift w"), a)
say("in both cases Shift does not open, and it opens if no holder restarts", not goes_on("restart", (4, 5)) and not goes_on("released", OUT) and goes_on("restart", ()))
say("in both cases Top does not open if all holders send it, or S", all(not named(how, who, top=top)(n) and TOP in n.last[0].log for how, who in (("restart", (4, 5)), ("released", OUT)) for top in ("all", "S") for n in [Group()]))
say("under all rules Top opens on the signed message after all holders have reached Release, on another kept approval and on a new round of approval", named("spare")(Group()) and named("anew")(Group()))
say("under all rules for 6 and 8 (a) with Top from S, it opens on two requests, for two signed messages", all(twice(Group(), c=c) for c in (dict(result="6", approval=False), {})))
def empty(stage):
    n = Group(); a, g, _ = n.group(C=()).pool(m, "sign")
    Ask(n, [a], [g], m).until(change=lambda b: b.each.update({v: x | dict(sum=np.zeros((0, 32), np.uint8)) for v, x in b.each.items()}) if b.stage == stage else None)
    return [r for _, _, r in n.refused] == ["length"] * 5
say("all holders refuse an empty sum of MACs, at the approval and at a list", empty("approve") and empty("list"))
print("honest: %(runs)d runs on %(attempts)d attempts, %(named)d on a named approval, %(chains)d on chains and %(beside)d beside cheaters; %(signed)d signed, each as the standard does" % tally)
print("%d rows with %d plays, %d idle rows; %d of %d checks hold" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), sum(done), len(done)))
sys.exit(0 if all(done) else 1)
