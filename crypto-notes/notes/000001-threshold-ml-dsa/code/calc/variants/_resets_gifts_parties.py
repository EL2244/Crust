"""Parties for resets_gifts_inputs.py: processes of Flurry under the printed rule on gifts and variants A, B1 and B2 (proofs/resets-short-keys.md, Table B).

Keys, shares, sessions, Enter and gift tags are those of specs/reference/flurry.py. G is SHAKE256 on the label and the input, for speed, and pair keys are drawn.
Amounts, marks and ledgers are numbers of 64 bits that wrap. Tests of the base have no name of a rule and are never dropped, apart from the one Take.
The count of a first state is made at Open, where Table D makes it at Offer. Take returns whether its tests passed, which the coordinator can also compute from public values.
"""
import copy
import hashlib
import importlib
import struct
import sys
from pathlib import Path

import numpy as np

from _inputs_kit import Net, Party, Refused, controls, rising, step

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
R, F = importlib.import_module("nilas"), importlib.import_module("flurry")


class Stream:
    def __init__(s, d): s.h, s.at, s.buf = hashlib.shake_256(d), 0, b""
    def read(s, n):
        if s.at + n > len(s.buf): s.buf = s.h.digest(max(2 * len(s.buf), s.at + n, 4096))
        s.at += n
        return s.buf[s.at - n:s.at]


G = R.G = F.G = lambda label, x: Stream(bytes([len(label)]) + label.encode() + x)
b, u64, T, N, CAP, TOP = F.b, F.u64, 3, 5, 8, 1 << 64
BYTE = dict(printed=b"", A=b(1), B1=b(2), B2=b(3))
SK = [R.KeyGen_internal(bytes([i]) * 32) for i in range(1, N + 1)]
RAW, DIGEST = bytes([65, T, N]) + struct.pack("<Q", 1000) + b"".join(k.pk for k in SK), bytes(64)


def on(net, rule): net.met.add(rule); return rule not in net.drop  # for strings that all roles form alike
def base(ok, why):
    if not ok: raise Refused("base: " + why)
def ref(f, *a):
    try: return f(*a)
    except R.Abort as e: raise Refused("base: %s" % e)
def listed(net, rule):
    lst = F.make_list(RAW, DIGEST)
    lst.lid = G("list", RAW + DIGEST + (BYTE[rule] if on(net, "rule in lid") else b"")).read(64)
    return lst
def terms_of(beta, least, gated=0): return struct.pack("<QQB", 1, 900, 4) + b(gated, 32, beta, least)  # the base reads the first two free bytes
def built(terms): base(terms[17:18] != b(1) or terms[18:19] == b"" or terms[18] >= 32, "second free byte")
def account(net, kid, i, life, W):  # the flags act at Finish and at Take alike
    return G("account", kid + b(i) + life * on(net, "life in the account") + b"".join(b(w) + x for w, x in W) * on(net, "W in the account")).read(64)
def wtag(net, k, kid, w, j, life, acct, a, amt, i, to):
    parts = dict(kid=kid, places=b(w, j), life=life, acct=acct, a=u64(a), amt=u64(amt), i=b(i), to=to)
    return G("witness", k + b"".join(v for n, v in parts.items() if on(net, n + " in the tag"))).read(32)
def low(k): return int(k.ledger.view(np.uint64).min())
def less(k, x): k.ledger = (k.ledger.view(np.uint64) - np.full(128, x % TOP, np.uint64)).view(np.int64)
def check_certificate(net, rule, cert):
    lst = listed(net, rule)
    D, kid, pk, terms, who, *vouch = F.read(cert, "set", 64, 1952, "terms", T, *[3309] * T)
    return F.inside(D, lst.all, lst) and F.inside(who, D, lst) and R.fit(terms, lst) and all(
        R.MLDSA_Verify(lst.key[j], F.statement(lst, D, kid, pk, terms), v, F.VOUCH) for j, v in zip(who, vouch))


class Process(Party):
    """One process of party i. Its caller gives the rule, beta and the least size. The disk holds pair keys under lid. States are named by their lives."""

    def __init__(s, net, i, disk, rule, beta, least, corrupt=False, counted=False):
        super().__init__(net, i, corrupt)
        lst, net.epoch = listed(net, rule), getattr(net, "epoch", 0) + 1
        s.i, s.rule, s.own, s.counted, s.B = i, rule, b(beta, least), counted, rule in ("B1", "B2")
        s.states, s.held, s.approved, s.inside, s.kept, s.due = {}, {}, [], False, None, []
        s.p = R.Obj(sk=SK[i - 1], lst=lst, i=i, epoch=net.epoch, count=0, K=dict(disk[lst.lid])) if lst.lid in disk else None

    def copy(s): return copy.deepcopy(s, {id(s.net): s.net, id(s.p.lst): s.p.lst, id(s.p.sk): s.p.sk})
    def approve(s, *what): s.approved.append(what)
    def spend(s, *what): return what in s.approved and not s.approved.remove(what)
    def state(s, by, life, mine=True, done=True):
        k = s.states.get(life)
        base(k and (k.by == by or not mine) and (k.done or not done), "no such state")
        return k
    def count(s, k, first=False, why="base: the count differs", lift=True):  # the store of counts lies outside all copies
        if s.counted:
            store = s.net.__dict__.setdefault("counts", {})
            if k.life in store if first else store[k.life] != k.n:
                s.states.clear()  # a refused call ends the process
                raise Refused(why)
            if lift: k.n = store[k.life] = 0 if first else k.n + 1
    def settle(s):  # a raise that was put off until its tag had left
        try:
            while s.due: s.count(s.states[s.due.pop()])
        except Refused as e: s.net.refused.append((s.name, "settle", e.args[0]))
    def tidy(s):
        for life, k in list(s.states.items()):
            spent = k.done and not k.inv and not k.open and low(k) < F.reserve(F.nu(k.D, s.p.lst))
            if spent and not (s.B and s.keeps("no erasure for budget")): del s.states[life]

    @step("by")
    def offer(s, by):
        base(s.p, "no pair keys under this lid")
        reply, held = F.Offer(s.p, s.fresh(64))
        s.held[reply[:64]] = held
        return reply

    @step("by", "cm", "request")
    def open(s, by, cm, request):
        terms = ref(F.read, request, "set", (64,), 32, 4416, 64, "terms")[-1]
        held = s.held.pop(cm, [])
        built(terms)
        if s.B: s.need(values_at_Open=terms[19:21] == s.own)
        reply, (k,) = ref(F.Open, s.p, held, request)
        k.by, k.done, k.marks, k.open = by, False, {}, 0
        s.count(k, True)
        s.states[k.life] = k
        return reply

    @step("by", "life", "request", "W?")
    def finish(s, by, life, request, W=None):
        k = s.state(by, life, done=False)
        base(not k.done, "finished before")
        del s.states[life]
        reply, _ = ref(F.Finish, s.p, [k], request, s.fresh())
        s.count(k)
        if W is None or s.keeps("W at Finish"): W = [(j, x) for j, x in zip(k.D, F.cut(k.F, 64)) if j != s.i]
        k.done, k.W, k.given, k.marks = True, W, 0, {}
        k.acct, s.states[life] = account(s.net, k.kid, s.i, life, W), k
        return reply

    @step("by", "request")
    def enter(s, by, request):
        base(s.p, "no pair keys under this lid")
        inv, k = ref(F.Enter, s.p, request, s.fresh(64))
        built(k.terms)
        if s.B: s.need(values_at_Enter=k.terms[19:21] == s.own)
        k.by, k.done, k.marks, k.open, k.W, k.acct, k.given = by, True, {}, 0, None, None, 0
        s.count(k, True)
        s.states[inv] = k
        return inv

    @step("by", "life", "j", "acct", "a", "amt", "i", "to")
    def witness(s, by, life, j, acct, a, amt, i, to):
        k, counts = s.state(by, life, False, False), s.keeps("count at Witness")
        last, holds = s.keeps("count is raised last"), s.keeps("count before the tag leaves")
        if not s.inside: s.kept = (by, j, acct, a, amt, i, to) if s.keeps("request in memory first") else None
        if counts and not last and not s.inside: s.count(k, why="count at Witness")
        s.inside = True  # a snapshot may be taken here, and resumes here on the request in its memory, or else on the one that it is sent
        if hasattr(s.net, "paused"): s.net.paused[s.i, life] = s.net.paused.get((s.i, life)) or s.copy()
        s.inside = False
        by, j, acct, a, amt, i, to = s.kept or (by, j, acct, a, amt, i, to)
        base(s.B and 1 <= j <= N and 0 <= i < 256 and len(acct) == len(to) == 64 and 0 <= a < TOP and 0 <= amt < TOP, "form")
        at = (j,) + (acct,) * s.keeps("mark names the account") + (to,) * (not s.keeps("mark names no taker"))
        full = at not in k.marks and len(k.marks) >= CAP
        s.need(requester_at_Witness=k.by == by, finished_or_entered=k.done, j_in_D=j in k.D, j_is_not_w=j != s.i, amt_from_1=amt >= 1,
               amt_range_at_Witness=amt < 1 << 56, a_range_at_Witness=a < 1 << 63, a_reaches_the_mark=k.marks.get(at, 0) <= a)
        if full and s.keeps("cap on marks"):
            s.need(no_mark_is_dropped=False)
            del k.marks[next(iter(k.marks))]
        s.need(approval_at_Witness=lambda: s.spend("witness", life, j, i, amt))
        if s.keeps("mark rises"): k.marks[at] = (a + amt) % TOP
        if counts and last:
            s.count(k, why="count at Witness", lift=holds)
            s.due += [life] * (not holds)
        return wtag(s.net, s.p.K[j], k.kid, s.i, j, k.life, acct, a, amt, i, to)

    @step("by", "life", "i", "to", "amt", "a?", "entries?", "h?")
    def give(s, by, life, i, to, amt, a=None, entries=None, h=None):
        k, gap = s.state(by, life), 0
        asked = s.rule == "B2" or s.rule == "B1" and i == s.i
        if s.B and not s.keeps("the rule asks for witnesses"): asked = a is not None
        if (a is not None) != asked: raise Refused("the rule asks for witnesses")
        base((entries is not None) == asked and len(to) == 64 and 0 <= amt < TOP, "form")
        if asked:
            base(k.acct and 0 <= a < TOP and all(1 <= e[0] <= N for e in entries), "no account, or form")
            W, named = dict(k.W), s.keeps("lives from W")
            if h is None or s.keeps("h formed"): h = (len(k.W) + k.terms[19]) // 2 + 1
            true = lambda w, t, x=None: (w in W or not named) and t == wtag(s.net, s.p.K[w], k.kid, w, s.i, W[w] if named else x or W.get(w, b""), k.acct, a, amt, i, to)
            s.need(given_to_a=k.given <= a, a_range_at_Give=a < 1 << 63, ledger_covers_the_gap=low(k) + k.given >= (a + amt) % TOP,
                   entries_rise=rising([e[0] for e in entries]), h_true_tags=lambda: sum(true(*e) for e in entries) >= h)
            gap = a - k.given
            if not s.keeps("a refused Give changes nothing"): k.given = (a + amt) % TOP
        base(i in k.D and amt < 1 << 56 and low(k) >= amt and s.spend("give", life, i, amt, to), "line 1 of Give")
        s.count(k)
        less(k, amt)
        if asked and s.keeps("gap charged"): less(k, gap)
        if asked and s.keeps("given raised"): k.given = (a + amt) % TOP
        tag = F.gift(s.p.K[i], k.kid, s.i, i, to, amt)
        s.tidy()
        return tag

    @step("by", "life", "inv", "entries", "W?")
    def take(s, by, life, inv, entries, W=None):
        k, name = s.state(by, life), inv
        base((W is not None) == s.B, "form")
        if s.B:
            places = [w for w, _ in W]
            base(all(1 <= w <= N and len(x) == 64 for w, x in W), "form")
            s.need(W_rises=rising(places), W_within_D=set(places) <= set(k.D), W_leaves_out_i=s.i not in places, least_size=len(W) >= k.terms[20])
            acct = account(s.net, k.kid, s.i, inv, W)
            name = acct if s.keeps("gift names the account") else inv
        who = [j for j, _, _ in entries]
        base(k.inv == inv and who and rising(who) and set(who) <= set(k.D) and all(0 <= x < 1 << 56 for _, x, _ in entries), "line 1 of Take")
        if s.keeps("Take once"): k.inv = None
        kept = {j: x for j, x, t in entries if t == F.gift(s.p.K[j], k.kid, j, s.i, name, x)}
        own = 0 if s.rule == "A" and s.keeps("line 3 of A") else kept.pop(s.i, 0)
        less(k, -own - sum(sorted(kept.values(), reverse=True)[T - 1:]))
        if s.B:
            k.W, k.acct, k.given = W, acct, 0
            if not s.keeps("Take keeps marks"): k.marks = {}
        s.tidy()
        return True

    @step("by", "life", "ask")
    def commit(s, by, life, ask):
        reply, nonce = ref(F.Commit, s.p, s.state(by, life, done=False), s.fresh(64), ask)
        s.held[reply[:64]] = nonce
        return reply

    @step("by", "life", "cm", "request", "M")
    def reveal(s, by, life, cm, request, M):
        k, nonce = s.state(by, life), s.held.pop(cm, [])
        base(s.spend("sign", life, M), "not approved")
        reply, s.held["bound", cm] = ref(F.Reveal, s.p, k, nonce, request, b"", M)
        s.count(k)
        k.open += 1
        return reply

    @step("by", "life", "cm", "ops")
    def answer(s, by, life, cm, ops):
        k = s.state(by, life)
        k.open -= 1
        reply = ref(F.Answer, s.p, k, s.held.pop(("bound", cm), []), ops)
        s.tidy()
        return reply


class World:
    """A list, its pair keys and the first processes, with the messages that a coordinator sends. A site is a pair of a process and a life."""

    def __init__(w, net, rule="B1", beta=1, least=4, corrupt=(), D=(1, 2, 3, 4, 5), terms=None, counted=(), late=(), gated=0):
        w.net, w.rule, w.beta, w.least, w.C, w.D, w.counted, w.by = net, rule, beta, least, corrupt, b(*D), counted, "lead"
        w.lst, pair = listed(net, rule), {(i, j): net.rng.bytes(32) for i in range(1, N + 1) for j in range(i, N + 1)}
        w.disk = {i: {w.lst.lid: {j: pair[min(i, j), max(i, j)] for j in range(1, N + 1)}} for i in range(1, N + 1)}
        w.P = {i: w.start(i) for i in D}
        w.make(terms or terms_of(beta, least, gated), late)

    def start(w, i, rule=None): return Process(w.net, i, w.disk[i], rule or w.rule, w.beta, w.least, i in w.C, i in w.counted)
    def known(w, c, j): assert c in w.C; return w.disk[c][w.lst.lid][j]

    def make(w, terms, late=()):
        D, lst, salt = w.D, w.lst, w.net.rng.bytes(32)
        offers = [w.P[i].offer(by=w.by) for i in D]
        w.F = b"".join(o[:64] for o in offers)
        w.kid, w.terms, w.gated, w.row = F.key_id(lst, D, w.F, salt, terms), terms, terms[17] == 1, F.row_of(D)
        a = F.turn(w.kid, D)
        total = R.pack(sum(R.X(x, F.below_q(o[64:4480])) for x, o in zip(a, offers)) % R.Q, 23)
        replies = [w.P[i].open(by=w.by, cm=o[:64], request=F.enc(D) + w.F + salt + total + lst.lid + terms) for i, o in zip(D, offers)]
        w.unit, w.site, w.made, w.head, w.done, w.n = F.start(w.row.B, F.nu(D, lst)), {}, all(replies), None, {}, 0
        if not w.made: return
        ops = b"".join(r[:48] for r in replies)
        w.pk = F.public_key(lst, D, w.kid, w.F, ops, total)
        dealt = [dict(zip([n for n in lst.all if n not in F.free(j, lst)], F.cut(o[4480:], 3680))) for j, o in zip(D, offers)]
        w.e = {i: R.pack((np.zeros((5, 256), np.int64) + sum(R.X(x, F.below_q(d[i])) for x, d in zip(a, dealt) if i in d)) % R.Q, 23) for i in D}
        w.last = {i: ops + F.to(i, D, [r[48:] for r in replies]) + w.e[i] for i in D}
        w.site = {i: (w.P[i], x) for i, x in zip(D, F.cut(w.F, 64))}
        w.first, w.head = dict(w.site), F.enc(D) + w.kid + w.pk + terms
        for i in D:
            if i not in late: w.finish(i)

    def finish(w, i, p=None, **more): w.done[i] = (p or w.P[i]).finish(by=w.by, life=w.first[i][1], request=w.last[i], **more); return w.done[i]
    def cert(w): return w.head + w.D[:T] + b"".join(w.done[i][:3309] for i in w.D[:T])
    def enter(w, i, p=None, rule=None):
        p = p or w.start(i, rule)
        return p, p.enter(by=w.by, request=w.head + w.F + w.e[i] + w.done[i][3309:] + w.net.rng.bytes(32))
    def others(w, i, sites=None): return [(j, x) for j, (_, x) in sorted((sites or w.site).items()) if j != i]
    def name(w, site, W): return account(w.net, w.kid, site[0].i, site[1], W) if site[0].B and on(w.net, "gift names the account") else site[1]
    def ledger(w, *sites): return sum(low(p.states[x]) for p, x in sites if x in p.states) / w.unit  # read only to judge a play

    def ask(w, site, j, acct, a, amt, i, to, by=None, approve=True):
        p, x = site
        if approve: p.approve("witness", x, j, i, amt)
        tag = p.witness(by=by or w.by, life=x, j=j, acct=acct, a=a, amt=amt, i=i, to=to)
        if not hasattr(w.net, "halts"): p.settle()
        return tag
    def tags(w, sites, W, j, acct, a, amt, i, to, want=N, lives=False):
        """Tags of the corrupt places of W, then of the given sites until there are enough."""
        out = [(c, wtag(w.net, w.known(c, j), w.kid, c, j, x, acct, a, amt, i, to), x) for c, x in W if c in w.C]
        for p, x in sites:
            if len(out) < want and p.i not in w.C and (t := w.ask((p, x), j, acct, a, amt, i, to)): out.append((p.i, t, x))
        return [e if lives else e[:2] for e in sorted(out)]
    def give(w, site, i, to, amt, approve=True, **more):
        p, x = site
        if approve: p.approve("give", x, i, amt, to)
        t = p.give(by=w.by, life=x, i=i, to=to, amt=amt, **more)
        return [(p.i, amt, t)] if t else []
    def take(w, site, W, entries): return site[0].take(by=w.by, life=site[1], inv=site[1], entries=sorted(entries), **({"W": W} if site[0].B else {}))

    def sign(w, S, M=b"m", sites=None):
        sites, S, salt, w.n = sites or w.site, b(*S), w.net.rng.bytes(32), w.n + 1
        ask = F.enc(S) + b"".join(sites[i][1] for i in S) + u64(*[w.n] * len(S)) if w.gated else None
        lab, mu = F.label(w.kid, ask) if ask else b"", R.mu_of(R.H(w.pk, 64), b"", M)
        made = [sites[i][0].commit(by=w.by, life=sites[i][1], ask=ask) for i in S]
        if not all(made): return False
        cms = b"".join(m[:64] for m in made)
        g = F.spin(w.kid, mu, S, cms, salt, lab)
        total = R.pack(sum(R.X(x, R.unpack(m[64:], w.row.bw)) for x, m in zip(g, made)) % (1 << w.row.bw), w.row.bw)
        for i in S: sites[i][0].approve("sign", sites[i][1], M)
        got = [sites[i][0].reveal(by=w.by, life=sites[i][1], cm=m[:64], request=F.enc(S) + cms + salt + total, M=M) for i, m in zip(S, made)]
        if not all(got): return False
        ops = F.xor(*got) if ask else b"".join(got)
        zs = [sites[i][0].answer(by=w.by, life=sites[i][1], cm=m[:64], ops=ops) for i, m in zip(S, made)]
        if not all(zs): return False
        sig = R.Combine([R.centre(sum(map(F.below_q, zs)), R.Q)], w.pk, F.challenge_of(w.kid, mu, lab, S, cms, salt, total, ops, w.row)[1], b"", None)
        return bool(sig) and R.Verify(w.pk, w.terms, 150, b"", M, sig)


class Lead(Party):
    """An honest coordinator for gifts. It keeps the live sites, their accounts and lists, copies of ledgers and of given, and the ends that it has asked for."""

    def __init__(s, w):
        super().__init__(w.net, "lead")
        s.w, s.named, s.end, s.wait = w, [], {}, {}
        s.rec = {x: dict(W=w.others(i), acct=account(w.net, w.kid, i, x, w.others(i)), given=0, copy=w.unit) for i, (_, x) in w.site.items()}
        s.where = {x: p for p, x in w.site.values()}

    def invite(s, i, site=None, sites=None):
        w, site = s.w, site or s.w.enter(i)
        W = w.others(i, (sites or w.site) if s.keeps("W names live states") else w.first)
        if not sites and not s.keeps("W is filled up"): W = [(j, x) for j, x in W if x in s.where]  # else a state that has ended keeps its place
        s.where[site[1]], s.wait[site[1]] = site[0], dict(W=W, acct=w.name(site, W), given=0, copy=0, got=[])
        return site

    def gift(s, src, dst, amt, lost=False, false=()):
        """One gift. With lost the tags are asked for and Give is never sent, and false names witnesses that send false tags."""
        w, r, t, (j, i), more = s.w, s.rec[src[1]], s.wait[dst[1]], (src[0].i, dst[0].i), {}
        if amt < 1: return False
        if dst[0].B and s.keeps("no gift to a short list") and len(t["W"]) < w.least: return False
        if w.rule == "B2" or w.rule == "B1" and i == j:
            a = max(s.end.get(r["acct"], 0), r["given"]) if s.keeps("highest end") else r["given"]
            s.end[r["acct"]], got = a + amt, []
            for v, x in r["W"]:
                tag = bytes(32) if v in false else x in s.where and w.ask((s.where[x], x), j, r["acct"], a, amt, i, t["acct"])
                got += [(v, tag)] * bool(tag)
            more = dict(a=a, entries=got if s.keeps("all tags go on") else got[:(len(r["W"]) + w.beta) // 2 + 1])
        if lost: return False
        r["copy"] -= amt + (more["a"] - r["given"] if more and s.keeps("copy lowered by the gap") else 0)
        if more: r["given"] = more["a"] + amt
        out = w.give(src, i, t["acct"], amt, **more)
        if more and not out and not s.keeps("a refused Give names nobody"): s.named.append(j)
        t["got"] += out
        return bool(out)

    def take(s, dst):
        w, t = s.w, s.wait.pop(dst[1])
        ok = w.take(dst, t["W"] if s.keeps("Take repeats W") else w.others(dst[0].i), t["got"])
        own = {j: x for j, x, _ in t["got"]}
        t["copy"] = (0 if w.rule == "A" else own.pop(dst[0].i, 0)) + sum(sorted(own.values(), reverse=True)[T - 1:])
        s.rec[dst[1]], w.site[dst[0].i] = t, dst
        return ok

    def most(s, site):
        """The largest gift that it asks of this state: its copy less the gap."""
        r = s.rec[site[1]]
        return r["copy"] - (max(s.end.get(r["acct"], 0) - r["given"], 0) if s.keeps("amt leaves the gap") else 0)

    def hand(s, i, renewals={}, **more):
        """A planned restart of party i: the old state gives its whole ledger to a state of a new process, and the old process ends.
        Before that, other accounts renew their lists where this keeps them able to give, unless renewals is None. It holds faults at the renewals."""
        old, new = s.w.site[i], s.invite(i)
        if not (s.gift(old, new, s.most(old), **more) and s.take(new)): return False
        ok = all([s.renew(j, **renewals) for j in s.w.D if j != i and new[0].B and renewals is not None and s.short(j, old[0])])
        s.end_process(old[0])
        return ok

    def short(s, j, p):
        """Whether the account of j has a ledger and h live witnesses, and would keep fewer without the process p."""
        r = s.rec[s.w.site[j][1]]
        h = (len(r["W"]) + s.w.beta) // 2 + 1
        return s.w.site[j][1] in s.where and s.most(s.w.site[j]) >= 1 and sum(s.where.get(x, p) is not p for _, x in r["W"]) < h <= sum(x in s.where for _, x in r["W"])

    def renew(s, j, **more):
        """An own gift to a new state in the same process, whose old state stays as a witness."""
        old = s.w.site[j]
        new = s.invite(j, s.w.enter(j, old[0]))
        return bool(s.gift(old, new, s.most(old), **more) and s.take(new))

    def end_process(s, p):
        s.where = {x: q for x, q in s.where.items() if q is not p}
        p.states.clear()

    def hand_all(s):
        """All makers enter anew, hand over in turn while the old processes live, and the old ones end. Gives the number of handovers that passed."""
        w, old = s.w, dict(s.w.site)
        new = {i: w.enter(i) for i in w.D}
        for i in w.D: s.invite(i, new[i], new)
        done = sum(bool(s.gift(old[i], new[i], s.most(old[i])) and s.take(new[i])) for i in w.D)
        for p, x in old.values(): s.end_process(p)
        return done

    def sign(s, S, M=b"m"):
        """None if its copies forbid the session. It lowers each copy by the whole reserve, which is more than the charge."""
        res, recs = F.reserve(len(S) - T + 1), [s.rec[s.w.site[i][1]] for i in S]
        if any(r["copy"] < res for r in recs): return None
        for r in recs: r["copy"] -= res
        return s.w.sign(S, M)
