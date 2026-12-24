#!/usr/bin/env python3
"""Table A of proofs/resets-short-keys.md (Nilas with handles and tags), rule by rule, on the reference code at real parameters.
Run: python3 resets_tags_inputs.py [RULES ...]      (it imports the reference in specs/reference)
Parties take messages. Unless a play says otherwise, T = N = 3, parties 1 and 2 are honest, party 3 is corrupt and the coordinator lies.
A copy is a deep copy of the memory of one process. A share counts as read when the value computed from messages equals the true one, and a forgery when the stock verifier accepts it under a key with all vouches.
A play may also supply or repeat seeds, read a run or tear a store, as its comment says. The plays on the rules of the coordinator have an honest coordinator and no copy.
Each play fails under all rules and works with the rules of its row dropped. Limits are plays outside the premises of Theorem 4, which work under all rules. The last two cut the handles, so that a classical search finds a collision, and the counter to one byte, so that a run draws 255 handles at most.
"""
import sys

from _inputs_kit import controls
from _resets_tags_world import *


def play(f, *a, **k): return lambda net: f(net, *a, **k)


def twice(w, v, vary="salt", old_key=False, hs=None, only=None, mend=None):
    """Party v is copied after Commit. All sign once, and the copy gets a second request with the old openings."""
    who = {i: h for i, h in w.H.items() if not only or i in only}
    hs = w.handles(who) if hs is None else hs
    made = w.commit(who, hs); twin = w.H[v].copy(); rq = w.request(made)
    one, ops, key = w.session(who, made, rq, hs)
    made2, old = dict(made), {i: ops[i] for i in ops}
    if vary == "F": made2[3] = w.commit({}, hs)[3]; old.pop(3, None)
    rq2 = w.request(made2, b"other" if vary == "mu" else b"m", rq["salt"] if vary != "salt" else None, rq["total"] if vary in ("mu", "F", "only salt") else None)
    if vary == "only salt": rq2["salt"] = w.fresh()
    if vary == "sum": rq2["total"] = (rq["total"] + 37) % (1 << w.d.row.bw)
    rep = w.bind({v: twin}, made2, rq2)
    ops2, key2, cd = w.unseal(rq2, w.lab(hs), rep, old, {v: key[v]} if old_key else None)
    if mend: key2[v] = mend(twin, made2[v][0], rep, cd) or key2[v]
    return one, w.answers({v: twin}, made2, rq2, w.lab(hs), ops2, key2)


def replay(net, vary="salt", old_key=False): w = World(net); return w.reads(*twice(w, 1, vary, old_key), 1)
def reflect(net):
    w = World(net)
    return w.reads(*twice(w, 1, mend=lambda twin, name, rep, cd: 1 in rep and xor(rep[1][1][2], tag(net, w.links[3, 1], w.kid, cd, 3, 1))), 1)
def expected(net):
    w = World(net)
    return w.reads(*twice(w, 1, mend=lambda twin, name, rep, cd: (t := twin.expect(run=w.run, by="adv", name=name)) and fold(t.values())), 1)
def printed_steps(net): w = World(net); w.form = "printed"; return w.reads(*twice(w, 1), 1)


def again(w, hs=None, between=lambda hs: hs, twin2=None):
    """Party 1 is copied after Commit and all sign. Then party 2, or twin2, is asked for a new token on the list that between gives, beside the old token of the copy."""
    hs = w.handles(w.H) if hs is None else hs
    made = w.commit(w.H, hs); twin = w.H[1].copy()
    one = w.session(w.H, made, w.request(made), hs)[0]
    who, hs2 = {2: twin2 or w.H[2], 3: w.H[3]}, between(hs)
    made2 = w.commit(who, hs2) | {1: made[1]}
    return one, who | {1: twin}, made2, hs, hs2


def old_list(net, empty=False):
    w = World(net); one, who, made, hs, _ = again(w, [] if empty else None)
    return w.reads(one, w.session(who, made, w.request(made), hs)[0], 1)
def stuck_handle(net, wrap):
    w = World(net, B=2560, width=1 if wrap else 4); h = w.H[2]; h.stuck = w.fresh(64)
    def between(hs):
        held = [w.commit({2: h}, w.handles({2: h}))[2][0] for _ in range(8)] if wrap else []
        for _ in range(300 * wrap):
            if (hd := h.handle(run=w.run, by="adv")) in (None, hs[1]): break
            w.commit({2: h}, [hs[0], hd, hs[2]])  # the cap on nonces refuses, and the handle is gone
        for name in held: h.reveal(run=w.run, by="adv", name=name, salt=w.fresh(), F=[w.fresh(64) for _ in w.S], total=np.zeros((K, 256), np.int64), ctx=b"", M=b"")
        if not wrap: h.handle(run=w.run, by="adv")
        return hs
    one, who, made, hs, _ = again(w, between=between)
    return w.reads(one, w.session(who, made, w.request(made), hs)[0], 1)
def twin_handle(net):  # party 2 is copied with no label open, and its copy draws a handle later
    w = World(net).first(); twin = w.H[2].copy()
    one, who, made, hs, _ = again(w, between=lambda hs: (twin.handle(run=w.run, by="adv"), hs)[1], twin2=twin)
    return w.reads(one, w.session(who, made, w.request(made), hs)[0], 1)
def rejoin(net, told=False):  # the copy brings its token to a new list of the good signer
    for which in (0, 1):
        w = World(net); one, who, made, hs, hs2 = again(w, between=lambda hs: w.handles({2: w.H[2], 3: w.H[3]}))
        use = (hs, hs2)[which]
        if w.reads(one, w.session(who, made, w.request(made), use, **({"lab": w.lab(use)} if told else {}))[0], 1): return True
def same_draw(net):  # party 1 has a stuck source and is copied before Handle
    w = World(net); w.H[1].stuck = w.fresh(64); out = []
    for who in (w.H | {1: w.H[1].copy()}, w.H):
        hs = w.handles(who); made = w.commit(who, hs); out.append(w.session(who, made, w.request(made), hs)[0])
    return w.reads(*out, 1)
def restored(net):  # party 1 is copied, and party 2 restarts
    w = World(net); hs = w.handles(w.H); made = w.commit(w.H, hs); twins = {1: w.H[1].copy(), 3: w.H[3].copy()}; w.H[2].save()
    one = w.session(w.H, made, w.request(made), hs)[0]; w.H[2].restart()
    return w.reads(one, w.session(twins | {2: w.H[2]}, made, w.request(made), hs)[0], 1)
def early_handle(net):
    w = World(net, key=False); got = []
    w.keygen(before=lambda: got.append(w.H[2].handle(run="k", by="adv")))
    return got[0] and w.commit({2: w.H[2]}, [w.fresh(), got[0], w.fresh()])[2][0] is not None
def chosen(net):  # both are copied once; the first copies bind different requests, and the second ones a request that sets a challenge chosen ahead
    w = World(net); row, mu = w.d.row, w.mu(b"m")
    w1 = net.rng.integers(0, 16, (K, 256)); want = R.SampleInBall(H(mu + pack(w1, 4), 48))
    hs = w.handles(w.H); made = w.commit(w.H, hs); twins = {i: h.copy() for i, h in w.H.items()}; ops = {3: w.H[3].runs[w.run].tokens[made[3][0]][1]}
    for i in (1, 2): rq = w.request(made); ops[i] = w.unseal(rq, w.lab(hs), w.bind({i: w.H[i]}, made, rq))[0][i]
    rq = w.request(made); total = Enc((w1 * 523776 - A(w.d.domain)[:, 0]) % Q, row.bw)
    for e, i in zip(spin(w.kid, mu, rq["salt"], rq["F"]), w.S): total = total + X(e, padded(net, w.kid, i, w.lab(hs), ops[i], row.bw)[1])
    out = w.session(twins, made, rq | {"total": total % (1 << row.bw)}, hs)[0]
    return 1 in out and 2 in out and (out[1][2] == want).all()


# ---- lists, pair keys and links ----
def without(w, v, gone, k):
    """The adversary believes that k is the key which v holds for gone. It plays gone itself against a copy of v."""
    w.links[gone, v] = w.links[v, gone] = link_of(w.net, k, w.kid, v, gone)
    return twice(w, v, only=[i for i in w.S if i != gone])
def exposed(w, i):
    """The seed of party i's Offer is supplied, and another run of i is read. Gives a function for the share and the hedge."""
    seed = w.H[i].stuck = w.fresh(64)
    def share():
        w.H[i].stuck = None; w.H[i].offer(name="other", by="adv", lid=w.lid, rho=rho_of(w.d.domain))
        _, hedge, s1, _, _ = draw_share(seed, w.H[i].leak("other")["lasting"], w.lid, i, w.d)
        return X(w.a[i], s1), hedge
    return share
def known_key(net, how):  # party 1 is exposed and stands, and party 2 ends with a key for 1 that the adversary knows
    w = World(net, pair=False, key=False); extra, k = {}, ZERO
    if how == "waiting": pairing(net, w.d, w.H, hold=(2,))
    if how == "planted":
        ct, ss = net.encaps(w.H[2].ek, w.fresh()); k = pair_key(net, ss, w.lid, 1, 2)
        pairing(net, w.d, w.H, change=lambda i, cts: cts | {1: (ct, cts[1][1])} if i == 2 else cts)
    if how == "torn":
        pairing(net, w.d, w.H); x, check = w.H[2].disk[w.lid]; w.H[2].disk[w.lid] = (x[:3] + (x[3] | {1: ZERO},), check); w.H[2].restart()
    if how == "other list":
        pairing(net, w.d, w.H); u = World(net, hosts={1: Host(net, 4, True), 2: w.H[2], 3: w.H[3]}, key=False)
        k, k3, extra = u.H[1].stores[u.lid][3][2], u.H[3].stores[u.lid][3][2], {"at2": {"store": u.lid}}
    share = exposed(w, 1)
    if not w.keygen(**extra): return False
    s1, three = share()[0], w.H[3].runs["k"].link
    for link in ([link_of(net, k3, w.kid, 2, 3)] if extra else []) + [three[2]]:  # party 3 tries its link from the other list, and then its own
        three[2] = link; w.read(3, three)
        if w.forge([s1, w.solve(*without(w, 2, 1, k), 2), w.share(3)]): return True
def false_kem(net):  # the list holds a KEM key of the adversary at the place of party 2, which is exposed
    hosts = {i: Host(net, i, i == 3) for i in (1, 2, 3)}; dk, ek = net.pair("kem")
    w = World(net, hosts=hosts, eks=[hosts[1].ek, ek, hosts[3].ek], key=False); share = exposed(w, 2)
    if not w.made[1] or not w.keygen(): return False
    return w.forge([share()[0], w.solve(*without(w, 1, 2, pair_key(net, net.decaps(dk, w.made[1][2][0]), w.lid, 1, 2)), 1), w.share(3)])
def one_kem_key(net, same=True):  # places 2 and 4 share a KEM key; place 3 sends to 4 the ciphertext that 1 made for 2; the run at 4 is read
    hosts = {i: Host(net, i, i == 3) for i in (1, 2, 3)}; hosts[4] = Host(net, 4, dk=(hosts[2].dk, hosts[2].ek) if same else None)
    w = World(net, T=4, hosts=hosts, pair=False, key=False); seen = {}
    def change(i, cts):
        if i == 2 and 1 in cts: seen[0] = cts[1][0]
        return cts | {3: (seen[0], hosts[3].sign(w.lid + b(3, 4) + seen[0], PAIR))} if i == 4 and seen else cts
    pairing(net, w.d, w.H, change=change)
    if not w.keygen(): return False
    link = w.H[4].leak("k")["link"]; w.read(4, {1: link[1]}); w.links[2, 1] = link[3]
    hs = w.handles({1: w.H[1]}); made = w.commit({1: w.H[1]}, hs); twin = w.H[1].copy()
    return w.reads(*[w.session({1: h}, made, w.request(made), hs)[0] for h in (w.H[1], twin)], 1)
def copied_ciphertext(net):  # place 2 is corrupt and sends to 3 the ciphertext of place 1
    w = World(net, bad=(2,), pair=False, key=False)
    pairing(net, w.d, w.H, change=lambda i, cts: cts | {2: (cts[1][0], w.H[2].sign(w.lid + b(2, 3) + cts[1][0], PAIR))} if i == 3 else cts)
    return w.keygen() and w.H[3].runs["k"].link[1] == w.H[3].runs["k"].link[2]
def second_pair(net):  # nobody is corrupt; a second Pair at party 1, after the others have joined, and then an honest coordinator
    def setup(w):
        pairing(net, w.d, w.H, hold=(1,))
        w.H[1].pair(lid=w.lid, claims={j: w.H[j].claim(lid=w.lid) for j in (2, 3)}); w.H[1].join(lid=w.lid, cts={})
    w, c, cert, sign = lead(net, setup=setup)
    return cert and not any([sign() for _ in range(3)])
def other_run(net, what):  # a run of party 2 under another key is read
    w = World(net, key=False); w.keygen("first"); seen = w.H[2].leak("first"); w.keygen("k")
    if what == "link": w.links[2, 1] = seen["link"][1]; return w.reads(*twice(w, 1, only=(1, 3)), 1)
    return "K" in seen and w.reads(*without(w, 1, 2, seen["K"][1]), 1)
def flurry_read(net, apart=False):
    """The source of lists hands one encoded list with one set of KEM keys to both designs, and the pair keys of party 2 in Flurry are read. Both designs share the stores of a lid.
    With apart Flurry has stores and a record of pairings of its own, and party 2 is first sent there the signed ciphertext that party 1 made for Nilas."""
    w = World(net); hosts = {i: h.copy() for i, h in w.H.items()} if apart else w.H
    for h in hosts.values() if apart else (): h.disk, h.stores, h.passed, h.runs = {}, {}, set(), {}
    u = World(net, hosts=hosts, design="flurry", pair=not apart, key=False)
    if apart:
        made = pairing(net, u.d, hosts, change=lambda i, cts: {1: w.made[1][2]} if i == 2 else cts)
        hosts[2].join(lid=u.lid, cts={1: made[1][2]})  # this passes only if the Join before it was refused
    return w.reads(*without(w, 1, 2, hosts[2].stores[u.lid][3][1]), 1)
def two_domains(net, form="tags"):  # the seed of each honest Offer serves again, unseen, in a second domain
    w = World(net, key=False, form=form); u = World(net, hosts=w.H, domain=bytes([1] * 32), form=form, key=False); got = {}
    for i in (1, 2):
        w.H[i].stuck = w.fresh(64)
        one, two = (w.H[i].offer(name=("x", k), by="adv", lid=x.lid, rho=rho_of(x.d.domain))[1] for k, x in enumerate((w, u)))
        got[i] = two_matrices(A(w.d.domain) - A(u.d.domain), one - two)
    for i in (1, 2): del w.H[i].runs["x", 0]  # this offer stands for the one that makes the key
    return w.keygen() and w.forge([X(w.a[i], got[i]) for i in (1, 2)] + [w.share(3)])
def foreign_key(net):  # a key of a second deployment on the same encoded list is shown to a verifier of the first
    w = World(net, key=False); u = World(net, hosts=w.H, domain=bytes([1] * 32))
    return Verifier(net, w.d).check(**u.cert, digest=digest(net, u.d))
def in_turn(w): return w.forge([w.solve(*twice(w, v), v) for v in (1, 2)] + [w.share(3)])
def printed_key(net):
    w = World(net, key=False); u = World(net, hosts=w.H, form="printed")
    return Verifier(net, w.d).check(**u.cert) and in_turn(u)


# ---- the budget ----
def spend(net): w = World(net, B=1280); [w.plain() for _ in range(30)]; return w.over(1)
def at_once(net):  # as many requests as the cap L allows are bound before the first Answer
    w = World(net, B=1280); held = []
    for _ in range(30): hs = w.handles(w.H); made = w.commit(w.H, hs); rq = w.request(made); held.append((made, rq, w.lab(hs), w.bind(w.H, made, rq)))
    for made, rq, lab, rep in held: w.answers(w.H, made, rq, lab, *w.unseal(rq, lab, rep)[:2])
    return w.over(1)
def refunds(net):  # party 1 resumes from one snapshot on new nonces; party 2 runs once and is sent false keys
    w = World(net, B=1280); snap = w.H[1].copy()
    for _ in range(30):
        who = w.H | {1: snap.copy()}; hs = w.handles(who); made = w.commit(who, hs); w.session(who, made, w.request(made), hs, false=(2,))
    return w.over(1)
def above(net):
    for _ in range(12):
        w = World(net, B=250, P=250); [w.plain() for _ in range(3)]
        if w.over(1): return True
def fill(net): w = World(net, B=1280); [w.H[1].handle(run="k", by="adv") for _ in range(9)]; return len(w.H[1].runs["k"].handles) > 4


# ---- an honest coordinator ----
def lead(net, N=3, T=3, bad=(), S=None, setup=None, **par):
    w = World(net, N, T, bad, not setup, False, **par)
    if setup: setup(w)
    c = Coordinator(net, w.d, w.H, S or w.S); cert = c.keygen("k")
    def sign(M=b"m", slow=False):
        for j in c.S: w.H[j].approve("k", b"c", M)
        sig = c.sign(b"c", M, slow); return bool(sig) and R.MLDSA_Verify(c.pk, M, sig, b"c")
    return w, c, cert, sign
wrong = lambda w, c: any(not any(w.H[j].corrupt for j in names) for names in c.named + [[j] for j in c.aside])
def false_tags(net, to, more=0, **par):
    w, c, _, sign = lead(net, bad=(3,), **par)
    c.lie = lambda what, j, r: (r[0], r[1] | {i: w.fresh() for i in to}) if what == "reveal" and j == 3 else r
    sign(); c.lie = lambda what, j, r: r; [sign() for _ in range(more)]
    return wrong(w, c)
def false_response(net, judge=wrong):
    w, c, _, sign = lead(net, bad=(3,)); c.lie = lambda what, j, r: r + (np.arange(256 * L).reshape(L, 256) == 7) if what == "answer" and j == 3 else r
    sign(); return judge(w, c)
def pair_at_two(net):
    w, c, _, sign = lead(net, T=2, bad=(3,), S=[1, 3]); c.lie = lambda what, j, r: (r[0], {1: w.fresh()}) if what == "reveal" and j == 3 else r
    sign(); return c.named == [[1, 3]]
def three(net): w, c, _, sign = lead(net); [sign() for _ in range(3)]; return wrong(w, c)
def overtaken(net):  # a Reveal may overtake the Answer of the session before it
    w, c, _, sign = lead(net, B=1200); sign(slow=True); sign(); c.slow.pop()(); sign()
    return wrong(w, c)
def overlap(net, late=None): w, c, _, sign = lead(net); c.commit(3, late); return sum(sign() for _ in range(3)) < 2
def ahead(net): w, c, _, sign = lead(net, B=6400); c.commit(20); return wrong(w, c)
def stranger(net): w, c, _, sign = lead(net, B=1280); sign(); [w.H[1].handle(run="k", by="stranger") for _ in range(4)]; sign(); return wrong(w, c)
def stocked(net): w, c, _, sign = lead(net, B=1280); c.stock(5); sign(); sign(); return wrong(w, c)
def handle_first(net): w, c, _, sign = lead(net, B=1280); c.stock(4); c.send_list(); c.stock(1); return wrong(w, c)
def never_replaced(net):  # two sessions with a false seal stay open
    w, c, _, sign = lead(net, bad=(3,), B=1280); c.lie = lambda what, j, r: (r[0], r[1] | {1: w.fresh()}) if what == "reveal" and j == 3 else r
    return not any([sign() for _ in range(4)]) and not c.retired
def to_the_end(net):
    w, c, _, sign = lead(net, B=1280)
    while not c.retired and not c.aside: sign()
    return wrong(w, c)
def after_peak(net, unused=False):  # the first challenge of a key lies above the peak
    while True:
        w, c, _, sign = lead(net, B=250, P=250); sign()
        if c.above: break
    while not c.retired and not c.aside: sign()
    return c.retired and c.n < w.d.row.L and not c.ledger.any() if unused else wrong(w, c)


# ---- limits ----
def both(net): w = World(net); hs = w.handles(w.H); made = w.commit(w.H, hs); twins = {i: h.copy() for i, h in w.H.items()}; return w.reads(*[w.session(x, made, w.request(made), hs)[0] for x in (w.H, twins)], 1)
def alone(net): w = World(net, bad=(2, 3)); return w.reads(*twice(w, 1), 1)
def alone_handle(net, repeats=True, early=False):  # party 1 is copied between Handle and Commit or, with early, before Handle; both versions are served one seed, unseen
    w = World(net, bad=(2, 3)).first(); hs, out = w.handles({} if early else {1: w.H[1]}), []
    if repeats: w.H[1].stuck = w.fresh(64)
    for h in (w.H[1].copy(), w.H[1]):
        if early: hs = [h.handle(run=w.run, by="adv")] + hs[1:]
        made = w.commit({1: h}, hs); out.append(w.session({1: h}, made, w.request(made), hs)[0])
    return w.reads(*out, 1)
def parked(net, held="tokens"):
    """Copies of 2 and of 1 at different times, with signed sessions between them. The copy of 1 holds a token. That of 2 holds a token, a handle, the unspent empty list or nothing of the label."""
    w = World(net); hs = [] if held == "empty" else w.first().handles(w.H if held != "nothing" else {}); late = held != "tokens"; made = None if late else w.commit(w.H, hs)
    two = w.H[2].copy(); [w.plain() for _ in range(3)]
    if held == "nothing": hs = w.handles(w.H); two.handle(run=w.run, by="adv")
    if late: made = w.commit(w.H, hs)
    twins = {1: w.H[1].copy(), 2: two, 3: w.H[3].copy()}; [w.plain() for _ in range(3)]
    made2 = made | ({2: w.commit({2: two}, hs)[2]} if late else {})
    one, other = w.session(w.H, made, w.request(made), hs)[0], w.session(twins, made2, w.request(made2), hs)[0]
    return w.reads(one, other, 1) if late else w.forge([w.solve(one, other, 1), w.solve(one, other, 2), w.share(3)])
def kept_tags(net):  # one copy at a time: a copy binds a second request and is deleted, and its tags serve the next copy
    w = World(net); lists = [w.handles(w.H) for _ in range(2)]; made = [w.commit(w.H, hs) for hs in lists]
    rqs = [[w.request(m), w.request(m)] for m in made]; third = [w.H[3], w.H[3].copy()]; got, rep = {}, {}
    def step_(v, k, answer):
        pair = [w.H[v], w.H[v].copy()]; out = []
        for x in (0, 1):
            r = rep.setdefault((k, x), w.bind({3: third[x]}, made[k], rqs[k][x])); r |= w.bind({v: pair[x]}, made[k], rqs[k][x])
            if answer: ops, key, _ = w.unseal(rqs[k][x], w.lab(lists[k]), r); out.append(w.answers({v: pair[x]}, made[k], rqs[k][x], w.lab(lists[k]), ops, key))
        if answer: got[v] = w.solve(*out, v)
    step_(2, 0, False); w.plain(); step_(1, 0, True); step_(1, 1, False); w.plain(); step_(2, 1, True)
    return w.forge([got[1], got[2], w.share(3)])
def collide(net, size, known=True, calls=1 << 14):
    """Two seeds with one handle (proofs/resets-lift-short-keys.md, section 4). Party 2 is never copied. Its origin is exposed, and the seeds of its first two Handles are supplied. With known = False the search runs on a wrong hedge.
    A classical search of at most calls hashes on each side looks for the seeds. Party 2 then holds the spent handle again and binds a second request on the label, beside a copy of party 1."""
    w = World(net, key=False, size=size, width=1); share = exposed(w, 2); w.keygen(); (s2, hedge), h = share(), w.first().H[2]
    if not known: hedge = w.fresh(64)
    seen = {handle_of(net, w.d, x, hedge, w.kid, 0): x for x in (w.fresh(64) for _ in range(calls))}
    one_, two_ = next(((seen[hd], x) for x in (w.fresh(64) for _ in range(calls)) if (hd := handle_of(net, w.d, x, hedge, w.kid, 1)) in seen), (w.fresh(64), w.fresh(64)))
    def drawn(seed, who): h.stuck = seed; hs = w.handles(who); h.stuck = None; return hs
    one, who, made, hs, _ = again(w, drawn(one_, w.H), lambda hs: (drawn(two_, {2: h}), hs)[1])
    return w.forge([w.solve(one, w.session(who, made, w.request(made), hs)[0], 1), s2, w.share(3)])
def repeats_alone(net, size):
    """The same with nobody exposed and no seed supplied. Party 2 commits on lists that differ in its own handle alone, until a handle comes again or its counter ends. Wins if the share of 1 is read."""
    w = World(net, size=size, width=1).first(); hs, got = w.handles(w.H), {}
    while hs[1] not in got:
        got[hs[1]] = w.commit({2: w.H[2]}, hs)[2]; hs = [hs[0], w.H[2].handle(run=w.run, by="adv"), hs[2]]
        if hs[1] is None: return False
    made = w.commit(w.H, hs); twins = {1: w.H[1].copy(), 2: w.H[2], 3: w.H[3].copy()}; old = made | {2: got[hs[1]]}
    return w.reads(w.session(w.H, made, w.request(made), hs)[0], w.session(twins, old, w.request(old), hs)[0], 1)


TABLE = (
    ("form", "the form: printed steps on a run of the variant read a share", [printed_steps]), ("prefix", "the prefix: a read of pair keys on the list of Flurry gives a share", [flurry_read, play(flurry_read, True)]),
    ("lid covers rho", "rho in lid: one seed in two domains gives a forgery", [two_domains]), 
    ("own KEM key at Claim, own KEM key at Pair, own KEM key at Join", "the own KEM key at Claim, Pair and Join: a forgery", [false_kem]), ("claims, own KEM key at Pair, own KEM key at Join", "claims, and the own KEM key at Pair and Join: a forgery", [false_kem]),
    ("signed ciphertexts", "signed ciphertexts: a forgery", [play(known_key, "planted")]), ("one Pair", "one Pair: sessions of honest parties stall", [second_pair]), ("check value", "the check value: a forgery", [play(known_key, "torn")]),
    ("KEM keys distinct, pair key names places, link names places", "places in pair key and link, and distinct KEM keys: a share", [one_kem_key]),
    ("store of Join", "the store of Join: a forgery", [play(known_key, "waiting")]), ("store of this lid", "the store of this lid: a forgery", [play(known_key, "other list")]),
    ("K stays with the host", "K with the host: a share", [play(other_run, "K")]), ("link names kid", "kid in the link: a share", [play(other_run, "link")]),
    ("restart ends runs", "a restart ends runs: a share", [restored]), ("requester", "the requester: an honest party looks silent", [stranger]), ("handle cap", "the cap on handles: a run holds more handles than the cap", [fill]),
    ("drawn range", "the range of drawn: a share", [play(stuck_handle, True)]), ("drawn in handle", "drawn in the handle: a share", [play(stuck_handle, False)]), ("seed in handle", "the seed in the handle: a share", [twin_handle]),
    ("held", "a held handle: a share", [old_list]), ("spent", "a spent handle: a share", [old_list]), ("empty once", "the empty list once: a share", [play(old_list, True)]),
    ("lab in draw", "lab in the draw: a share", [same_draw]), ("cd covers lab, lab in commitment", "lab in cd and in the commitment: a share", [rejoin]), ("lab kept", "lab with the nonce: overlapping sessions stall", [overlap]),
    ("cap reads P", "the cap at P: an honest party looks silent", [ahead]), ("reserve fits", "the test of the reserve: the budget is passed", [spend]), ("reserve taken", "the reserve is taken: the budget is passed", [at_once]),
    ("cd covers mu", "mu in cd: a share", [play(replay, "mu", True)]), ("cd covers F", "F in cd: a share", [play(replay, "F", True)]), ("cd covers salt", "the salt in cd: a share", [play(replay, "only salt", True)]),
    ("cd covers sum", "the sum in cd: a share", [play(replay, "sum", True)]), ("tag names cd", "cd in the tag: a share", [play(replay, "salt", True)]), ("tag names direction", "sender and receiver in the tag: a share", [reflect]),
    ("seal", "the seal: a challenge chosen ahead is answered", [chosen]), ("key test", "the test of the key: a share", [replay]), ("no step shows tags", "no step shows expected tags: a share", [expected]),
    ("reserve stays at an abort", "the reserve stays at an abort: the budget is passed", [refunds]), ("peak", "the peak test: the budget is passed", [above]), ("refund at the peak", "the refund at the peak: an honest party looks silent", [after_peak]),
    ("nobody aside above the peak", "no setting aside above the peak: honest parties look silent", [after_peak]), ("handles within the cap", "the cap on handles at the coordinator: honest parties look silent", [stocked]),
    ("handles count until the Commit replies", "handles count until the Commit replies: honest parties look silent", [handle_first]), ("replace once nothing waits", "the key is replaced once nothing waits: a stall", [never_replaced]),
    ("unused handles", "unused handles: an honest party looks silent", [three]), ("credit after replies", "credit after the replies: an honest party looks silent", [overtaken]),
    ("file by list", "filing by list: sessions stall", [play(overlap, 2)]), ("a false seal names nobody", "a false seal names nobody: a false name", [play(false_tags, (1,))]),
    ("false seals name no pair", "false seals name no pair: a pair with no cheater", [play(false_tags, (1, 2))]), ("a false seal stays open", "a false seal stays open: an honest party looks silent", [play(false_tags, (1,), 1, B=640)]),
    ("retire at P", "no Reveal without P: an honest party looks silent", [to_the_end]), ("forward above the peak", "forwarding above the peak: the key retires with no charge", [play(after_peak, True)]), ("test under lab", "pads under lab: a false name", [false_response]),
    ("verifier forms lid", "the verifier forms lid: a key of another domain passes", [foreign_key]), ("verifier takes one form", "one form at the verifier: a forgery under a printed key", [printed_key]))
IDLE = (
    ("claims", "the claims alone", [false_kem]), ("own KEM key at Claim", "the own KEM key at Claim alone", [false_kem]), ("own KEM key at Pair, own KEM key at Join", "the own KEM key at Pair and Join", [false_kem]),
    ("distinct ciphertexts", "distinct ciphertexts", [copied_ciphertext]), ("KEM keys distinct", "distinct KEM keys alone", [one_kem_key]),
    ("KEM keys distinct, pair key names places", "places in the pair key, beside those in the link", [one_kem_key]), ("KEM keys distinct, link names places", "places in the link, beside those in the pair key", [one_kem_key]),
    ("pair key names places, link names places", "places in both, with distinct KEM keys", [one_kem_key, play(one_kem_key, False)]), ("opened", "Open before Handle", [early_handle]),
    ("cd covers lab", "lab in cd alone", [rejoin]), ("lab in commitment", "lab in the commitment alone", [rejoin]), ("lab formed", "lab from the nonce and not from the request", [play(rejoin, True)]))
LIMITS = (("both honest signers copied in one session: a share", both), ("two corrupt signers and a copy that holds a nonce: a share", alone), ("two corrupt signers, a copy that holds a handle and a source that repeats: a share", alone_handle),
          ("two corrupt signers, a copy that holds neither nonce nor handle and a source that repeats: a share", play(alone_handle, early=True)),
          ("a label held back across two copies, with its tokens: a forgery", parked), ("a label held back across two copies, the first with a handle and the second with a token: a share", play(parked, "handles")),
          ("the empty list held back across two copies, unspent at the first: a share", play(parked, "empty")), ("one copy at a time, with kept tags on two open labels: a forgery", kept_tags),
          ("the printed form, one seed in two domains: a forgery", play(two_domains, "printed")),
          ("handles cut to 3 bytes, an exposed signer and two supplied seeds with one handle: a forgery", play(collide, 3)),
          ("handles cut to 1 byte, nobody exposed and no seed supplied, a handle that comes again: a share", play(repeats_alone, 1)))
CONTROLS = (("two copies in one session, the first made with no label open: a share", play(parked, "nothing")),
            ("two corrupt signers, a copy that holds a handle and a sound source: a share", play(alone_handle, False)),
            ("two corrupt signers, a copy that holds neither and a sound source: a share", play(alone_handle, False, True)),
            ("the same search for two seeds on handles of 32 bytes: a forgery", play(collide, 32)), ("the same search on handles of 3 bytes with a wrong hedge: a forgery", play(collide, 3, False)),
            ("handles of 3 bytes, nobody exposed and no seed supplied, a handle that comes again: a share", play(repeats_alone, 3)))


def signs(count, N=3, T=3, S=None, ahead=1, restart=False):
    def run(net):
        w, c, cert, sign = lead(net, N, T, S=S); ok = Verifier(net, w.d).check(**cert) == c.pk; done = 0
        for k in range(count):
            if k % ahead == 0: c.commit(ahead)
            done += sign(b"m%d" % k)
        if restart:
            [h.restart() for h in w.H.values()]; c = Coordinator(net, w.d, w.H, c.S); ok &= Verifier(net, w.d).check(**c.keygen("k2")) == c.pk
            [w.H[j].approve("k2", b"", b"x") for j in c.S]; ok &= R.MLDSA_Verify(c.pk, b"x", c.sign(b"", b"x"), b"")
        print("%d of %d, %d list(s) ahead%s: %d of %d sessions verify; refusals: %s" % (T, N, ahead, ", a restart and a new key" * restart, done, count, sorted({r for _, _, r in net.refused}) or "none"), flush=True)
        return ok and done >= count - 1 and not net.refused and not c.named and not c.aside
    return run


def four_open(net):
    w, c, _, sign = lead(net); [sign(b"m%d" % k, True) for k in range(4)]; done = sum(R.MLDSA_Verify(c.pk, b"m%d" % k, c.slow[k]() or b"", b"c") for k in (3, 2, 1, 0))
    print("3 of 3, four open Reveals answered in reverse: %d of 4 sessions verify; refusals: %s" % (done, sorted({r for _, _, r in net.refused}) or "none"), flush=True)
    return done == 4 and not net.refused and not c.aside and c.open == 0


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    only = sys.argv[1:]; pick = lambda rows: [r for r in rows if not only or r[0] in only]
    controls(check, pick(TABLE), pick(IDLE), [] if only else [signs(20), signs(12, ahead=4, restart=True), signs(10, T=2, S=[1, 3]), signs(10, N=5, T=4, S=[1, 2, 4, 5], ahead=2), four_open], Links)
    if not only: check("a false response names its sender, and at T = 2 a false seal names the pair", false_response(Links(0), lambda w, c: c.named == [[3]]) and pair_at_two(Links(1)))
    for text, f in () if only else LIMITS: n = sum(bool(f(Links(s))) for s in range(3)); check("limit, under all rules: %s in %d of 3" % (text, n), n == 3)
    for text, f in () if only else CONTROLS: n = sum(bool(f(Links(s))) for s in range(3)); check("control: %s in %d of 3" % (text, n), n == 0)
    print("%d plays in %d rows that work, on %d rules, %d idle rows and %d limits" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(IDLE), len(LIMITS)))
    sys.exit(0 if all(good) else 1)
