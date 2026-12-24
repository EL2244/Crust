#!/usr/bin/env python3
"""Plays against Table 1 of proofs/glaze-lasting-links.md and further rules of links, on the small models of _lasting_links.py (trees and rows) and _lasting_links_samples.py (samples).

Run: python3 lasting_links_toy.py   (from code/calc/variants; needs numpy; a few minutes)
Real: meetings, counts, trees and their check, rows, samples, the test of a link, pins, ends, restarts, the anchor run, and sessions up to Check, at degree 8 for 3 of 6.
Ideal: frames, set-ups of transfers, and calls, whose check tests the one digit on which the owner bets. Key, shares, ties and a first anchor are dealt, and nothing is signed.
The coordinator and parties 4 and 5 are corrupt, and the caller allows each new link. They also see the place of the first tree that fails in a turn, which only trees_again reads.
A play works if the adversary has a false claim passed, or gets the phase of an honest party, the key of a half, or an exact relation on its share, own secret, masks or hidden seeds,
or on the noise of anchors. The phase counts as shown if a product share fits its true value and no decoy, as in lasting_pool_toy.py. A share, an own secret or the key is compared whole.
Sixteen rows ask less: three count failed verdicts against lives, three ask that an end between honest parties ends, one that a link between them does not come about,
one that an untested end is loaded, one that a link stands on a long own secret, one that a half of two honest parties ends, one that links pass the starts,
two that a half on false trees serves, two that an end on false trees gets ready, and one that digits repeat the bits of a key.
Rules of the session itself are played in lasting_pool_toy.py and lasting_samples_toy.py. No row here drops one of them, and the models here leave some out, among them the tag on the store,
K2 and the two that a net with the field strict adds (_lasting_session.py). Sessions on rows take one early test, and two only in the plays on Run2.
"""
import copy
from math import comb

import lasting_pool_toy as on_rows
import lasting_samples_toy as on_samples
from _inputs_kit import Net, controls
from _lasting_links_samples import *
from lasting_pool_toy import BAD, claims, early_err, false_sum, keep_dg, leak, retag, shift, short_z

BASE = {x for t in (on_rows.TABLE, on_rows.IDLE, on_samples.TABLE, on_samples.IDLE) for row in t for x in row[0].split(", ")}
Plain = on_samples.Run.__mro__[1]


class Met(set):
    def add(s, x): return None if x in BASE else set.add(s, x)


class LNet(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.reading = Met(), "count"


def begin(n, takeout=False, kind=Proc, make=world, stored=False):
    n.world = make(n)
    n.pr = [kind(n, i, n.world[0][i], i in BAD, takeout=takeout and i == 0, stored=stored and i == 0) for i in range(N)]
    n.names = {}
    return n.pr


def greet(a, b):
    if b.i not in a.tr or a.i not in b.tr or a.tr[b.i]["name"] != b.tr[a.i]["name"]:
        x, y = a.hello(j=b.i), b.hello(j=a.i)
        a.met(j=b.i, value=y), b.met(j=a.i, value=x)


holds = lambda a, b: a.i in b.own and a.hold.get(b.own[a.i]["lid"], {}).get("alive")


def turn(a, b, until=None, bet=None):
    """A turn that gives a a new holder's half toward b."""
    greet(a, b)
    b.allow(a.i, "turn")
    log = dict(turn=a.turn(h=b.i))
    log["sprout"] = b.sprout(j=a.i, **log["turn"], **(dict(bet=bet) if bet else {}))
    if log["sprout"] is not None and until is None:
        log["prune"] = a.prune(h=b.i, **log["sprout"])
    return log


def link(n, a, b, until=None, **hook):
    """A link from prover a to verifier b. It gives the messages, and stops at a refusal."""
    greet(a, b)
    if not holds(a, b) and getattr(n, "turns", False) and holds(b, a):
        turn(a, b)
    if not holds(a, b):
        transfers(a, b)
    a.allow(b.i)
    on = lambda name, m: hook.get(name, lambda m: m)(m)
    log = dict(start=b.start(j=a.i))
    ln = log["ln"] = b.making[a.i]["ln"]
    for name, f in (("commit", lambda: a.commit(h=b.i, **on("start", log["start"]))), ("seed", lambda: b.seed(j=a.i, **on("commit", log["commit"]))),
                    ("open", lambda: a.open(ln=ln, h=b.i, seed=log["seed"])), ("test", lambda: b.test(j=a.i, **on("open", log["open"])))):
        log[name] = f()
        if log[name] is None or name == until:
            return log
    n.names[a.i, id(b)] = ln
    return log


def meet(n, S, ps=None):
    """Links for each direction in S whose verifier has no live end."""
    ps = ps or n.pr
    for h in S:
        for j in S:
            if j != h and not (j in ps[h].v and ps[h].v[j]["alive"] and ps[h].v[j]["ln"] in ps[j].p):
                link(n, ps[j], ps[h])


class Run(Plain):
    kind = Session

    def __init__(r, n, S, ps=None, until=None, names=None, **hook):
        ps = ps or n.pr
        meet(n, S, ps)
        n.ps = {i: r.kind(ps[i]) for i in S}
        more = hook.pop("to start", lambda r, i, m: m)
        hook["to start"] = lambda r, i, m: more(r, i, dict(m, links={h: ps[h].v.get(i, {}).get("ln") for h in S if h != i}))
        super().__init__(n, S, "late", until=until, **hook)


def ready(n, S, ps=None, R=Run):
    for _ in range(8):
        r = R(n, S, ps)
        if r.ok:
            return r


def signs(n, S, ps=None, R=Run):
    r = ready(n, S, ps, R)
    return r is not None and r.true() and r.check(0, claims(r)) and r.check(1, claims(r)[:1])


HOLD = {"to multiply": keep_dg}
def hidden_z(r, out): out[4] = (out[4] - r.p[4].G.dot(r.p[4].off)) % Q
def reach(n, **hook):
    """A session of parties 0, 4 and 5 up to Multiply. It runs again if a public test such as K3 stopped it before any digit was read."""
    for _ in range(4):
        r = Run(n, [0, 4, 5], until="multiply", **hook)
        if r.sent("early") is not None or r.sent("start") is None:
            break
    return r


cheat = lambda n, cols: leak(reach(n, upload=shift(), project=hidden_z, early=false_sum("early", early_err, "guess", cols), **HOLD))
LAST = (2 * K - 2, 2 * K - 1, 2 * K)


def guess(c, g):
    """Hooks that bet column c on the digit g."""
    def up(r, out):
        d = out[4]["hand"][0][0]
        d[0][0][c] = (d[0][0][c] + 1) % Q
        out[4]["hand"][0] = d, r.p[4].tag(0, 4, 0, r.p[4].sid, d)

    def test(r, out):
        p = r.p[4]
        W = np.concatenate([p.lam * p.w[0] % Q, p.w[1]]).reshape(-1, K).dot(ENC.T) % Q
        tags = (W * np.concatenate([p.st["p"][0][1], p.rows[0][1]])).sum(0) + p.cover[0][0][1]
        tags[c] -= g * W[10][c]
        out[4][0] = retag(p, 0, (out[4][0][0][0], H("tags", (p.dg,), tags % Q)))
    return dict(upload=up, early=test)


def scan(n, after=None, takeout=False, columns=LAST, stored=False, first=None):
    """Party 4 scans three digits, one guess in a session. after acts on the process of party 0 after each failure, and first once before the scan. Then it passes a long shift."""
    begin(n, takeout, stored=stored)
    meet(n, [0, 4, 5])
    if first:
        first(n.pr[0])
    if takeout:
        n.pr[0].stop()
    if takeout == "written":
        n.pr[0].put_away()
    cols = {}
    for c in columns:
        for g in range(2**B):
            if reach(n, **guess(c, g)).sent("multiply") is not None:
                cols[c] = g
                break
            if after:
                after(n.pr[0])
    return cheat(n, cols if columns == LAST else {c: cols.get(columns[0], 0) for c in LAST})


def same_digit(n):
    """One guess for all columns, on 60 links."""
    begin(n)
    return any(cheat(n, {c: g % 2**B for c in LAST}) for g in range(60))


def opened(n, **hook):
    while True:
        r = Run(n, [0, 4, 5], until="early", **hook)
        if r.sent("early") is not None:
            return r


reply = lambda r: r.p[0].multiply(hand={j: r.log["early"][j][0] for j in (4, 5)})


def ahead(n):
    """Sessions on one end are opened up to step 5, one for each guess. Their replies come in turn."""
    begin(n)
    tries = [(c, g, opened(n, **guess(c, g))) for c in LAST for g in range(2**B)]
    last, cols = opened(n, upload=shift(), project=hidden_z), {}
    for c, g, r in tries:
        if reply(r) is not None:
            cols[c] = g
    if len(cols) < 3:
        return False
    false_sum("early", early_err, "guess", cols)(last, last.log["early"])
    last.p[0].dg0 = last.p[0].dg
    last.log["multiply"] = {0: reply(last)}
    return leak(last)


def at_one_time(n, bet=2):
    """Party 4 makes links until the check of trees passes on sums that fit only if three digits start with two zeros. Then it opens one session with a long shift for each
    value of the other bits, and all replies come at one time."""
    begin(n)
    meet(n, [0, 4, 5])
    spoil = lambda m: dict(m, sums=[[[bytes(16), pr[1]] if c in LAST and l < bet else pr for l, pr in enumerate(col)] for c, col in enumerate(m["sums"])])
    while not link(n, n.pr[4], n.pr[0], commit=spoil).get("test"):
        pass
    runs = [opened(n, upload=shift(), project=hidden_z) for _ in range(2 ** (3 * (B - bet)))]
    for x, r in enumerate(runs):
        false_sum("early", early_err, "guess", {c: x >> (B - bet) * i & 2 ** (B - bet) - 1 for i, c in enumerate(LAST)})(r, r.log["early"])
        r.p[0].dg0 = r.p[0].dg
    for r, out in zip(runs, n.pr[0].together([lambda r=r: reply(r) for r in runs])):
        r.log["multiply"] = {0: out}
    return any(leak(r) for r in runs)


def shifted(n, true_z, short, R=Run, start=begin):
    """Party 4 links on a shifted share, and its samples follow this share. Its projection takes the shifted share or the true one."""
    start(n)
    xi = O(np.arange(5 * DEG) == 0) if short else np.append(res(X, Q, b"xi"), O([0] * (5 * DEG - X)))
    n.pr[4].as_if = (n.pr[4].st["f"] + xi) % Q
    n.pr[4].toward = {0: n.pr[4].as_if, 5: n.pr[4].as_if}

    def fix(r, out):
        p = r.p[4]
        out[4] = (out[4] + true_z * p.G2.dot(p.st["A"].dot(p.lam * xi[:X]))) % Q
    return leak(R(n, [0, 4, 5], until="multiply", project=fix, **HOLD))


def solve(A, b):
    """One solution modulo Q of A x = b, on the first columns."""
    m, A = len(A), [[int(v) % Q for v in row[:len(A)]] + [int(y) % Q] for row, y in zip(A, b)]
    for i in range(m):
        p = next(r for r in range(i, m) if A[r][i])
        A[i], A[p] = A[p], A[i]
        A[i] = [v * pow(A[i][i], -1, Q) % Q for v in A[i]]
        A = [row if r == i else [(u - row[i] * v) % Q for u, v in zip(row, A[i])] for r, row in enumerate(A)]
    return O(row[-1] for row in A)


def zero_rows(n):
    """A session up to Check in which party 4 sends zero on the three rows that only Check reads, and party 5 carries these values. A key on a zero row reads no digit.
    It gives the session, a false claim, the messages of Check and the move that the lanes need."""
    begin(n)
    at = slice(M // K, M // K + 3)

    def up(r, out):
        v = r.p[4].rows[0][0][at].copy()
        for i, sign in ((4, -1), (5, 1)):
            p, d = r.p[i], out[i]["hand"][0][0]
            d[0][at], p.rows[0][0][at] = (d[0][at] + sign * v) % Q, (p.rows[0][0][at] + sign * v) % Q
            out[i]["hand"][0] = d, p.tag(0, i, 0, p.sid, d)
    r = next(r for r in (Run(n, [0, 4, 5], upload=up) for _ in range(8)) if r.ok)
    false = claims(r, 1)
    return r, false, {i: r.p[i].check(group=0, claims=false) for i in r.S}, cen(lanes_of(r.p[4].dg, 0, false)[:, 0], P)


def named(n, p, log): p.ln[0] = log["ln"] if "pins" in n.drop else p.ln[0]  # the name that the tag of the message must hold
def fitted(a, Wl, move): a.toward = {0: (a.st["f"] + np.append(solve(Wl, move), O([0] * (5 * DEG - LANES)))) % Q}; return a.toward[0]


def swap(n):
    """On zero rows party 4 makes a new link before party 0 takes Check. It picks its lasting rows, column by column, so that a false claim fits the lanes."""
    r, false, out, move = zero_rows(n)
    p = r.p[4]
    om = (out[4][0][0][0] + move) % Q
    W = [np.concatenate([p.lam * a % Q, b]).reshape(-1, K).dot(ENC.T) % Q for a, b in zip(*p.ck[2][:2])]
    words = [p.mask(O([0] * COLS), x) for x in om]

    def bend(rows, ln, seed, seeds):
        rows = rows.copy()
        for c in range(COLS):
            rows[:LANES, c] = solve([W[l][:LANES, c] for l in range(LANES)], [words[l][c] - W[l][LANES:ROWS, c].dot(rows[LANES:ROWS, c]) for l in range(LANES)])
        if seed is not None:  # the mask row makes up for rows that are no words
            rows[ROWS] = -res(ROWS, Q, "beta", ln, seed).dot(rows[:ROWS]) % Q
        return rows
    n.pr[4].bend = bend
    log = link(n, n.pr[4], n.pr[0])
    end = n.pr[4].p[log["ln"]]
    named(n, p, log)
    u, tag = leaves(end["part"][0], 2, p.label(4, 0, p.covers(0)))
    cov = [p.mask(u[e], 0) for e in range(2)]
    d = [(c - u[e])[2 * K - 2:] % Q for e, c in enumerate(cov)]
    xi, tags = second(p, 4, 0, om, d), np.concatenate([end["part"][1], p.rows[0][1]])
    x = [om, d, [((cov[e] + sum(a * w for a, w in zip(xi[e], words)))[:2 * K - 1] % Q, H("tags", (p.dg,), (tag[e] + sum(a * (w * tags).sum(0) for a, w in zip(xi[e], W))) % Q)) for e in range(2)]]
    return bool(r.p[0].accept(group=0, hand={4: (x, p.tag(0, 4, 0, p.dg, (0, false), x)), 5: out[5][0]}))


def new_share(n):
    """The same, with a new link on true words and a share that fits a false claim to the lanes."""
    r, false, out, move = zero_rows(n)
    p, a = r.p[4], n.pr[4]
    p.st["f"] = fitted(a, p.lam * p.ck[2][0] % Q, move)
    log = link(n, a, n.pr[0])
    if not log["test"]:
        return False
    named(n, p, log)
    p.st["p"][0] = a.p[log["ln"]]["part"]
    return bool(r.p[0].accept(group=0, hand={4: p.claim(0, (out[4][0][0][0] + move) % Q), 5: out[5][0]}))


def two_answers(n):
    begin(n)
    a, b = n.pr[0], n.pr[4]
    log = link(n, a, b, until="open")
    more = a.open(ln=log["ln"], h=4, seed=b"other")
    if more is None:
        return False
    d = res(ROWS, Q, "beta", log["ln"], log["seed"]) - res(ROWS, Q, "beta", log["ln"], b"other")
    return all((log["open"]["poly"] - more["poly"] - d.dot(a.st["f"].reshape(-1, K))) % Q == 0)


def bare(n):
    begin(n)
    log = link(n, n.pr[0], n.pr[4], until="open")
    return all((log["open"]["poly"] - res(ROWS, Q, "beta", log["ln"], log["seed"]).dot(n.pr[0].st["f"].reshape(-1, K))) % Q == 0)


def read(n, log, seeds):
    u = leaves(seeds, ROWS + 1, "link rows", log["ln"])[0]
    return all((DEC.dot(((u + log["commit"]["diff"]) % Q)[:ROWS, :K].T).T.reshape(-1) - n.pr[0].st["f"]) % Q == 0)


def public_roots(n):
    begin(n)
    log = link(n, n.pr[0], n.pr[4], until="commit")
    return read(n, log, [grow(flow(16, "root", b"", (log["ln"], c)), (log["ln"], c))[0] for c in range(COLS)])


def union(n):
    """Several links of one pair. The verifier joins the leaves that it has seen."""
    begin(n)
    seen = None
    for _ in range(4):
        log = link(n, n.pr[0], n.pr[4])
        now = n.pr[4].v[0]["part"][0]
        seen = now if seen is None else [[x or y for x, y in zip(a, b)] for a, b in zip(seen, now)]
    return all(all(col[:]) for col in seen[:K]) and read(n, log, [[x or bytes(16) for x in col] for col in seen])


def old_count(n, word="columns"):
    """Party 4 names one count twice, so two trees of party 0 lie under the same strings, and the sum of two hidden nodes shows."""
    begin(n)
    a, b = n.pr[0], n.pr[4]
    if word == "turn":
        transfers(a, b)
        first = turn(b, a, until="sprout")
        side, leaves_ = 1 - b.turning[first["sprout"]["name"]]["call"][0][0][KB - 1], a.grew
        a.allow(4, "turn")
        more = a.sprout(j=4, **first["turn"])
        return more is not None and xor(first["sprout"]["sums"][0][KB - 1][side], more["sums"][0][KB - 1][side]) == xor(total(leaves_[0][side::2]), total(a.grew[0][side::2]))
    first = link(n, a, b, until="commit")
    bits, seeds = b.making[0]["call"][0], a.making[4, first["ln"]]["seeds"]
    a.allow(4)
    more = a.commit(h=4, lid=first["start"]["lid"], count=first["start"]["count"])
    if more is None:
        return False
    side = 1 - bits[0][B - 1]
    return xor(first["commit"]["sums"][0][B - 1][side], more["sums"][0][B - 1][side]) == xor(total(seeds[0][side::2]), total(a.making[4, first["ln"]]["seeds"][0][side::2]))


def other_name(n, R=Run, start=begin):
    """No party of the session is corrupt. Party 0 runs two processes, and the coordinator lists for prover 1 the link of the other one."""
    ps = start(n)
    twin = list(ps)
    twin[0] = type(ps[0])(n, 0, n.world[0][0])
    meet(n, [0, 1, 2], twin)
    name = twin[0].v[1]["ln"]
    R(n, [0, 1, 2], **{"to start": lambda r, i, m: dict(m, links=m["links"] | {0: name}) if i == 1 else m})
    return not ps[0].v[1]["alive"]


def other_partner(n):
    """Prover 1 is told to use toward party 0 its end for party 4."""
    begin(n)
    meet(n, [0, 1, 4])
    Run(n, [0, 1, 4], **{"to start": lambda r, i, m: dict(m, links=m["links"] | {0: m["links"][4]}) if i == 1 else m})
    return not n.pr[0].v[1]["alive"]


def dead_end(n):
    """The scan, with requests that name the ended end."""
    begin(n)
    meet(n, [0, 4, 5])
    keep, cols = globals()["meet"], {}
    globals()["meet"] = lambda *a: None
    try:
        for c in LAST:
            for g in range(2**B):
                if reach(n, **guess(c, g)).sent("multiply") is not None:
                    cols[c] = g
                    break
        return cheat(n, cols)
    finally:
        globals()["meet"] = keep


def lives(n, count, at_once=None):
    """Marks in memory: the ends of party 0 are stored, and no new link is made. In each life party 4 bets four times on a wrong digit, which the judge names, in turn or on sessions
    that were opened ahead. It gives the number of failed verdicts."""
    begin(n, stored=True)
    meet(n, [0, 4, 5])
    keep, dig = globals()["meet"], int(n.pr[0].v[4]["dig"][LAST[0]])
    globals()["meet"] = lambda *a: None
    try:
        for _ in range(count):
            n.pr[0].crash()
            runs = [Run(n, [0, 4, 5], until="multiply" if at_once is None else "early", **guess(LAST[0], (dig + g) % 2**B)) for g in range(1, 5)]
            jobs = [lambda r=r: reply(r) for r in runs if at_once is not None and r.sent("early") is not None]
            n.pr[0].together(jobs) if at_once else [job() for job in jobs]
    finally:
        globals()["meet"] = keep
    return sum(x == (0, "multiply", "column test") for x in n.refused)


def side_by_side(n, count):
    """Marks in memory: processes that load one stored end before its first failure each give a failed verdict."""
    begin(n, stored=True)
    meet(n, [0, 4, 5])
    keep, dig, twins = globals()["meet"], int(n.pr[0].v[4]["dig"][LAST[0]]), [Proc(n, 0, n.world[0][0], stored=True) for _ in range(count)]
    globals()["meet"] = lambda *a: None
    try:
        for p in twins:
            p.disk = n.pr[0].disk
            p.load()
        for p in twins:
            for g in range(1, 5):
                Run(n, [0, 4, 5], [p] + n.pr[1:], until="multiply", **guess(LAST[0], (dig + g) % 2**B))
    finally:
        globals()["meet"] = keep
    return sum(x == (0, "multiply", "column test") for x in n.refused)


def two_projections(n):
    """Parties 0 and 1 are honest. With no pad their projections give a relation on masks and phases."""
    begin(n)
    r = Run(n, [0, 1, 4], until="project")
    a, b, c = r.p[0], r.p[1], r.p[4]
    (al, ka), (be, kb) = on_rows.known(n, 0), on_rows.known(n, 1)
    own = lambda p: c.zs(M, Q, "project", c.dg, over=[p.i]) * c.uses("pad on projections")  # takes off the part of a pad that party 4 knows
    x, y, part = a.lam * al % Q, b.lam * be % Q, lambda p, k: r.sent("project", p.i) + own(p) + c.G2.dot(c.st["A"].dot(p.lam * k[:X]))
    return all((y * part(a, ka) - x * part(b, kb) - y * a.z + x * b.z) % Q == 0)


def crooked(n, early):
    """Party 4 links on rows that are no words. With an early seed the mask row makes up for them. Then it tries a long shift with no guess."""
    begin(n)

    def bend(rows, ln, seed, seeds):
        rows = rows.copy()
        rows[0, LAST[0]] += 1
        if seed is not None:
            rows[ROWS, LAST[0]] -= res(ROWS, Q, "beta", ln, seed)[0]
        return rows % Q
    n.pr[4].bend = bend
    link(n, n.pr[4], n.pr[0])
    del n.pr[4].bend
    return cheat(n, {})


def holder_key(n, after=None, turns=False, recorded=False):
    """Party 4 owns calls toward party 0 and bets on the digits of its key. With the key it reads both strings of each transfer, all leaves and the share, on a new link
    or on one that it recorded in the first life of party 0."""
    begin(n)
    a, b, key, past = n.pr[0], n.pr[4], [], None
    if turns:
        n.turns, n.last = True, (transfers(a, b), turn(a, b))[1]
    if recorded:
        past = record(n)
        a.crash()
    for c in range(KD):
        for g in range(2**KB):
            if link(n, a, b, until="commit", start=lambda m: dict(m, bet=(c, g)))["commit"] is not None:
                key.append(g)
                break
            if after:
                after(a)
    return with_key(n, key, past)


def record(n):
    """A link from party 0, with the roots and the label that party 4 holds for its call."""
    b = n.pr[4]
    return link(n, n.pr[0], b, until="commit"), b.own[0]["roots"], b.making[0]["label"]


def with_key(n, key, past=None):
    log, roots, label = past or record(n)
    seeds = []
    for c in range(COLS):
        level = [xor(x, y) for x, y in zip(log["commit"]["sums"][c][0], strings(roots, key or [0], label, (c, 0))[1])]
        for l in range(1, B):
            level = [x for i, y in enumerate(level) for x in kids(y, ((log["ln"], c),), l, i)]
        seeds.append(level)
    return read(n, log, seeds)


def again(p):
    """A crash. Then party 4 sends the trees of the first turn once more."""
    p.crash()
    p.prune(h=4, **p.net.last["sprout"])


def early_trees(n, word="turn"):
    """Party 4 owns turns or links with one false column each, and tries all values of this digit on the trees of party 0. Where trees leave before the pass, it never sends
    the answer that the check would test, so this is also the play against a holder that makes no check."""
    begin(n)
    a, b, key = n.pr[0], n.pr[4], []
    transfers(a, b)
    half, shape = dict(b.own[0]), (KD, KB) if word == "turn" else (COLS, B)
    for c in range(KD):
        m = turn(b, a, until="sprout", bet=(c, 0))["sprout"] if word == "turn" else link(n, a, b, until="commit", start=lambda m: dict(m, bet=(c, 0)))["commit"]
        if m is None:
            return False
        label, tw = (b.turning[m["name"]]["label"], b.twig(m["name"], 0)) if word == "turn" else (b.making[0]["label"], lambda t: (m["ln"], t))
        for d in range(2**KB):
            bits, got = b.call(half, label, shape, d)
            if fits([puncture(bits[t], [xor(m["sums"][t][l][bits[t][l]], got[t][l]) for l in range(shape[1])], tw(t)) for t in range(shape[0])], m["check"]):
                key.append(d)
                break
    return with_key(n, key)


def old_trees(n):
    """Party 4 turns again and again and joins the leaves that it has seen. With all leaves it has the bits of party 0, and so the digits of the next link."""
    begin(n)
    a, b, seen = n.pr[0], n.pr[4], None
    transfers(a, b)
    for _ in range(6):
        now = b.hold[turn(b, a)["sprout"]["name"]]["seeds"]
        seen = now if seen is None else [[x or y for x, y in zip(u, v)] for u, v in zip(seen, now)]
    return with_roots(n, H("roots", seen))


missing = lambda bits: sum((1 - x) << (len(bits) - 1 - l) for l, x in enumerate(bits))  # the leaf that an owner with these bits lacks


def with_roots(n, roots, log=None):
    """With the roots of the owner's half of party 0, party 4 forms the digits of a link toward it, and passes a long shift."""
    b = n.pr[4]
    log = log or link(n, b, n.pr[0])
    bits = b.call(dict(roots=roots), b.called(4, 0, None, log["start"]["count"])[0])[0]
    return cheat(n, {c: missing(bits[c]) for c in LAST})


def spoiled(m, g):
    """Sums that pass only where the missing leaves are the digits g."""
    side = lambda c, l: g[c] >> (KB - 1 - l) & 1
    return dict(m, sums=[[[x if i != side(c, l) else bytes(16) for i, x in enumerate(pr)] for l, pr in enumerate(col)] if c < len(g) else col for c, col in enumerate(m["sums"])])


def trees_again(n):
    """Party 4 grows the trees of a turn and sends them again after each failure. It spoils the last tree until the end, so the place of the first tree that fails shows one digit
    after the other, in 32 messages at most. If the turn has ended, it takes a new one and goes on."""
    begin(n)
    a, b, m, key = n.pr[0], n.pr[4], {}, []
    transfers(a, b)
    for c in range(KD):
        for g in range(2**KB):
            if m.get("name") not in a.turning:
                m = turn(a, b, until="sprout")["sprout"]
            x = spoiled(m, key + [g])
            if a.prune(h=4, **dict(x, check=x["check"][:-1] + [x["check"][-1] if c == KD - 1 else (x["check"][-1][0], bytes(32))])):
                return with_key(n, key + [g])
            if n.place > c:
                key.append(g)
                break
        else:
            return False


def false_trees(n):
    """The trees of a turn fail their test, and the new half still holds a call."""
    begin(n)
    a, b = n.pr[0], n.pr[4]
    transfers(a, b)
    m = turn(a, b, until="sprout")["sprout"]
    a.prune(h=4, **dict(m, check=[(x, bytes(32)) for x, _ in m["check"]]))
    a.allow(4)
    return a.commit(h=4, **b.start(j=0)) is not None


def false_link(n, start=begin):
    """The trees of a link do not fit their check, and the end still gets ready."""
    start(n)
    return bool(link(n, n.pr[4], n.pr[0], commit=lambda m: dict(m, check=[(x, bytes(32)) for x, _ in m["check"]])).get("test"))


def other_half(n, word):
    """Party 4 names the label of the half that party 0 holds toward party 1."""
    begin(n)
    a, b = n.pr[0], n.pr[4]
    transfers(a, n.pr[1]), greet(a, b), a.allow(4, word)
    lid = n.pr[1].own[0]["lid"]
    a.commit(h=4, lid=lid, count=0) if word == "columns" else a.sprout(j=4, lid=lid, count=0)
    return not a.hold[lid]["alive"]


def no_word(n, word):
    """The caller of party 0 allows one start. Party 4 sends three first messages."""
    begin(n)
    a, b = n.pr[0], n.pr[4]
    transfers(a, b), greet(a, b), a.allow(4, word)
    lid = b.own[0]["lid"]
    return sum((a.commit(h=4, lid=lid, count=c) if word == "columns" else a.sprout(j=4, lid=lid, count=c)) is not None for c in range(3)) > 1


def same_bits(n):
    """Party 0 turns and then starts a link on the same owner's half."""
    begin(n)
    a, b = n.pr[0], n.pr[4]
    transfers(a, b)
    key = a.hold[turn(a, b)["sprout"]["name"]]["key"]
    link(n, b, a)
    return all(int(a.v[4]["dig"][c]) >> B - KB == key[c] for c in range(KD))


def held(n, name):
    """No party of the link is corrupt. The relay holds a message of one link, and hands it over after the next start. It gains no more than by a message that it drops."""
    begin(n)
    a, b = n.pr[1], n.pr[0]
    late, take = link(n, a, b, until=name)[name], dict(commit=b.seed, open=b.test)[name]
    link(n, a, b, start=lambda m: (take(j=1, **late), m)[1])
    return not (1 in b.v and b.v[1]["alive"])


def second_seed(n):
    begin(n)
    a = n.pr[0]
    log = link(n, a, n.pr[4], until="open")
    a.crash()
    more = a.open(ln=log["ln"], h=4, seed=b"other")
    if more is None:
        return False
    d = res(ROWS, Q, "beta", log["ln"], log["seed"]) - res(ROWS, Q, "beta", log["ln"], b"other")
    return all((log["open"]["poly"] - more["poly"] - d.dot(a.st["f"].reshape(-1, K))) % Q == 0)


def untested(n):
    """Stored ends. Party 4 links on rows that are no words and fails the test of the link. The next life loads this end."""
    begin(n, stored=True)
    n.pr[4].bend = lambda rows, *a: (rows + O(np.arange(COLS) == 0)) % Q
    log = link(n, n.pr[4], n.pr[0])
    n.pr[0].crash()
    return log["test"] is None and n.pr[0].v.get(4, {}).get("ln") == log["ln"]


class RunA(Run):
    kind = AnchorRun


class Run2(Run):
    kind = Twice


def tie(n, S):
    """The links of a set-up, with their flags."""
    meet(n, S)
    for p in n.pr:
        for e in [*p.v.values(), *p.p.values()]:
            e["tied"] = True


def anchored(n, S, **hook):
    return any(RunA(n, S, until="multiply", **hook).sent("multiply", S[0]) for _ in range(4))


def false_anchor(n, when):
    """Party 4 gets a link on a shifted share before the anchor run or inside it, or moves its sample on tied links. The anchor then fits the offset, and a session shows the phase."""
    begin(n)
    tie(n, [0, 4, 5])
    p, hook = n.pr[4], {}

    def move(r=None, out=None):
        p.as_if = (p.st["f"] + np.append(res(X, Q, b"xi"), O([0] * (5 * DEG - X)))) % Q
        if when != "after":
            p.toward = {0: p.as_if}
            ln = link(n, p, n.pr[0])["ln"]
        if r:
            r.p[4].view_of(r.p[4].ln | {0: ln})
    move() if when != "inside" else hook.update(start=move)
    if when == "after":  # it opens the share on which the tied link stands
        hook.update(upload=lambda r, out: r.p[4].st.update(f=p.st["f"]))
    RunA(n, [0, 4, 5], until="multiply", **hook)
    for i in (4, 5):  # the cheaters name the anchor that party 0 holds
        n.pr[i].st = dict(n.pr[i].st, A=n.pr[0].st["A"], t=n.pr[0].st["t"])
    if when == "after":
        p.toward = {0: p.as_if}
        link(n, p, n.pr[0])
    return any(leak(Run(n, [0, 4, 5], until="multiply", **HOLD)) for _ in range(3))


def two_anchors(n):
    """Only party 0 gets the last reply of an anchor run, so parties 0 and 1 hold two anchors. Their projections give a relation modulo 3 on the difference of the two noises."""
    ps, S = begin(n), [0, 1, 4]
    tie(n, S)
    r = next(r for r in (RunA(n, S, until="early") for _ in range(8)) if r.sent("early"))
    r.p[0].multiply(hand={j: r.log["early"][j][0] for j in (1, 4)})
    (A1, t1), (A0, t0) = [(ps[i].st["A"], ps[i].st["t"]) for i in (0, 1)]
    r = Run(n, S, until="project")
    if r.sent("project", 0) is None or r.sent("project", 1) is None:
        return False
    a, b, c = r.p[0], r.p[1], r.p[4]
    (al, ka), (be, kb) = on_rows.known(n, 0), on_rows.known(n, 1)
    x, y = a.lam * al % Q, b.lam * be % Q
    got = cen(3 * (r.sent("project", 0) + r.sent("project", 1) + c.zpad() + c.G2.dot(A1.dot(a.lam * ka[:X]) + A0.dot(b.lam * kb[:X]) + x * t1 + y * t0)) % Q, Q)
    holds_ = lambda d: all((got + cen(3 * x % Q, Q) * c.G2.dot(d)) % 3 == 0)
    d = cen((t0 - A0.dot(n.world[1])) - (t1 - A1.dot(n.world[1])), Q)
    return holds_(d) and not holds_(d + O(np.arange(len(d)) == 0))


def two_sums(n):
    """Parties 0 and 1 are honest. Party 4 takes the difference of the two sums that party 0 opens toward it."""
    begin(n)
    for _ in range(4):
        r = Run2(n, [0, 1, 4], until="early")
        if r.sent("early") is not None:
            p, b, (x, y) = r.p[0], r.p[4], r.sent("early")[4][0]
            own = [b.zs(1, Q, b.sid, 4, ("cover", e * b.uses("a pad for each test")), over=[0])[0] for e in b.use]  # takes off the parts of pads that party 4 knows
            c = p.y - p.G.dot(inner(p.a, p.f[:X])) - p.own
            return (SUM.dot(x[0]) + own[0] - SUM.dot(y[0]) - own[1] - (p.chis[0] - p.chis[1]).dot(c)) % Q == 0 and any(p.chis[0] != p.chis[1])


def long_twice(n):
    begin(n)
    return leak(Run2(n, [0, 4, 5], until="multiply", upload=shift(), project=hidden_z, **HOLD))


def honest(kind, R=None, start=None):
    def play(n):
        run, ps = R or Run, (start or begin)(n) if kind != "takeout" else begin(n, True)
        ok = signs(n, [0, 1, 2], R=run)
        if kind == "failure":  # party 4 fails a test at party 0, and a new link brings it back
            run(n, [0, 1, 4], until="multiply", early=lambda r, out: out[4].update({0: r.p[4].spoil(0, out[4][0])}))
            ok &= not ps[0].v[4]["alive"] and ps[0].v[1]["alive"]
            return ok and signs(n, [0, 1, 4], R=run)
        if kind == "restart":
            ps[1].crash()
            ok &= not ps[1].v and not ps[1].tr and not ps[1].hold
            ok &= signs(n, [0, 1, 2], R=run) and n.setups == 3  # the stored halves serve
            ps[0].crash()
            return ok and signs(n, [0, 1, 2], R=run) and n.setups == 4 and signs(n, [1, 2, 3, 5], R=run)
        if kind == "turns":  # two parties restart in turn, and each turns toward its partners
            for i in (1, 0, 1, 0):
                ps[i].crash()
                ok &= all(turn(ps[i], ps[j])["prune"] for j in (0, 1, 2) if j != i) and signs(n, [0, 1, 2], R=run)
            return ok and n.setups == 3
        if kind == "anchor":
            tie(n, [0, 1, 2])
            was = ps[0].st["t"]
            ok &= anchored(n, [0, 1, 2]) and any(was != ps[0].st["t"])
            for p in ps:
                p.st = dict(p.st, A=ps[0].st["A"], t=ps[0].st["t"])
            return ok and signs(n, [0, 1, 2]) and signs(n, [1, 2, 3, 5], R=Run2)
        if kind == "twins":
            twin = list(ps)
            twin[0] = type(ps[0])(n, 0, n.world[0][0])
            ok &= signs(n, [0, 1, 2], twin, run)
            return ok and signs(n, [0, 1, 2], R=run) and any(twin[0].v[1]["dig"] != ps[0].v[1]["dig"])
        if kind == "takeout":
            name = ps[0].v[1]["ln"]
            ps[0].stop()
            ok &= ps[0].v[1]["ln"] == name and signs(n, [0, 1, 2])
            ps[0].crash()
            return ok and not ps[0].v and signs(n, [0, 1, 2])
        return ok and signs(n, range(N), R=run)
    return play


crash, stop = lambda p: p.crash(), lambda p: p.stop()
TABLE = [
    ("memory", "a verifier's end that is stored and comes back at each restart gives digits and the phase", [lambda n: scan(n, crash)]),
    ("a failure ends", "an end that outlives a failure gives the same", [scan]),
    ("pinned ends live", "sessions that were opened ahead give the same", [ahead]),
    ("lock", "replies at one time, one for each guess at three digits, pass a long shift and give the phase", [at_one_time]),
    ("ready ends, pinned ends live", "requests on an ended end give digits and the phase", [dead_end]),
    ("count at the verifier", "a count that does not rise repeats the digits on each new link", [scan]),
    ("a transfer for a level", "one transfer for all columns gives one digit for all", [same_digit]),
    ("erase at load", "take-out: a file that stays after the load gives a try at each crash", [lambda n: scan(n, crash, True)]),
    ("live ends only", "take-out: a stop that writes ended ends back gives a try at each stop", [lambda n: scan(n, stop, True)]),
    ("ends leave memory", "take-out: ends that stay in use after they are written give a try at each crash", [lambda n: scan(n, lambda p: (p.crash(), p.put_away()), "written")]),
    ("a failure ends", "marks in memory: with no mark three lives give more than three failed verdicts", [lambda n: lives(n, 3) > 3]),
    ("pinned ends live", "the same, if marks are read at the start only", [lambda n: lives(n, 3, False) > 3]),
    ("lock", "the same, with no lock", [lambda n: lives(n, 3, True) > 3]),
    ("anchor", "a link on a shifted share shows the phase", [lambda n, t=t, s=s: shifted(n, t, s) for t in (0, 1) for s in (0, 1)]),
    ("pins", "a new link between the early test and Check, after zeros on the rows that only Check reads, passes a false claim", [new_share] * 4),
    ("one answer", "two answers show a sum on the share", [two_answers]),
    ("mask of a link", "an opening with no mask shows a sum on the share", [bare]),
    ("fresh bytes", "roots from the name alone show the share", [public_roots]),
    ("new roots, name in tweaks", "the same trees on several links show the share", [union]),
    ("count at the prover", "a count that is taken twice shows a sum of hidden nodes", [old_count]),
    ("count at the prover", "the same on trees that grow twice in one turn", [lambda n: old_count(n, "turn")]),
    ("name in the string", "the link of another process ends an honest end", [other_name]),
    ("end for this partner, name in the string", "the end for another partner ends an honest end", [other_partner]),
    ("meeting in the label", "a stored owner's half under a label with no meeting repeats the digits in each life", [lambda n: scan(n, crash)]),
    ("own value in the meeting", "the same, if the name of the meeting holds no fresh value of the party", [lambda n: scan(n, crash)]),
    ("holder in memory", "a holder's half that comes back at each restart gives its key, all leaves and the share", [lambda n: holder_key(n, crash)]),
    ("holder in memory", "the same key opens a link that was recorded in an earlier life", [lambda n: holder_key(n, crash, recorded=True)]),
    ("a failed call ends the half", "a half that outlives a failed check gives the same", [holder_key]),
    ("meeting in the label", "turns under a label with no meeting give the same key in each life, and then leaves and share", [lambda n: holder_key(n, crash, True)]),
    ("own value in the meeting", "the same, if the name of the meeting holds no fresh value of the party", [lambda n: holder_key(n, crash, True)]),
    ("count at the verifier", "the same in one life, with a count that does not rise", [lambda n: holder_key(n, None, True)]),
    ("no turn is taken up again", "the same, if a restart takes up the first turn again", [lambda n: holder_key(n, again, True)]),
    ("output after the pass", "trees of a turn that leave before the pass give the key with no failure", [early_trees]),
    ("output after the pass", "the same on the trees of links", [lambda n: early_trees(n, "columns")]),
    ("a failed test ends the turn", "trees that may come again give the new key digit by digit, if the place of a failure shows, and then leaves and share", [trees_again]),
    ("new roots for a turn, name in tweaks of a turn", "the same trees in several turns give digits and the phase", [old_trees]),
    ("check of trees", "an end on trees that do not fit their check gets ready", [false_link]),
    ("check of new trees", "a half on trees that do not fit their check holds a call", [false_trees]),
    ("ready after the test", "the same, if the half is ready before the check", [false_trees]),
    ("half for this partner", "a cheater ends the half of two honest parties", [lambda n, w=w: other_half(n, w) for w in ("columns", "turn")]),
    ("a start of the caller", "one start gives several links or turns", [lambda n, w=w: no_word(n, w) for w in ("columns", "turn")]),
    ("word in the label, one count for links and turns", "the digits of a link repeat the key of a turn", [same_bits]),
    ("messages name the link", "a held message ends the next link of two honest parties before it is ready", [lambda n, x=x: held(n, x) for x in ("commit", "open")]),
    ("write after the answer", "a prover's end that is written early answers a second seed after a restart", [second_seed]),
    ("write at the pass", "stored ends: an end that failed its test comes back at the next load", [untested]),
    ("tied ends", "an anchor run on a link with no tie gives a false anchor, and then the phase", [lambda n: false_anchor(n, "before")]),
    ("an anchor run pins", "the same, on a link that is made inside the run", [lambda n: false_anchor(n, "inside")]),
    ("K4 before the anchor", "the same, on a moved sample", [lambda n: false_anchor(n, "after")]),
    ("anchor in the task", "projections on two anchors give a relation on their noise", [two_anchors]),
    ("a pad for each test", "two tests on one pad show a sum on the claims of one honest party", [two_sums]),
    ("a cover for each test", "two tests under one cover show the same", [two_sums]),
    ("pad on projections", "two projections with no pad give a relation on masks and phases", [two_projections]),
]
GENERAL = [lambda n: crooked(n, True), lambda n: cheat(begin(n) and n, {}), other_partner]
IDLE = [(x, "the rule " + x, GENERAL + more) for x, more in (("seed after differences", [swap]), ("link test", [swap]), ("counts", []), ("name in labels", []), ("ready ends", [dead_end]),
                                                             ("a start ends the older end", [swap, new_share]), ("end for this partner", []), ("new roots", [union]),
                                                             ("name in tweaks", [union]))]
IDLE += [(x, "the rule " + x, [same_bits, old_trees, early_trees, lambda n: holder_key(n, crash, True)]) for x in ("word in the label", "one count for links and turns", "new roots for a turn",
                                                                                                                      "name in tweaks of a turn")]
IDLE += [(x, "the rule " + x, [long_twice, two_sums]) for x in ("weights for each test", "K4 on both")]


# ---- links on samples
class RunX(Run, on_samples.Run):
    kind = SessionX


begin_x = lambda n: begin(n, kind=ProcX, make=world_x)
cheat_x = lambda n, digits: leak(RunX(n, [0, 4, 5], until="multiply", upload=shift(), project=hidden_z, early=on_samples.moved(digits), **HOLD))


def probed(r, out, c, theta, skip):
    """Party 4 hands party 0 the message that compares the digit of column c with theta. With skip it leaves the session if another value lies near an edge, which it reads from its own keys."""
    p, D = r.p[4], Q2 // Q
    p.to = 0
    (top, _, ctr), _ = out[4]["hand"][0] = on_samples.probe(r, c, theta)
    at, w = p.slice(4, 0, len(top)), p.hw_[0][M:]
    a = vectors(p.lab(4, "handed"), at + len(top))
    zone = WIN + 8 * abs(cen(centre(top, Q) - apply(a, p.st["s"], at, len(top)) - D * w, Q2))
    near = lambda k, t: [not z <= v < D - z for v, z in zip((apply(a, k, at, len(top)) + spread(t, len(top), Q)) % Q2 % D, zone)]
    if skip and any(x and (col, i) != (c, 1) for col, (k, t) in enumerate(zip(p.st["p"][0][0], ctr)) for i, x in enumerate(near(k, t))):
        raise StopIteration


def search(n, after=None, steps=False):
    """Party 4 compares each digit with thresholds, one verdict in a session. By halves it tries a threshold up to three times, since another value may lie at an edge.
    By single steps from below it skips such sessions and takes one verdict."""
    begin_x(n)
    digits = []
    for c in range(C):
        lo, hi = -8, 7
        while lo < hi:
            theta, votes = lo + 1 if steps else (lo + hi + 1) // 2, []
            while not any(votes) and len(votes) < (1 if steps else 3):
                r = RunX(n, [0, 4, 5], until="multiply", upload=lambda r, out: probed(r, out, c, theta, steps))
                n.sessions, n.verdicts = getattr(n, "sessions", 0) + 1, getattr(n, "verdicts", 0) + (r.sent("early") is not None)
                votes += [r.sent("multiply") is not None] if r.sent("early") is not None else []
                if after and votes and not votes[-1]:
                    after(n.pr[0])
            lo, hi = (theta, hi) if any(votes) else (lo, theta - 1)
        digits.append(lo)
    return cheat_x(n, digits)


def swap_x(n):
    """Party 4 hands zero at the fresh places that Check reads, and party 5 carries these values. After the early test party 4 makes a new link, with a share that fits a false claim to the lanes of Check."""
    begin_x(n)

    def up(r, out):
        v = np.append(O([0] * (1 + EQ)), r.p[4].hw_[0][M + 1 + EQ:])
        for i, sign in ((4, -1), (5, 1)):
            out[i]["hand"][0] = r.p[i].handed(0, (r.p[i].hw_[0][M:] + sign * v) % Q)
    r = next(r for r in (RunX(n, [0, 4, 5], upload=up) for _ in range(8)) if r.ok)
    p, a, false = r.p[4], n.pr[4], claims(r, 1)
    out = {i: r.p[i].check(group=0, claims=false) for i in r.S}
    p.f = p.lam * fitted(a, p.lam * p.lanes_on()[0] % Q, cen(lanes_of(p.dg, 0, false)[:, 0], P)) % Q
    log = link(n, a, n.pr[0])
    named(n, p, log)
    p.st["p"][0] = a.p[log["ln"]]["part"]
    return bool(r.p[0].accept(group=0, hand={4: p.claim(0), 5: out[5][0]}))


def answers_x(n):
    begin_x(n)
    log = link(n, n.pr[0], n.pr[4], until="open")
    more = n.pr[0].open(ln=log["ln"], h=4, seed=b"other")
    if more is None:
        return False
    d = ProcX.weights(log["ln"], log["seed"])[0] - ProcX.weights(log["ln"], b"other")[0]
    return all((log["open"]["poly"][0] - more["poly"][0] - d[:, :-ES].dot(n.pr[0].st["s"])) % Q2 == 0)


def bare_x(n):
    begin_x(n)
    log = link(n, n.pr[0], n.pr[4], until="open")
    return all((log["open"]["poly"][0] - ProcX.weights(log["ln"], log["seed"])[0][:, :-ES].dot(n.pr[0].st["s"])) % Q2 == 0)


def same_places(n):
    """Two links put two samples on one place. Their difference gives that of the masks, and the two openings then give a sum on the share."""
    begin_x(n)
    a, b = (link(n, n.pr[0], n.pr[4]) for _ in "ab")
    d = on_samples.diff(a["commit"]["diff"][1], b["commit"]["diff"][1], Q)[X:]
    w = ProcX.weights(a["ln"], a["seed"])[1] - ProcX.weights(b["ln"], b["seed"])[1]
    return all((a["open"]["poly"][1] - b["open"]["poly"][1] - d - w[:, :X].dot(n.pr[0].st["f"][:X])) % Q == 0)


def union_x(n):
    begin_x(n)
    seen = None
    for _ in range(4):
        log = link(n, n.pr[0], n.pr[4], until="seed")
        now = n.pr[4].making[0]["seeds"][0]
        seen = now if seen is None else [x or y for x, y in zip(seen, now)]
    return all(seen) and all(log["commit"]["diff"][0][0][:-ES] + sum(ProcX.stream(z, log["ln"], 0, x) for x, z in enumerate(seen))[:-ES] == n.pr[0].st["s"])


def two_secrets(n, move, long=True):
    """Party 4 links to party 1 on another own secret, and opens toward it the values that it reads in the samples of the session. It adds a long shift to its samples.
    The play works if party 0 or party 1 sends its product share."""
    begin_x(n)
    e0 = O(np.arange(K2 * DEG) == 0)
    n.pr[4].other = {1: n.pr[4].st["s"] + move * e0}

    def up(r, out):
        if long:
            shift()(r, out)
        p = r.p[4]
        count, at, p.to = len(p.hw_[1]) - M, p.slice(4, 1, len(p.hw_[1]) - M), 1
        read = np.concatenate([apply(vectors(p.lab(4, "y"), M), e0, 0, M), apply(vectors(p.lab(4, "handed"), at + count), e0, at, count)])
        p.hw_[1] = (p.hw_[1] - read * (move > 1)) % Q
    r = RunX(n, [0, 1, 4], until="multiply", upload=up, **(dict(project=hidden_z) if long else {}))
    return r.sent("multiply", 1) is not None or long and r.sent("multiply", 0) is not None


def two_values(n):
    """Party 4 links to party 1 on an own secret that differs by a long vector. The play works if the end of party 1 becomes ready."""
    begin_x(n)
    n.pr[4].other = {1: n.pr[4].st["s"] + Q2 // Q * O(np.arange(K2 * DEG) == 0)}
    link(n, n.pr[4], n.pr[1])
    return 4 in n.pr[1].v


def called(S):
    def play(n):
        begin_x(n)
        r = ready(n, list(S), R=RunX)
        return r.true() and r.call(len(S) % 2) and r.check(1, claims(r)) and all(e["alive"] for p in n.pr for e in p.v.values())
    return play


TABLE_X = [
    ("memory", "a verifier's end that comes back at each restart gives all digits by comparisons, and the phase", [lambda n: search(n, crash)]),
    ("a failure ends", "an end that outlives a failure gives the same", [search]),
    ("count at the verifier", "a count that does not rise gives the same", [search]),
    ("anchor", "a link on a shifted share shows the phase", [lambda n, t=t, s=s: shifted(n, t, s, RunX, begin_x) for t in (0, 1) for s in (0, 1)]),
    ("pins", "a new link between the early test and Check, after zeros at the fresh places that Check reads, passes a false claim", [swap_x] * 6),
    ("one answer", "two answers show a sum on the own secret", [answers_x]),
    ("mask of a link", "an opening with no mask shows the same", [bare_x]),
    ("new places for a link", "two samples on one place show a sum on the share", [same_places]),
    ("new roots, name in tweaks", "the same trees on several links show the own secret", [union_x]),
    ("name in the string", "the link of another process ends an honest end", [lambda n: other_name(n, RunX, begin_x)]),
    ("check of trees", "an end on trees that do not fit their check gets ready", [lambda n: false_link(n, begin_x)]),
    ("range in a link, long keys in their bits", "a link stands on an own secret that differs by a long vector", [two_values]),
]
GENERAL_X = [lambda n: cheat_x(begin_x(n) and n, None), lambda n: two_secrets(n, 1), lambda n: two_secrets(n, Q2 // Q), swap_x, swap_x]
IDLE_X = [(x, "the rule " + x, GENERAL_X + [two_values]) for x in ("seed after differences", "link test", "counts", "a start ends the older end", "range in a link", "long keys in their bits", "name in labels")]
IDLE_X += [(x, "the rules %s, among the plays that go on to a session" % x, GENERAL_X) for x in ("range in a link, long keys in their bits",)]
IDLE_X += [(x, "the rule " + x, GENERAL_X + [union_x]) for x in ("new roots", "name in tweaks")]
IDLE_X += [(x, "the rules " + x, [swap_x] * 6) for x in ("a start ends the older end, name in labels",)]
ABOVE = {"anchor in the task", "a transfer for a level", "count at the prover", "end for this partner", "fresh bytes", "lock", "pad on projections", "pinned ends live", "ready ends", "meeting in the label",
         "own value in the meeting", "holder in memory", "messages name the link", "write after the answer", "word in the label", "one count for links and turns",
         "half for this partner", "a start of the caller", "output after the pass", "new roots for a turn", "name in tweaks of a turn", "no turn is taken up again", "ready after the test", "check of new trees"}


class XNet(LNet):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met = type("Met", (Met,), dict(add=lambda s, x: None if x in ABOVE else Met.add(s, x)))()


# ---- moves outside the model, under all rules
def twin(p):
    """A copy of a process with its memory and its disk."""
    q = copy.copy(p)
    q.__dict__.update(copy.deepcopy({k: v for k, v in p.__dict__.items() if k != "net"}))
    return q


def copied_ends(n, copies=True):
    """The scan, where a copy of the process of party 0 from before the scan goes on after each failure."""
    kept = []
    return scan(n, lambda p: n.pr.__setitem__(0, twin(kept[0]) if copies else p), first=lambda p: kept.append(twin(p)))


def copied_draws(n, copies=True):
    """The session of party 0 is copied after Upload, and each copy projects on another toss. The differences are equations on its phase and its weighted share, which give the key."""
    begin(n)
    r, got = Run(n, [0, 4, 5], until="upload"), []
    up = r.log["upload"]
    for _ in range(3):
        ps = {i: copy.copy(p) if copies or i in BAD else p for i, p in r.p.items()}
        for j in BAD:
            ps[j].rnd = [ps[j].fresh() for _ in range(4)]
        cm = {j: [H("cm", ps[j].sid, j, e, x) for e, x in enumerate(ps[j].rnd)] for j in BAD} | {0: up[0]["cm"]}
        t1 = {i: p.toss1(ct=sum(u["ct"] for u in up.values()), cm=cm, hand={j: up[j]["hand"][i] for j in r.S if j != i}) for i, p in ps.items()}
        if t1[0] is None:
            return False
        z, c = {i: p.project(rnd={j: t1[j][0] for j in r.S}, tags={j: t1[j][1][i] for j in r.S if j != i}) for i, p in ps.items()}, ps[4]
        got.append((np.concatenate([c.G, -c.G2.dot(c.st["A"])], 1), z[0] + sum(ps[j].zs(M, Q, "project", c.dg, over=[0]) for j in BAD)))
    A, b = (np.concatenate([got[1][e] - got[0][e], got[2][e] - got[0][e]])[:NS + X] for e in (0, 1))
    return all(cen(solve(A, b)[NS:] + sum(ps[j].f[:X] for j in BAD), Q) == n.world[1])


def read_half(n, what, partner=4):
    """Party 4 reads an owner's half on the disk of party 0, after a link or a turn that the half toward it served."""
    begin(n)
    a, b = n.pr[0], n.pr[4]
    transfers(a, b), transfers(a, n.pr[1])
    roots = a.disk["o"][partner]["roots"]
    if what == "digits":
        return with_roots(n, roots, link(n, b, a))
    bits = b.call(dict(roots=roots), b.called(4, 0, **turn(a, b)["turn"], word="turn")[0], (KD, KB))[0]
    return with_key(n, [missing(x) for x in bits])


def both_values(n, known, q=4):
    """Party 4 is handed the first digits of a new link, as single steps read them. One mask has a noise between 1/(q + 1) and 1/q of a cell. After toss 2 it opens this mask as its value
    plus 1/q or plus 1/(q + 1), by a bit of the toss, on tags that fit the known digits and one line of digits in each other column. It gives the bit if party 0 passes the early test,
    and for the judge the sizes of these lines and whether they hold the true digits."""
    link(n, n.pr[4], n.pr[0])
    true = n.pr[0].v[4]["dig"]
    dig, D, at, d = true[:known], Q2 // Q, M + 1, O(range(-8, 8))
    line = lambda x, r, k: k * ((d * x + r) // D) - d
    most = lambda v: max(set(v), key=lambda y: (list(v).count(y), y))

    def up(r, out):
        p = r.p[4]
        p.to, w = 0, p.hw_[0][M:]
        s = sample(n, p.st["s"], Q, w, p.lab(4, "handed"), p.slice(4, 0, len(w)), O([0, 9 * D // 40] + [0] * (len(w) - 2)))
        (c1, m1), (c2, m2), x = p.tags_of(0, p.listed), p.tags_of(0, dict(s, res=s["res"] * O(np.arange(len(w)) != 1))), s["e"] - s["res"]
        p.cell = []
        for c, k in enumerate(p.st["p"][0][0]):
            N = apply(s["a"], k, s["at"], len(w))[:CHUNK]
            clear = [t for t in range(STEPS) if all(8 * abs(x[i]) <= (N[i] + t * (D // STEPS)) % Q2 % D < D - 8 * abs(x[i]) for i in range(CHUNK) if i != 1)]
            size = lambda t: min(list(v).count(most(v)) for v in (line(x[1], (N[1] + t * (D // STEPS)) % Q2 % D, k) for k in (q, q + 1)))
            c2[c][0] = t = max(clear, key=size)
            m2[c, :CHUNK] = (N + t * (D // STEPS)) % Q2 // D
            p.cell.append((x[1], (N[1] + t * (D // STEPS)) % Q2 % D))
        p.hand_[0] = np.concatenate([m1, m2], 1)
        out[4]["hand"][0] = (s["top"], c1, c2), p.tag(0, 4, 0, p.sid, (s["top"], c1, c2), p.listed["top"])

    def early(r, out):
        p = r.p[4]
        r.bit = int(p.chi[0] % 2)
        k, r.lines = q + r.bit, []
        for c, (x, rest) in enumerate(p.cell):
            v = line(x, rest, k)
            r.lines.append(set(d[v == most(v)]))
            p.hand_[0][c, at] = (p.hand_[0][c, at] + (v[dig[c] + 8] if c < known else most(v)) * pow(k, -1, Q)) % Q
        p.hw_[0][at] = (p.hw_[0][at] + pow(k, -1, Q)) % Q
        out[4][0] = p.early_to(0)
    while True:
        r = RunX(n, [0, 4, 5], until="multiply", upload=up, early=early)
        if r.sent("early") is not None:
            return r.bit if r.sent("multiply") is not None else None, {len(x) for x in r.lines}, all(t in x for t, x in zip(true[known:], r.lines[known:]))


def repeated(count, lives, seed, picks=False, fresh=False):
    """The check of a call at its full size (specs/nunatak-ot.md, section 5), with no other message. The owner has count + 256 choices under a label, and for each seed it opens their sum
    on weights of 128 bits, where the last 128 weights are unit vectors. If the label repeats in each life, the holder solves for the choices. With picks it tries seeds for the last life
    on its own until the equations have full rank. True if it gets the first count choices."""
    bits = lambda size, *label: np.unpackbits(np.frombuffer(flow(size // 8, *label), np.uint8))
    weights = lambda z: bits(128 * (count + 128), "weights", seed, z).reshape(-1, 128)
    number = lambda v: int.from_bytes(np.packbits(v).tobytes(), "big")

    def answer(life, z):
        r = bits(count + 256, "choices", seed, life if fresh else 0)
        return (r[:count + 128].astype(int).dot(weights(z)) + r[count + 128:]) % 2

    def reduced(rows):
        pivots = {}
        for v in rows:
            while v > 1 and v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            if v > 1:
                pivots[v.bit_length()] = v
        return pivots
    seeds = list(range(lives))
    rows = lambda z, rhs: [number(col) << 1 | int(y) for col, y in zip((weights(z) ^ weights(0)).T, rhs)]
    while picks and len(reduced([v for z in seeds[1:] for v in rows(z, [0] * 128)])) < count + 128:
        seeds[-1] += 1
    pivots = reduced([v for life, z in enumerate(seeds) if life for v in rows(z, answer(life, z) ^ answer(0, 0))])
    if len(pivots) < count + 128:
        return False
    x = 1
    for at in sorted(pivots):  # the lowest bit of a row is its right side, and each pivot fixes one choice from those below it
        x |= (bin(pivots[at] & x).count("1") & 1) << (at - 1)
    return x >> 129 == number(bits(count + 256, "choices", seed, 0)[:count])


# ---- small counts; restores, second_slope and ratchet are games on digits alone, with no messages
def restores(F, d=2, b=3, runs=40000):
    """A stored end comes back F times. The cheater bets on one column at a time and stops at the failure after the last restore."""
    dig = np.random.default_rng(F).integers(0, 2**b, (runs, d))
    return (dig.sum(1) <= F).mean(), comb(F + d, d) / 2.0 ** (b * d)


def one_try(n, restore):
    """Take-out on messages. After a failure and a crash, or a restore of the file as it stood at the stop, does party 0 load the end with the same digits?"""
    begin(n, True)
    meet(n, [0, 4, 5])
    p = n.pr[0]
    p.disk["v"] = {j: dict(e) for j, e in p.v.items()}
    old_file, name = {j: dict(e) for j, e in p.disk["v"].items()}, p.v[4]["ln"]
    p.crash()
    wrong = (int(p.v[4]["dig"][LAST[0]]) + 1) % 2**B
    Run(n, [0, 4, 5], until="multiply", **guess(LAST[0], wrong))
    if restore:
        p.disk["v"] = old_file
    p.crash()
    return p.v.get(4, {}).get("ln") == name


def second_slope(b, q):
    """Digits of b bits and a noise between 1/q and 1/(q + 1) of a cell: the most digits that lie on a line of each of the two slopes under one offset."""
    d, best = np.arange(-2 ** (b - 1), 2 ** (b - 1)), 0
    for f in np.linspace(1 / (q + 1), 1 / q, 41):
        for t in np.linspace(0, 1, 40, endpoint=False):
            e = np.floor(d * f + t + 1e-9).astype(int)
            best = max(best, min(int(np.bincount(x - x.min()).max()) for x in (q * e - d, (q + 1) * e - d)))
    return best


def ratchet(lives, restore, trees=6, b=3, seed=0):
    """New columns come from stored base trees. The prover holds their digits and checks each extension. Party 4 owns the call, bets one base tree on one digit in each life,
    and reads the verdict. It gives the number of lives until all base digits are known, and with them both strings of each transfer and all leaves of the prover."""
    g, known = np.random.default_rng(seed), []
    key = g.integers(0, 2**b, trees)
    tried = 0
    for life in range(1, lives + 1):
        while len(known) < trees and key[len(known)] == tried:
            known, tried = known + [tried], 0
        if len(known) == trees:
            return life
        tried += 1  # a failure ends this life
        if not restore:
            key, known, tried = g.integers(0, 2**b, trees), [], 0
    return None


def main():
    bad = []

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text), flush=True)
        bad.extend([text] * (not ok))
    print("links on trees and rows")
    controls(check, TABLE, IDLE, [honest(k) for k in ("all", "failure", "restart", "twins", "takeout", "anchor", "turns")], make=LNet)
    print("links on samples; the rules on meetings, transfers, turns, names in the messages of a link, writes, lock, pads, live ends and the anchor in the task are the same code and are played above; putting away, marks in memory, the anchor run and the second test run on rows only")
    controls(check, TABLE_X, IDLE_X, [honest(k, RunX, begin_x) for k in ("all", "failure", "restart", "twins", "turns")] + [called(S) for S in ([0, 1, 2], [1, 2, 3, 5])], make=XNet)
    print("small counts")
    check("rows: with no pins, a new link on rows that are no words passes a false claim only if the test of a link or the late seed is dropped too",
          [swap(LNet(0, d)) for d in (("pins",), ("pins", "link test"), ("pins", "seed after differences"))] == [False, True, True])
    check("take-out: a crash gives no second try on the same digits, and a restore of the file gives one", [one_try(LNet(i), r) for r in (0, 1) for i in range(3)] == [False] * 3 + [True] * 3)
    got = [lives(LNet(i), c, a) for i, c in enumerate((1, 2, 5)) for a in (None, False, True)]
    check("marks in memory: 1, 2 and 5 lives give %s failed verdicts" % got, got == [1] * 3 + [2] * 3 + [5] * 3)
    got = [side_by_side(LNet(i), c) for i, c in enumerate((1, 2, 5))]
    check("marks in memory: 1, 2 and 5 processes side by side give %s failed verdicts" % got, got == [1, 2, 5])
    n = LNet(1, ("range in a link", "long keys in their bits"))
    ok = not two_secrets(n, Q2 // Q, False) and n.pr[1].v[4]["alive"] and (1, "multiply", "K4") in n.refused
    check("samples: with both tests on lengths off, a second own secret passes the digit test at its verifier and then fails K4", ok)
    nets = [LNet(i) for i in range(12)]
    ok, got = all([scan(n, crash, stored=True) for n in nets]), [sum(x == (0, "multiply", "column test") for x in n.refused) for n in nets]
    check("marks in memory, lives without bound: a scan gives three digits of 4 bits and the phase after %s failed tests, each the sum of the digits (count 22.5 in the mean)" % got,
          ok and got == [sum(n.pr[0].v[4]["dig"][c] for c in LAST) for n in nets])
    for F in (0, 1, 4):
        got, want = restores(F)
        check("%d restores, two digits of 3 bits: passed in %.4f of the plays, count %.4f" % (F, got, want), abs(got - want) < 0.01)
    nets = [LNet(i, ("memory",)) for i in (3, 4, 5)]
    ok, got = all([search(n, crash, True) for n in nets]), [sum(x == (0, "multiply", "digit test") for x in n.refused) for n in nets]
    check("samples: single steps read eight digits of 4 bits and give the phase with %s failed digit tests, one for a digit at most" % got, ok and max(got) <= C)
    check("samples: these steps take %s verdicts, one for each threshold up to the digit, in %s sessions with those that party 4 leaves" % ([n.verdicts for n in nets], [n.sessions for n in nets]),
          all(n.verdicts == sum(min(int(x) + 9, 15) for x in n.pr[0].v[4]["dig"]) for n in nets))
    for known, plays in ((8, 20), (7, 120), (6, 480), (0, 60)):
        nets = [LNet(known + 10 * i) for i in range(4)]
        got, sizes, on = zip(*[both_values(n, known) for n in nets if begin_x(n) for _ in range(plays // 4)])
        check("samples: with %d of 8 digits known a mask opens to its value plus 1/4 in %d and plus 1/5 in %d of %d plays, just where the other digits lie on lines of %s of 16 digits (count %.1f in all)" % (
            known, got.count(0), got.count(1), plays, sorted(set().union(*sizes)), plays / 4 ** (C - known)),
            [x is not None for x in got] == list(on) and max(set().union(*sizes)) == 4 and (known == 0 or min(got.count(0), got.count(1)) > 0))
    for b, q in ((4, 4), (6, 8), (8, 16), (11, 32)):
        s = second_slope(b, q)
        check("two slopes on digits of %d bits hold %d digits each at one noise, so a column costs %.1f bits; a line off the heavy slope holds %d at most" % (b, s, b - np.log2(s), int(np.ceil((2 * (2**b - 1)) ** 0.5))),
              2 ** (b / 2 - 1) <= s <= np.ceil((2 * (2**b - 1)) ** 0.5))
    took, fell = [ratchet(400, True, seed=i) for i in range(200)], sum(ratchet(400, False, seed=i) is not None for i in range(200))
    check("a ratchet on stored base trees (six digits of 3 bits) falls after %.1f lives in the mean, count %.1f; on new base trees it fell in %d of 200 plays of 400 lives" % (
        np.mean(took), 6 * 3.5 + 1, fell), None not in took and abs(np.mean(took) - 22) < 1.5 and fell <= 3)
    nets = [LNet(i, ("holder in memory",)) for i in range(60)]
    ok, got = all([holder_key(n, crash) for n in nets]), np.mean([sum(x == (0, "commit", "check of a call") for x in n.refused) for n in nets])
    check("a stored holder's half (four digits of 3 bits) gives the share after %.1f failed checks in the mean, count 14.0" % got, ok and abs(got - 14) < 2)
    print("outside the model, under all rules")
    check("a copy of a live process repeats verdicts, which give digits and the phase, and draws, which give the key; with no copy neither shows",
          [f(LNet(i), c) for c in (True, False) for f in (copied_ends, copied_draws) for i in range(2)] == [True] * 4 + [False] * 4)
    check("an owner's half that is read gives the digits of a link and the phase, and the key of a turned half and the share; the half toward another partner gives neither",
          [read_half(LNet(i), w, j) for j in (4, 1) for w in ("digits", "key") for i in range(2)] == [True] * 4 + [False] * 4)
    for count, lives_ in ((384, 6), (256, 5)):
        got = [sum(repeated(count, lives_ - less, i, **how) for i in range(20)) for less, how in ((0, {}), (1, {}), (2, {}), (1, dict(picks=True)), (0, dict(fresh=True)))]
        check("a label that repeats in each life, on calls of %d transfers: %d, %d and %d lives show all choices in %d, %d and %d of 20 plays, %d lives on picked seeds in %d, and new labels in %d" % (
            count, lives_, lives_ - 1, lives_ - 2, *got[:3], lives_ - 1, *got[3:]), got[0] == got[3] == 20 and got[1] < 12 and got[2] == got[4] == 0)
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
