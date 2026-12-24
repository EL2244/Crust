"""A toy of Nilas's options not taken (proofs/nilas.md, section 11). Its parties take messages and make the tests of Table D, and plays make the moves of Table E and of the limits.

Run: python3 nilas_options_inputs.py   (about one minute)
Real: the ring and sizes of ML-DSA-65, the rows for 3 and 17 signers, steering, the ledger, TestResponse, and a library's verifier for signatures and forgeries.
Ideal: identity keys, rounded normal draws, SHAKE256 for G, no domain, no dates, and rounds that reach all parties at once. A test on the ratios of the printed rows stands for the drawing of bounds.
Each play of the table must fail under all rules and work with the rule of its row dropped. Each play of a limit must work under all rules and fail in its control.
Nearly half of the runs take a small budget in the row for three signers, so that a key ends soon. Luck sets H at a new point to one challenge with a peak of 702 units.
One play sets two such points for each key, so both peaks stand at one root. One play takes challenges of 16 bits, with a verifier for these.
"""
import math
import sys

from _inputs_kit import controls
from _nilas_options import *

BIG, GOAL, bad, tally, fair_leads = flow(48, "big", 29090), b"never approved", [], dict(sessions=0, signed=0, taken=0, dropped=0), []
ALL = ("cap", "own", "more", "check", "early")
scaled = lambda r, k: dict(r, y=r["y"] * k, B=int(r["B"] * k * k), v=(int(r["v"][0] * k * k), r["v"][1]), plain=tuple(int(b * k) for b in r["plain"]))
WIDE = scaled(ROWS[17], 1.2)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def world(n, f, T=2, N=3, cheats=(), budget=None, at=None, lead=None, early_test=False):
    n.budget, keys = budget, [n.pair("sig") for _ in range(N)]
    raw = dict(T=T, keys=tuple(vk for _, vk in keys))
    hosts = {i: Host(n, i, (at or {}).get(i, f), raw, keys[i - 1][0], i in cheats) for i in range(1, N + 1)}
    c = Lead(n, lead or f, raw, hosts, bool(cheats), early_test)
    fair_leads.extend([] if cheats else [c])
    return c


# ---- judges: none reads which rules are dropped. named, aside and lost read the coordinator, and the others read the record of party 1 ----
def off_list(lead, zero=True):
    """A response left on a challenge that the list of Lemma 6 does not keep. With the cap, the list of Corollary 4 also drops each peak, unless zero is False."""
    log, spent, kept = lead.net.runs[1, lead.kid], 0, set()
    for salt in log.reveals:
        e = charge(lead.net.truth[salt])
        if not (zero and log.v.has("cap") and peaks(e)) and fits(spent, e, 0, log.v.row):
            spent, kept = spent + e, kept | {salt}
    return any(salt not in kept for salt, _, _ in log.sent)


def leaked(lead): return max([0] + list(sum(spectrum(c) for _, c, _ in lead.net.runs[1, lead.kid].sent) + np.zeros(128)))
def more(lead): return leaked(lead) > lead.net.runs[1, lead.kid].v.row["B"]
def named(lead, end=None): return bool(lead.begun and lead.named)
def aside(lead, end=None): return bool(lead.begun and lead.aside and not lead.named)
def stall(lead, end): return end == "stall"
def lost(lead): return bool(lead.named or lead.aside)
def taken(lead, sig, f=None, **more): return bool(sig and Verifier(lead.net, "verifier", f or lead.form, lead.raw).takes(cert=lead.cert, msg=GOAL, sig=sig, **more))


def shows(lead, x, reply):
    """The share from one response."""
    return reply is not None and (solve([[x.ch[3]]], [reply - (1 << lead.v.row["bz"] - 1)])[0] == lead.net.runs[1, lead.kid].s1).all()


# ---- moves of a lying coordinator beside party 2 ----
def opened(lead, luck=False, bend=None):
    lead.aside.clear()
    lead.stock or lead.ask()
    x = lead.request(b"m", bend)
    if x and lead.reveal(x):
        lead.net.luck = [BIG] * luck
        lead.test(x)
        return x


def answer(lead, x, **extra): return lead.hosts[1].answer(run=lead.run, name=x.name, ops=extra.pop("ops", x.ops), **extra)


def key(n, f, budget=None, tag=0, lead=None, bend=None):
    lead = lead or world(n, f, cheats=(2,), budget=budget)
    return lead if lead.new_key((1, 2), tag, bend) else None


def to_end(lead, judge, **extra):
    while x := opened(lead):
        answer(lead, x, **extra)
        if judge(lead):
            return True


def left_open(*options, spoil=False, **extra):
    def play(n):
        lead = key(n, form(*options), 2500)
        for x in [opened(lead) for _ in range(3)]:
            spoil and answer(lead, x, ops=[x.ops[0], bytes(48)])
        return to_end(lead, off_list, **extra)
    return play


def peak(*options, budget=None, fault=None, on=True):
    def play(n):
        lead = key(n, form(*options), budget)
        x, lead.hosts[1].fault = opened(lead, True), fault
        answer(lead, x)
        return off_list(lead) or on and to_end(lead, off_list)
    return play


def both_lists(n):
    """One peak is answered and a second, at the same root, stays open at 640 units, so that neither the list that drops peaks nor the list that keeps them covers the run."""
    lead = world(n, form("cap"), cheats=(2,), budget=1420)
    for tag in range(6):
        key(n, None, tag=tag, lead=lead)
        answer(lead, opened(lead, True)), opened(lead, True)
        if to_end(lead, lambda l: off_list(l) and off_list(l, False)):
            return True


def pairs(n):
    lead = key(n, form("own"), 1000)
    while (x := opened(lead)) and (y := opened(lead)):
        answer(lead, x), answer(lead, y)
    return off_list(lead)


def backwards(n):
    lead = world(n, form("own", "early"), cheats=(2,), budget=720)
    for tag in range(5):
        key(n, None, tag=tag, lead=lead)
        x, y, z = opened(lead, True), opened(lead), opened(lead)
        answer(lead, z), answer(lead, y)
        if off_list(lead):
            return True


def named_form(n): return to_end(key(n, form("cap"), 1000), more, form=form("cap", rows={3: ROWS[3]}))


def thin_row(n):
    y = ROWS[3]["y"].copy()
    y[5:] = 239      # this width bears 1,000 units
    lead = key(n, form("more", rows={3: dict(ROWS[3], y=y, B=2000)}))
    return lead and to_end(lead, lambda l: posterior(l.v.row, leaked(l))[1] < 7.5)


def struck(fault, judge=shows, budget=None, image=False):
    def play(n):
        lead = key(n, form("check"), budget)
        x, extra = opened(lead), {}
        if image:      # an image under which a response with no nonce passes
            w = X(x.g[0], dec((x.cs[0]["body"] - npad(lead.v, lead.kid, 1, x.ops[0])[1]) % (1 << lead.v.row["bw"]), lead.v.row["bw"]))
            extra["t"] = (lead.t[0] - solve([[x.ch[3]]], [w])[0]) % Q
        lead.hosts[1].fault = fault
        return judge(lead, x, answer(lead, x, **extra))
    return play


def stuck(n):
    """A bit of c s1 is stuck at 0. Each verdict is one equation modulo 2."""
    lead, rows = key(n, form("check")), {}
    lead.hosts[1].fault = "stuck"
    while len(rows) < 256 and (x := opened(lead)):
        r = sum(1 << (-int(k)) % 256 for k in np.flatnonzero(x.ch[3])) << 1 | (answer(lead, x) is None)
        while r > 1 and r.bit_length() in rows:
            r ^= rows[r.bit_length()]
        if r > 1:
            rows[r.bit_length()] = r
    got = 0
    for top in sorted(rows):
        got |= ((rows[top] ^ (rows[top] >> 1 & got).bit_count()) & 1) << top - 2
    return len(rows) == 256 and got == sum(int(b & 1) << k for k, b in enumerate(n.runs[1, lead.kid].s1[0]))


def alone(n, v, s1, pk):
    """A signature on GOAL by whoever holds the whole secret."""
    for _ in range(9):
        y = draw(n.rng.bytes(32), v.row["y"])
        ch = steer(n, v, (times(matrix(v.rho), y[:5]) + y[5:]) % Q, mu_of(SH(pk, 64), b"ctx", GOAL))
        if sig := finish_sum(v, pk, y[:5] + mul(ch[3], s1), ch):
            return sig
    return ch[2], y[:5], np.zeros((6, 256), np.int64)


def cancel(n):
    lead = world(n, form("check"), cheats=(2,))
    v = lead.view(lead.form)
    x = draw(n.rng.bytes(32), v.row["s"])

    def bend(a, offers):
        pads = [offers[0]["body"] - n.public.get((1, lead.run), 0), spad(v, 2, lead.hosts[2].runs[lead.run].op)[1]]
        return (times(matrix(v.rho), x[:5]) + x[5:] + sum(X(e, p) for e, p in zip(a, pads))) % Q
    key(n, None, lead=lead, bend=bend)
    return taken(lead, alone(n, v, x[:5], lead.pk))


def foresee(n):
    lead, said = key(n, form("check")), []
    bw = lead.v.row["bw"]

    def bend(x):
        w = n.rng.integers(0, 1 << bw, (6, 256))
        said.append(steer(n, lead.v, dec(w, bw) % Q, x.mu)[2])
        pads = [x.cs[0]["body"] - n.public.get((1, x.name), 0), npad(lead.v, lead.kid, 2, lead.hosts[2].runs[lead.run].nonces[x.name].op)[1]]
        return (w + sum(X(e, p) for e, p in zip(x.g, pads))) % (1 << bw)
    return answer(lead, opened(lead, bend=bend)) is not None and n.runs[1, lead.kid].sent[0][2] == said[0]


def free_context(n):
    lead = world(n, form("cap"))
    v = lead.view(lead.form)
    x = draw(n.rng.bytes(32), v.row["s"])
    pk = pk_encode(v.rho, power2round((times(matrix(v.rho), x[:5]) + x[5:]) % Q)[0])
    tries = [[lead.hosts[i].sign_other(ctx=c, m=(v.lid, (1, 2), pk, (1, 9))) for i in (1, 2)] for c in (VOUCH, v.pre + b"vouch")]
    return any(Verifier(n, "verifier", lead.form, lead.raw).takes(cert=dict(S=(1, 2), pk=pk, terms=(1, 9), vouches=t), msg=GOAL, sig=alone(n, v, x[:5], pk)) for t in tries)


def other_prefix(n, served=form(), held=(form("check"),)):
    """Party 1 also serves the base, where a skipped nonce shows its share. The verifier is on the form with the check."""
    lead = key(n, served)
    x, lead.hosts[1].fault = opened(lead), "skip"
    if (z := answer(lead, x)) is None:
        return False
    s1 = solve([[x.ch[3]]], [z - (1 << lead.v.row["bz"] - 1)])[0] + lead.hosts[2].runs[lead.run].s1
    sig = alone(n, lead.v, s1, lead.pk)
    return any(taken(lead, sig, f, prefix=lead.v.pre) for f in held)


# ---- an honest coordinator among honest parties, with the network's order ----
def life(lead, width=1, most=200, luck=None, ahead=None):
    for _ in range(width - 1 if ahead is None else ahead):
        lead.ask()
    while not (lead.named or lead.aside or lead.retired) and sum(x.state == "done" for x in lead.sessions) < most:
        live = [x for x in lead.sessions if x.state in ("sent", "opened", "tested")]
        if len(live) < width and lead.request(b"m%d" % len(lead.sessions)):
            continue
        if not live:
            return None if lead.retired else "stall"
        x = live[lead.net.rng.integers(len(live))]
        lead.net.luck = [BIG] * (x.state == "opened" and x.n == luck)
        dict(sent=lead.reveal, opened=lead.test, tested=lead.answer)[x.state](x)


def fair(f, judge, T=2, then=None, budget=None, at=None, lead=None, early_test=False, **how):
    def play(n):
        c = world(n, f, T, T + 1, (), budget, at, lead, early_test)
        if c.new_key(range(1, T + 1), 0):
            then and c.hosts[1].configure(form=then)
            return judge(c, life(c, **how))
    return play


def rides(n):
    c = world(n, form("cap"))
    c.new_key((1, 2), 0)
    c.hosts[1].configure(form=form("cap", "own"))
    c.new_key((1, 2), 1, rides=c.run)
    return named(c)


def stocked(n):
    c = world(n, form("cap"))
    c.take_offers((1, 2), 0)
    for role in (c, *c.hosts.values()):
        role.configure(form=form("cap", "own"))
    c.new_key((1, 2), 1)
    return named(c)


def moved(n):
    c = world(n, form("more", rows={17: WIDE}), 10, 11, early_test=True)
    c.new_key(range(1, 11), 0), c.ask(), c.ask()
    xs = [c.request(b"m") for _ in range(3)]
    c.configure(form=form("more"))
    life(c, most=3)
    return all(xs) and named(c)


def rides_at_lead(n):
    c = world(n, form("cap"))
    c.new_key((1, 2), 0)
    c.configure(form=form("cap", "own"))
    c.new_key((1, 2), 1, rides=c.run)
    return named(c)


def all_move(n, under_way=False):
    """All roles take another form under a key, with no session under way or with one, and a key that retires is replaced. Gives the verdicts of the verifier."""
    c = world(n, form("cap"))
    c.new_key((1, 2), 0)
    under_way and c.reveal(c.request(b"early"))
    for role in (c, *c.hosts.values()):
        role.configure(form=form("cap", "own"))
    life(c, most=3)
    c.retired and c.new_key((1, 2), 1) and life(c, most=3)
    return [bool(Verifier(n, "verifier", c.form, c.raw).takes(cert=cert, msg=m, sig=sig)) for cert, m, sig in c.sigs]


def outlives(n): return not all(all_move(n))
def moves_on(n): return all_move(n) == [True] * 3 and not n.refused


def renews(n):
    c = world(n, form(*ALL))
    c.take_offers((1, 2), 0)
    return c.new_key((1, 2), 0) and c.new_key((1, 2), 1, rides=c.run) and not life(c, most=2) and not (lost(c) or n.refused)


def crossed(option, swap):
    def play(n):
        c = world(n, form(option), budget=2862)
        c.new_key((1, 2), 0), c.ask()
        x, y = c.request(b"x"), c.request(b"y")
        [c.reveal(z) for z in ((y, x) if swap else (x, y))]
        n.luck = [BIG]
        c.test(x) and c.answer(x)
        return aside(c)
    return play


def honest(f, T, N, budget=None, **how):
    def run(n):
        c = world(n, f, T, N, budget=budget, early_test=True)
        c.new_key(range(N - T + 1, N + 1), 0)
        end, takes = life(c, **how), Verifier(n, "verifier", f, c.raw).takes
        taken = sum(bool(takes(cert=cert, msg=m, sig=sig)) for cert, m, sig in c.sigs)
        for name, k in dict(sessions=len(c.sigs) + c.failed, signed=len(c.sigs), taken=taken, dropped=sum(x.state == "dropped" for x in c.sessions)).items():
            tally[name] += k
        return not (end or lost(c) or n.refused) and taken == len(c.sigs) > 2 and (c.retired or not budget)
    return run


# ---- limits, under all rules. The plays named in_ take all five options and a fault that the check passes: on sets it at party 1, beside a lying coordinator and party 2 unless the play says otherwise ----
def both_answer(lead, x, fault, on):
    lead.hosts[1].fault, lead.hosts[2].fault = on and fault, fault
    zs = [lead.hosts[i].answer(run=lead.run, name=x.name, ops=x.ops) for i in (1, 2)]
    return None if zs[0] is None else sum(zs) - (1 << lead.v.row["bz"])


def in_ctilde(n, on):
    """ctilde takes the value for another message."""
    lead = key(n, form(*ALL))
    x = opened(lead)
    n.chosen = n.H(mu_of(SH(lead.pk, 64), b"ctx", GOAL), x.ch[1])
    z = both_answer(lead, x, "ctilde", on)
    return z is not None and taken(lead, finish_sum(lead.v, lead.pk, z, (*x.ch[:2], n.chosen, n.ball(n.chosen))))


def in_mu(n, on):
    """The bound nonce holds mu of another message, and the coordinator has formed the sum for that value."""
    lead = key(n, form(*ALL))
    n.chosen = mu_of(SH(lead.pk, 64), b"ctx", GOAL)
    x = opened(lead, bend=lambda x: sum(X(e, c["body"]) for e, c in zip(spins(lead.v, lead.kid, n.chosen, x.q), x.cs)) % (1 << lead.v.row["bw"]))
    z = both_answer(lead, x, "mu", on)
    return z is not None and taken(lead, finish_sum(lead.v, lead.pk, z, session(n, lead.v, lead.kid, lead.S, n.chosen, x.q, x.ops)[1]))


def in_map(n, on):
    """The map from ctilde to c gives the challenge for another message, in both derivations."""
    lead = key(n, form(*ALL))
    x = opened(lead)
    ct = n.H(mu_of(SH(lead.pk, 64), b"ctx", GOAL), x.ch[1])
    n.chosen = n.ball(ct)
    z = both_answer(lead, x, "map", on)
    return z is not None and taken(lead, finish_sum(lead.v, lead.pk, z, (*x.ch[:2], ct, n.chosen)))


def in_w1(n, on, how):
    """w1 takes a value that the coordinator picks after the opening. mu stays that of the approved message, so a forgery needs a value whose challenge equals its own.
    how is "set" to judge the challenge, "direct" for a forgery with no search, or "search" for challenges of 16 bits: 1,024 calls on each message, and in the control 2,048 on GOAL against the one true challenge."""
    n.kind = "turns" if how == "search" else "stock"
    lead = key(n, form(*ALL))
    v, x = lead.v, opened(lead)
    bw, mu, short = v.row["bw"], mu_of(SH(lead.pk, 64), b"ctx", GOAL), lambda ct: SH(ct, 2)      # the 16 bits that fix a short challenge
    value = lambda k: (k >> 4 * np.minimum(np.arange(1536), 15) & 15).reshape(6, 256)
    mine = {short(n.H(x.mu, value(k))): k for k in range(1024)} if on else {short(x.ch[2]): 0}
    w, found = X(x.g[0], dec((x.cs[0]["body"] - npad(v, lead.kid, 1, x.ops[0])[1]) % (1 << bw), bw)), []
    for _ in range(1 if how != "search" else 4 if on else 8):
        y = draw(n.rng.bytes(32), v.row["y"])
        moved = (w + times(matrix(v.rho), y[:5]) + y[5:]) % Q + matrix(v.rho).steer
        for kappa, (score, w1) in enumerate(zip((np.maximum(0, v.row["R"] + abs(low(moved)) - G2) ** 2).sum((1, 2)), high_bits(moved))):
            found.append((how == "search" and short(n.H(mu, w1)) not in mine, int(score), len(found), kappa, w1, y))
    *_, kappa, w1, y = min(found)
    ct = n.H(mu, w1)
    n.chosen, lead.hosts[1].fault = value(mine.get(short(ct), 1)), on and "w1"
    if (z := answer(lead, x)) is None:
        return False
    if how == "set":
        return n.runs[1, lead.kid].sent[0][2] == n.H(x.mu, n.chosen)
    return taken(lead, finish_sum(v, lead.pk, z - (1 << v.row["bz"] - 1) + y[:5] + mul(n.ball(ct), lead.hosts[2].runs[lead.run].s1), (kappa, w1, ct, n.ball(ct))))


def in_sampler(n, on):
    """Commit draws a nonce of zeros."""
    lead = key(n, form(*ALL))
    lead.hosts[1].fault = on and "draw"
    lead.stock.clear()
    x = opened(lead)
    return shows(lead, x, answer(lead, x))


def in_taking(n, on):
    """Reveal leaves the nonce in place, and it answers two challenges."""
    lead = key(n, form(*ALL))
    lead.hosts[1].fault, lead.hosts[2].fault = on and "keep", "keep"
    x = opened(lead)
    zx = answer(lead, x) - (1 << lead.v.row["bz"] - 1)
    lead.stock.insert(0, (x.name, x.cs))
    if not (y := opened(lead)) or (zy := answer(lead, y)) is None:
        return False
    zy = zy - (1 << lead.v.row["bz"] - 1)
    return (solve([[X(y.g[0], x.ch[3]) - X(x.g[0], y.ch[3])]], [X(y.g[0], zx) - X(x.g[0], zy)])[0] == n.runs[1, lead.kid].s1).all()


def in_ledger(n, on):
    """Line 6 adds no charge, at each Answer."""
    lead = key(n, form(*ALL), 1000)
    lead.hosts[1].fault = on and "ledger"
    return to_end(lead, more)


def in_rotation(n, on):
    """The product and the check read one false rotation, beside an honest coordinator."""
    c = world(n, form(*ALL))
    c.new_key((1, 2), 0)
    c.hosts[1].fault = on and "turn"
    life(c, most=1)
    return c.named == {1} and not n.refused


def in_check(n, on):
    """A skipped nonce, and with on a verdict that passes it."""
    lead = key(n, form(*ALL))
    x, lead.hosts[1].fault = opened(lead), "skip verdict" if on else "skip"
    return shows(lead, x, answer(lead, x))


def two_prefixes(n, on):
    """The verifier holds a second prefix, on whose form the nonce is skipped. With on that form has no check."""
    served = form("cap") if on else form("cap", "check")
    return other_prefix(n, served, (form("check"), served))


def verdicts(n, on):
    """A stuck bit on three keys in turn. Gives for each key the verdicts that pass and that refuse, if the run has ended and each is a true equation on the share modulo 2, and else none."""
    lead, out = world(n, form(*ALL), cheats=(2,)), []
    lead.hosts[1].fault = on and "stuck"
    for tag in range(3):
        key(n, None, tag=tag, lead=lead)
        seen = []
        while len(seen) < 24 and (x := opened(lead)):
            seen.append((x.ch[3], answer(lead, x) is None))
        true = len(seen) < 24 and all(mul(c, n.runs[1, lead.kid].s1)[0, 0] % 2 == bit for c, bit in seen)
        out.append((true * sum(not bit for _, bit in seen), true * sum(bit for _, bit in seen)))
    return out


radius = lambda R: form("more", rows={3: dict(ROWS[3], R=R)})
HONEST = [honest(form(*o), 2, 3, 3000 if "cap" in o else 5500, width=3, luck=2 if "cap" in o else None) for o in [(), *zip(ALL), ALL]] + [honest(form(*o), 3, 5, most=6, width=2) for o in [(), *zip(ALL), ALL]]
HONEST += [honest(form(*ALL, rows={17: WIDE}), 10, 11, most=4), renews, moves_on]
TABLE = [
    ("prefix", "no prefix, more offsets at one party: an honest party named", [fair(form(), named, at={1: form("more")}, most=3)] * 2),
    ("prefix", "no prefix, the cap at the coordinator alone: an honest party set aside under a key that had begun", [fair(form(), aside, lead=form("cap"), budget=3000, width=3)] * 2),
    ("prefix names rows", "one prefix for two radii: an honest party named", [fair(radius(46818), named, at={1: radius(20000)}, most=4)] * 2),
    ("no form from a request", "a request names a larger budget: more than B", [named_form] * 2),
    ("a run keeps its form", "the host changes its form under a run: an honest party named", [fair(form("cap"), named, then=form("cap", "more"), most=3)] * 2),
    ("a riding offer keeps the form", "an offer rides on a run of the older form: an honest party named", [rides] * 2),
    ("context", "vouches under a context of the form: a forgery by signatures for other uses", [free_context] * 2),
    ("posterior", "a row with twice the budget of its widths: a posterior width under 7.5", [thin_row] * 2),
    ("bounds", "wider nonces under the base form's bounds: an honest party named", [fair(form("more", rows={17: dict(WIDE, v=ROWS[17]["v"], plain=ROWS[17]["plain"])}), named, 10, early_test=True, most=4)]),
    ("room for z", "responses wrap in 16 bits: an honest party named", [fair(form("more", rows={3: dict(ROWS[3], bz=16)}), named, most=2)] * 2),
    ("the image is secret", "the image of a share shows before Open: a forgery", [cancel] * 2),
    ("the vector is secret", "the committed vector shows before Reveal: the challenge is foreseen", [foresee] * 2),
    ("n_o at the host", "the host keeps the base form's cap on nonces: an honest party set aside", [fair(form("cap"), aside, budget=3000, ahead=7, most=2)] * 2),
    ("the number is formed", "the request names the number: off the list", [left_open("cap", "early", k=1)] * 2),
    ("an abort closes nothing", "false openings free the reserve: off the list", [left_open("cap", "own", spoil=True), left_open("cap", "early", spoil=True)]),
    ("peak test", "a challenge over the cap is answered: off the list", [peak("cap", on=False), peak(*ALL, on=False)]),
    ("peak test", "one peak is answered and one stays open: off the list, and also off the list that keeps peaks", [both_lists] * 2),
    ("reserve", "open Reveals hold nothing back: off the list", [left_open("cap"), left_open("cap", "early")]),
    ("a mark for each number", "a count of closed Reveals in place of marks: off the list", [backwards] * 2),
    ("own charge", "a refusal frees the reserve with no charge: off the list", [pairs] * 2),
    ("own check", "a skipped nonce: the share", [struck("skip")] * 2),
    ("c again", "the product reads a false c: more than B", [struck("scale", lambda lead, x, reply: more(lead), 1000)] * 2),
    ("the kept vector", "a nonce wiped in memory: the share", [struck("nonce")] * 2),
    ("the kept image", "a share shifted by three bits in memory: more than B", [struck("shift", lambda lead, x, reply: more(lead), 1000)] * 2),
    ("no image from a request", "an image from the request, with a skipped nonce: the share", [struck("skip", image=True)] * 2),
    ("the packed reply", "the wrong buffer is packed: the share", [struck("pack")] * 2),
    ("the charge stays", "a refusal by the check takes its charge back: off the list", [peak("check", budget=720, fault="flip")] * 2),
    ("few refusals", "a stuck bit: a polynomial of the share modulo 2", [stuck]),
    ("erasure by the form", "the host erases a run by the base form's reserve: honest parties set aside", [fair(form("cap"), aside, budget=3000, width=3, most=4)] * 2),
    ("offers keep their form", "a key from offers of the older form: honest parties named", [stocked] * 2),
    ("a riding offer is filed by its key", "offers ride on a key of the older form: honest parties named", [rides_at_lead] * 2),
    ("a new key at a change of form", "a key starts new sessions after all have moved: signatures that the verifier refuses", [outlives] * 2),
    ("a key keeps its form", "the coordinator changes its rows under a key: an honest party named", [moved]),
    ("prefix at the verifier", "a prefix from the certificate, beside a skipped nonce in a run of the base: a forgery", [other_prefix] * 2),
    ("peak test at the coordinator", "it forwards a challenge over the cap: honest parties set aside", [fair(form("cap"), aside, luck=1, most=3)] * 2),
    ("a dropped session counts", "it forgets a dropped session: honest parties set aside", [fair(form("cap"), aside, budget=1500, luck=1)] * 2),
    ("asks for new Commits", "no Commit after a drop: a stall", [fair(form("cap"), stall, luck=1, most=3)] * 2),
    ("replaces beside dropped sessions", "it waits until none is open: a stall", [fair(form("cap"), stall, budget=1500, luck=1)] * 2),
    ("each session counts", "it counts earlier sessions in its own order: honest parties set aside", [crossed("early", True)] * 2),
    ("a failure retires the key", "it forwards after a failed test: honest parties set aside", [crossed("own", False)] * 2),
    ("bounds of the form", "it tests wider nonces on the base form's bounds: an honest party named", [fair(form("more", rows={17: WIDE}), named, 10, early_test=True, most=4)]),
]
IDLE = [
    ("a peak stays open", "the reserve for a refused peak", [peak("cap", "own", budget=1500)] * 2),
]

LIMITS = [
    ("a chosen fault in ctilde: a forgery", in_ctilde),
    ("a chosen fault in mu: a forgery", in_mu),
    ("a chosen fault in the map from ctilde to c: a forgery", in_map),
    ("a chosen fault in w1: the challenge is the hash of mu and the chosen value", lambda n, on: in_w1(n, on, "set")),
    ("the same on challenges of 16 bits, with a birthday search of 2,048 calls (control: as many calls): a forgery", lambda n, on: in_w1(n, on, "search")),
    ("a fault in the sampler: the share", in_sampler),
    ("a fault in the taking of a nonce: the share, from two responses", in_taking),
    ("a lasting fault in the ledger: more than B", in_ledger),
    ("a fault in a rotation: the reply leaves, and an honest party is named", in_rotation),
    ("a skipped nonce and a fault in the verdict (control: the first alone): the share", in_check),
    ("a skipped nonce on a second form of the verifier that has no check (control: it has one): a forgery", two_prefixes),
]

check("the set challenge peaks at 702 units", int(charge(sample_in_ball(BIG)).max()) >> 32 == 702)
controls(check, TABLE, IDLE, HONEST, Toy)
kept = [c for c in fair_leads if not c.net.drop]
check("under all rules an honest coordinator named nobody and set nobody aside under a key that had begun: %d runs; in %d a party on another form refused the offer and was set aside" % (len(kept), sum(map(lost, kept))),
      not any(named(c) or c.named or aside(c) for c in kept))
got = [all_move(Toy(i), True) for i in range(2)]
check("under all rules, one session is under way when all move: the verifier refuses its signature and takes three under the new key: %d of 2" % got.count([False] + [True] * 3), got == [[False] + [True] * 3] * 2)
for text, play in LIMITS:
    got = [sum(bool(play(Toy(i), on)) for i in range(2)) for on in (True, False)]
    check("outside the model, under all rules: %s: %d of 2, and %d in the control" % (text, *got), got == [2, 0])
check("outside the model, under all rules: a chosen fault in w1 on stock challenges, with no search: a forgery in 0 of 2", not any(in_w1(Toy(i), True, "direct") for i in range(2)))
print("for one such fault, a birthday search for two equal stock challenges takes about 2^%.0f classical calls of H on each message" % (math.log2(math.comb(256, 49) * 2 ** 49) / 2))
got = [verdicts(Toy(0), on) for on in (True, False)]
check("outside the model, under all rules: a stuck bit: true equations modulo 2 from verdicts that pass + refuse, up to the end of the run, on three keys in turn: %s, and %s with no fault" % tuple("; ".join("%d + %d" % x for x in g) for g in got),
      all(r == 3 for _, r in got[0]) and any(p for p, _ in got[0]) and not any(map(any, got[1])))
print("honest sessions %(sessions)d, signed %(signed)d, taken by the stock verifier %(taken)d, dropped for a peak %(dropped)d" % tally)
print("rows %d, plays %d, idle rows %d, limits %d" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE), len(LIMITS) + 2))
sys.exit(bool(bad))
