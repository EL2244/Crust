"""A toy of Serac with names for cheaters (proofs/serac-robust.md), at full size, under a stock verifier.

Run:  python3 names_serac_toy.py   (about eight minutes)

Four holders beside one cheater and seven beside two, on real seeds, with 2f + 1 signers. Batches of gates, the run for u and signatures on
claims and the summaries of accounts are ideal, the lift is the true one, floats stand for Gaussians, and parallel checks stand for extension fields. Noise, terms, lists,
tokens, states of items, all steps after the message, tallies, audits, claims, accounts and disputes are real.
"""
from _names_serac_coordinator import *

bad, MSG = [], [b"m%d" % i for i in range(60)]
def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])
def hook(moves): return lambda name, m, x: moves[name](m, x) if name in moves else m
def bump(x, at=0, by=1):
    y = x.copy().reshape(-1); y[at] = y[at] ^ 1 if x.dtype == np.uint8 else y[at] + by; return y.reshape(x.shape)
def one(d, by=1): k = next(iter(d)); return d | {k: bump(d[k], 0, by)}
def refused(fn):
    try: fn(); return False
    except Refuse: return True
def group(N, seed, cheat={}, drop=()):
    g = Coordinator(N, (N - 1) // 3, seed); g.cheat, g.drop = {j: hook(m) if isinstance(m, dict) else m for j, m in cheat.items()}, set(drop); return g

print("1. Honest runs")
for N, form in ((4, "slow"), (4, "fast"), (7, "slow"), (7, "fast")):
    g = group(N, 1); st = g.serve(MSG[:40], form, 1 / 16); L = st.log
    check("N = %d, %s form: %d of 40 verify, %.1f attempts each, %d audits, %d true refusals of the test, %d misses with a dispute, no event" % (
        N, form, L["signed"], L["attempts"] / 40, L["audits"], L["refused by the test"], L["missed"]), L["signed"] == 40 and not st.events and st.form == form)

print("2. Lies: the step that gave the first event; all messages are signed, and only cheaters are named or late")
BIG = 600000
low, resp = {"low": lambda m, x: m | {k: (v + BIG) % q for k, v in m.items() if k != "D"}}, {"response": lambda m, x: bump(m, 5, BIG) % q}
tally = {n: lambda m, x: m | {"B": bump(m["B"], x.j)} for n in ("audit value", "check value")}
def explain(m, x):      # a pad that fits the false message
    l = next(iter(m)); return m | {l: (m[l] + BIG * (1 if x.j < l else -1)) % q} if m[l].dtype == np.int64 else m
def fit_sketch(m, x): l = next(iter(m)); return m | {l: (m[l] + (1 if x.j < l else -1) * BIG * x.om[:, 5]) % q}
def wide(m, x): return bump(m[0], 5, BIG) % q, m[1]
PLAYS = {
    "a false bit of Top": {"top": lambda m, x: (one(m[0]), m[1])}, "a false token": {"top": lambda m, x: (m[0], b"x")}, "a false low part": low,
    "a false D": {"low": lambda m, x: m | ({"D": (m["D"] + 2**45) % P} if "D" in m else {})}, "a false value in a tally": tally,
    "a reveal that differs": {"audit reveal": lambda m, x: (one(m[0]), m[1])}, "then a false echo": low | {"echo value": tally["audit value"]},
    "then a false point of a sum": low | {"sum": lambda m, x: bump(m)}, "then of a block": low | {"block": lambda m, x: bump(m)}, "then a pad that fits": low | {"pads": explain},
    "and false points of the key": low | {"pads": explain, "key point": lambda m, x: bump(m)}, "a tally, then a false blind": tally | {"blind": lambda m, x: bump(m)},
    "a tally, then a word that fits": tally | {"word": lambda m, x: bump(m, x.j) if x.ring is B else m}, "a false point of b": {"b": lambda m, x: bump(m)}, "a false response": resp,
    "with no account": resp | {"account": lambda m, x: None}, "with a list that fits": resp | {"list": wide}, "with a sketch that fits": resp | {"sketch": fit_sketch},
    "silence at Top": {"top": lambda m, x: None}, "at the commitment": {"check commit": lambda m, x: None}, "at the response": {"response": lambda m, x: None},
    "at the cells": {"cells": lambda m, x: None}, "false noise": {"noise": wide}, "false cells": {"cells": lambda m, x: (m + 3) % 2**r}, "a false term": {"term": lambda m, x: (m + 9000) % (q - 1)},
    "false leaves that fit a false response": resp | {"lists": lambda m, x: [bump(v, 5, BIG) % q for v in m]}, "a false void": {"void": lambda m, x: True},
    "false noise and a false key for it": {"noise": wide, "opening": lambda m, x: Box(**vars(m) | {"kappa": bump(m.kappa)})},
    "a false share in an audit": {"opening": lambda m, x: Box(**vars(m) | {"a": bump(m.a, 7, 2**16) % R17})}, "a false term key": {"opening": lambda m, x: Box(**vars(m) | {"keys": one(m.keys)})},
    "a false dither": {"opening": lambda m, x: Box(**vars(m) | {"u": m.u ^ 1})}, "false points in an audit": {n: lambda m, x: bump(m) for n in ("nonce sums",)},
    "of masks": {"mask sums": lambda m, x: bump(m)}}
def sound(g, st, n): return st.log["signed"] == n and st.named | st.late <= set(g.cheat) and all(e.named or e.late for e in st.events)
carried, served, freed = 0, 0, 0
for name, moves in PLAYS.items():
    out, good = [], True
    for N, who in ((4, (2,)), (7, (1, 4))):
        g = group(N, 2, {j: moves for j in who}); st = g.serve(MSG[:4], "slow", 0.3); carried += len(st.moved); served += g.served; freed += len(st.freed)
        good &= sound(g, st, 4) and st.named | st.late == set(who); out.append("%s, %s %s" % (st.events[0].at if st.events else "none", "late" if st.late else "named", sorted(st.named | st.late)))
    check("%s: %s" % (name, "; ".join(out)), good)
g = group(7, 3, {1: resp, 7: {"test": lambda m, x: bump(m)}}); st = g.serve(MSG[:3])
check("a holder outside S that sends false values on accounts is named beside the liar: %s" % sorted(st.named), sound(g, st, 3) and st.named == {1, 7})
for name, moves in (("a false value for a key", {"fast": lambda m, x: (one(m[0]), m[1])}), ("a false locked response", {"fast": lambda m, x: (m[0], bump(m[1], 5, BIG) % q)})):
    g = group(7, 4, {2: moves}); st = g.serve(MSG[:4], "fast")
    check("fast form, %s: the slow form signs on the same attempt and stays, with no name" % name, sound(g, st, 4) and st.form == "slow" and not st.events)
def noisy(rng):
    def change(m):
        if isinstance(m, np.ndarray): return bump(m, rng.integers(m.size)) if m.size else m
        if isinstance(m, Box): return Box(**change(vars(m)))
        if isinstance(m, dict): k = list(m)[rng.integers(len(m))]; return m | {k: change(m[k])}
        if isinstance(m, (tuple, list)): i = rng.integers(len(m)); return type(m)(change(v) if i == n else v for n, v in enumerate(m))
        return not m if isinstance(m, bool) else b"x"
    return lambda name, m, x: m if name == "account" or rng.random() > 0.04 else None if rng.random() < 0.1 else change(m)
runs = []
for seed in range(12):
    rng = np.random.default_rng(seed); g = group(7, 10 + seed, {int(j): noisy(rng) for j in rng.choice(range(1, 8), 2, replace=False)}); st = g.serve(MSG[:5], ("slow", "fast")[seed % 2], 0.2)
    runs.append(sound(g, st, 5)); carried += len(st.moved); served += g.served; freed += len(st.freed); runs[-1] = runs[-1], len(st.named), len(st.late)
check("12 runs with two cheaters that change or drop one message in 25: %d named, %d late, nobody else" % tuple(sum(x[i] for x in runs) for i in (1, 2)), all(x[0] for x in runs))
check("after events %d stage items and nonces were carried to another set, and %d opened or were released there; %d nonces outlived a failed batch" % (carried, served, freed), served > 100 and freed > 10)
g = group(4, 9); plan, tries = [(g.core(g.all), g.core(g.all), g.nonce(g.all)) for _ in range(8)], 0
while not (void := [a for a in g.batch(g.all, (1, 2, 3), plan) if a.void]): tries += 1
try: g.audit(void[0]); good = True
except Event: good = False
check("a true void, found after %d batches, passes its audit" % tries, good)

print("3. Controls: each move under all rules, and with one rule dropped")
def twin(name, move, rule=None):
    a, b = move(()), move((rule or name,)); check("%s: under all rules %s; dropped, %s" % (name, a[1], b[1]), not a[0] and b[0])
def start(drop, seed=5, n=2):
    g = group(4, seed, {3: {}}, drop); M, S = g.all, (1, 2, 3); return g, S, g.batch(M, S, [(g.core(M), g.core(M), g.nonce(M)) for _ in range(n)])
def made_up(g, a, j, tokens):
    while True:
        W = g.rng.integers(0, 2, 6144).astype(np.uint8)
        if g.after_top(a, Box(msg=MSG[0], d=[b""]), W): g.take_top(j, a, W, tokens); return W
def until(g, S, stop, coin=1):
    """Honest attempts up to Mask. Gives the first one whose low part passes."""
    g.fast, g.slow = None, lambda a: "stop"
    while True:
        for a in g.batch(g.all, S, [(g.core(g.all), g.core(g.all), g.nonce(g.all)) for _ in range(4)]):
            if not a.void and g.attempt(a, MSG[0], lambda: g.kit(g.all, coin)) == "stop": del g.slow; return a

def traded(drop):
    keep = {}
    def first(m, x): keep[x.att.name] = -(m % OM); return m + keep[x.att.name]
    claim = lambda l: lambda m, x: Box(**vars(m) | {"keys": m.keys | {l: (m.keys[l] + keep[x.att.name]) % q}}) if drop else m
    g = group(7, 6, {1: {"term": first, "opening": claim(2)}, 2: {"term": lambda m, x: (m - keep[x.att.name]) % q, "opening": claim(1)}}, drop); st = g.serve(MSG[:6], "slow", 0.3)
    if st.events: return False, "an %s names %s" % (st.events[0].at, sorted(st.named))
    e = np.mean([centred(sum(g.mem[j][a.name].d for j in a.S) - OM * a.J).mean() for a in st.last]) / OM
    return st.log["audits"] > 3 and e < -0.4, "%d audits pass, and the error of the rounding has the mean %+.2f cell" % (st.log["audits"], e)
twin("pad keys in audits", traded)
rng = np.random.default_rng(7); rate = []
for cheat in (0, 8):      # on values: 17 signers, cells of 11 bits with ten kept
    miss = 0
    for _ in range(2000):
        t0 = rng.integers(-4095, 4097, 1536); part = rng.integers(0, OM, (17, 1536)); tot = part[cheat:].sum(0) + part[:cheat].sum(0) % OM
        err = tot - OM * (8 + rng.integers(0, 2, 1536)) + rng.normal(0, 1650, 1536) + times(sample_in_ball(ps, rng.bytes(48)), t0)
        miss += (abs(rng.integers(-G2 + 220, G2 - 220, 1536) + err) > G2).sum() > 55
    rate.append(miss / 20)
check("on values, eight of 17 who set the low parts of their terms raise the releases with over 55 hints from %.1f%% to %.0f%%" % tuple(rate), rate[0] < 4 and rate[1] > 20)

def twice(drop):
    g, S, left = start(drop, n=16); g.index, g.dispute, M, first = lambda a: 0, lambda a: None, g.all, left[0]; g.audit(first)
    b = next(a for a in left[1:] if not a.void and g.attempt(a, MSG[0], lambda: g.kit(M)) in ("signed", "missed"))
    if refused(lambda: [g.show(j, b, 0, ("answered",), "disputed") for j in S]): return False, "the second list is refused"
    mu = {j: g.noise(first, j, c.kappa, c.a)[0] - c.list for j, c in first.opened.items()}; y = sum(g.mem[j][b.name].lists[0] + mu[j] for j in S)
    n = int((divide((b.v.z - y) % q, b.v.c) == g.s1).sum()); return n == 1280, "%d of 1280 coefficients of s1" % n
twin("one opening", twice)

def reopen(drop, show):
    g, S, (a, _) = start(drop); got = {j: g.top(j, a, MSG[0]) for j in show}; tokens = {j: x[1] for j, x in got.items()}
    try:
        W = made_up(g, a, 2, tokens); g.take_top(3, a, W, {l: g.mem[l][a.name].token for l in S}); c1 = g.view(a, 2).c
        x1 = (g.stage(2, a, 0)[0, 1] + g.stage(3, a, 0)[0, 1]) % q; b = g.batch((1, 3, 4), (1, 3, 4), [a.core + (a.nonce,)])[0]
    except Refuse as e: return False, "refused (%s)" % e
    g.attempt(b, MSG[1], lambda: g.kit((1, 3, 4))); at = slice(256, 512)
    n = int((divide((x1 - 16 * OM * a.J[at] - b.v.psi[0][at] + 16 * OM * b.J[at]) * inv16 % q, b.v.c - c1) == g.s2[at]).sum()); return n == 256, "%d of 256 coefficients of s2" % n
twin("token", lambda drop: reopen(drop, (2, 3))); twin("rule on S", lambda drop: reopen(drop, (1, 2, 3)))

def early(drop):
    g, S, (a, _) = start(drop); tokens = {j: g.top(j, a, MSG[0])[1] for j in S}
    for j in S: made_up(g, a, j, tokens); g.stage(j, a, 0); g.take_stage(j, a, 0, np.zeros(768, np.int64))
    agree = g.tally(S, ("echo", a.name), lambda j: (g.view(a, j).d[-1], {B: None}))[0]
    try: x = [through(Fq, {j: g.bare(j, a, g.psi(g.me(j), a, g.view(a, j).c)[:256]), 3: g.psi(g.me(3), a, g.view(a, j).c)[:256]}, 0) for j in (1, 2)]
    except Refuse: return agree, "the echo fails on split views, and no point leaves"
    n = int((divide((x[0] - x[1]) * inv16 % q, g.view(a, 2).c - g.view(a, 1).c) == g.s2[:256]).sum()); return n == 256, "%d of 256 coefficients of s2" % n
twin("echo", early)

def late_audit(drop):
    g = group(4, 5, {3: {}}, drop); a = until(g, (1, 2, 3), None)
    if refused(lambda: g.audit(a)): return False, "refused"
    W = sum(g.mv(y) + yp for y, yp in (g.noise(a, j, c.kappa, c.a) for j, c in a.opened.items())); d = sum(a.notes[j].cells * OM + c.low for j, c in a.opened.items())
    xi = 16 * (W + G2 - d) + sum(c.u for c in a.opened.values()); n = int((divide((xi + 16 * OM * a.J - np.concatenate(list(a.v.psi.values()))) * inv16 % q, a.v.c) == g.s2).sum())
    return n == 1536, "%d of 1536 coefficients of s2" % n
twin("audit before Top", late_audit)

def false_D(drop):
    g = group(4, 5, {3: {}}, drop); a = until(g, (1, 2, 3), None)
    for j in a.S: v = g.view(a, j); v.D = (v.D - LEVEL * P // 2**41) % P; v.d[-1] = H(v.d[-2], v.psi[1], v.D); g.begin(j, a)      # the reply held another D
    passed = g.tally(a.S, ("check", a.name), lambda j: (g.view(a, j).d[-1], g.wires(a, g.view(a, j))))[0]
    try: b = fits(B, {j: g.bpoint(j, a) for j in a.S}, 1)
    except Refuse: return passed, "the tally fails and b stays shut"
    return b is not None, "the verdict on the false number opens"
twin("tally before b", false_D)
def resumed(drop):
    g = group(4, 5, {3: {}}, drop); a = until(g, (1, 2, 3), None); name = ("check", a.name)
    for j in a.S: v = g.view(a, j); v.D = (v.D + 2**44) % P; v.d[-1] = H(v.d[-2], v.psi[1], v.D); g.begin(j, a)
    view = lambda j: (g.view(a, j).d[-1], g.wires(a, g.view(a, j))); g.echo(a.S, ("echo", a.name), lambda j: view(j)[0], lambda j: g.step(j, a, ("checking",), "echoed"))
    terms = [g.bare(j, a, g.term(g.me(j), a.S, name, *view(j))) for j in (1, 2)]      # terms and words are claimed in the clear
    g.cheat[3] = hook({"check value": lambda m, x: {r.name: r.sub(r.zero(r.copies), r.add(terms[0][r.name], terms[1][r.name])) for r in (B, Fq, FP)}})
    try: return g.tally(a.S, name, view, lambda j: g.begin(j, a))[0], "the tally passes on a false D"
    except Refuse: return False, "a signer in the echo has given the tally up"
twin("giving a tally up", resumed)
def passes(n, level, cells=33):
    """The chance that verdict() admits the cell of kit(): the coin, plus theta, less the level and the gap to the next cell, lies on one of the cells. All in turns of the circle."""
    F = lambda x: np.where(x < .5, 1 - np.exp(-CIRCLE * np.clip(x, 0, .5)), 1 - np.exp(-CIRCLE / 2) * (1 - np.clip((x - .5) * 2**12, 0, 1)))
    z, sd = np.linspace(-12, 12, 4801), n / (3 * STEP); w = np.exp(-z**2 / 2); th = (z * sd - sd**2 / 2) / CIRCLE
    edge = level + (np.arange(512)[:, None] + .5) / 512 / 64 - th
    return float(((F(edge + cells / 64) - F(edge)).mean(0) * w).sum() / w.sum())
true, zero, wide_open = ([passes(n, lv, c) for n in (675, 606)] for lv, c in ((LEVEL / 2**41, 33), (0, 33), (0, 48))); model = np.exp(-LEVEL / 2**41 * CIRCLE) * (1 - np.exp(-CIRCLE / 64)) * 64 / CIRCLE
check("computed for shifts of length 675 and 606: a verdict on the true D passes with %.4f and %.4f (model %.4f), and one at level 0 with %.3f and %.3f; control: with no upper edge in reach %.4f and %.4f" % (*true, model, *zero, *wide_open),
      all(abs(x - model) < 1e-6 for x in true) and zero[1] - zero[0] > 0.01 > wide_open[1] - wide_open[0])

def split_b(drop):
    g = group(4, 5, {3: {}}, drop); a = until(g, (1, 2, 3), None, 0); g.check(a, ("check", a.name), lambda j: g.begin(j, a))
    for j in a.S: g.step(j, a, ("checking",), "passed")
    pts = {j: g.bpoint(j, a) for j in a.S}; assert fits(B, pts, 1).any()
    m = {j: g.respond(j, a, {0: B.zero(1), j: pts[j]}) for j in (1, 2)}; x = g.mem[3][a.name]
    z = (m[1] + m[2] + g.z(3, a, x) - sum(g.mask(g.key(j, 3), g.mem[j][a.name].vx, j, 3) for j in (1, 2))) % q
    good = g.finish(a.v, z); return good, "a refused response %s" % ("is released and verifies" if good else "stays noise")
twin("polynomial in masks", split_b)

def answered(drop):
    g = group(4, 5, {3: {}}, drop); g.dispute = lambda a: None
    while True:
        a = until(g, (1, 2, 3), None)
        if g.slow(a) != "refused by the test": return g, a
def two_sketches(drop):
    g, a = answered(drop); om = [weights(Fq, 3, 1280, a.vx, dl) for dl in (b"1", b"2")]; w = (om[0] - om[1]) % q
    guess = (dot(Fq, w, (a.resp[1] - g.mask(g.key(1, 3), a.vx, 1, 3)) % q) - g.sketch(1, a, b"1")[2] + g.sketch(2, a, b"2")[1]) % q
    good = (guess == dot(Fq, w, g.z(1, a, g.mem[1][a.name]))).all(); return good, "three sums of one honest response %s" % ("show" if good else "stay hidden")
twin("view in sketches", two_sketches)
def gate(drop):
    g, a = answered(()); D = {j: H(a.vx, b"" if drop else dl) for j, dl in ((1, b"1"), (2, b"2"))}
    try: g.key_dispute(1, 2, D, {1: g.sketch(1, a, b"1")[2], 2: g.sketch(2, a, b"2")[1]}, lambda *x: 0)
    except Refuse: return False, "no holder answers"
    except Event: return (g.shown == g.key(1, 2)).all(), "the key of two honest signers opens"
twin("the digest in signed sketches", gate)

def search(drop):
    g = group(4, 5, {3: {}}, drop); M, S = g.all, (1, 2, 3); plan = [(g.core(M), g.core(M), g.nonce(M))]; salts = [g.rng.bytes(32) for _ in M]
    def size(rid): a = Box(name=("att", rid, 0)); return abs(np.random.default_rng(words(4, "private", g.kappa(g.me(3), a, 3), a.name, 3)).normal(0, 1, 1280)).max()
    tries = [salts[:2] + [g.rng.bytes(32)] + salts[3:] for _ in range(3000)]; best = max(tries, key=lambda s: size(H("name", g.kid, M, S, [[it.name for it in plan[0]]], s, b"")))
    x = size(g.batch(M, S, plan, best)[0].name[1]); return x > 4.7, "its largest noise has %.1f deviations" % x
twin("fresh bytes", search)

def unseen(moves, rho, end):
    def move(drop):
        g = group(4, 8, {}, drop); g.cheat[2] = hook(moves(g)); st = g.serve(MSG[:2], "slow", 0 if "audits of attempts" in drop else rho, cap=60)
        return not st.events and st.log[end] > 5, "%d signed, %d %s, named %s" % (st.log["signed"], st.log[end], end, sorted(st.named))
    return move
def to_zero(g):      # a cheater that reads the honest messages first moves one place out of the window
    def move(m, x):
        b, at, O = next(v for v in g.blocks(x.att, 0) if 2 in v[2]); return m | {(0, b): bump(m[0, b], 0, -g.psi(Ev(g, 0, 0), x.att, x.att.v.c)[at[0]]) % q} if x.s == 0 else m
    return {"low": move}
twin("audit of refusals", unseen(to_zero, 0, "refused"))
twin("audits of attempts", unseen(lambda g: {"noise": wide}, 0.3, "missed"))
def beside(lie, step):      # a holder outside S answers a dispute on a liar with a malformed value
    def move(drop):
        first = []
        for bend in (lambda m, x: m + q if m.dtype == np.int64 else m + 32, lambda m, x: m[:0]):
            g = group(7, 3, {1: lie, 7: {step: bend}}, drop); st = g.serve(MSG[:3]); first.append(sorted(st.events[0].named) if sound(g, st, 3) else None)
        return first != [[1, 7]] * 2, "the first event names %s and %s" % tuple(first)
    return move
twin("a malformed value on an account", beside(resp, "test"), "decoding beside a malformed answer")
twin("a malformed point in a key dispute", beside(low | {"pads": explain}, "key point"), "decoding beside a malformed answer")

print("4. Malformed messages of one cheater: under all rules, and with the test of forms dropped")
def bent(moves, rho, who=2):
    def move(drop):
        g = group(4, 2, {}, drop); g.cheat[who] = hook(moves(g))
        try: st = g.serve(MSG[:2], "slow", rho, cap=24)
        except (KeyError, IndexError) as e: return True, "the coordinator stops (%s)" % type(e).__name__
        said = "%d signed, %d audits pass, named %s" % (st.log["signed"], st.log["audits"], sorted(st.named))
        return (not st.named | st.late if drop else not (sound(g, st, 2) and st.named == {who})), said
    return move
claim = lambda **fields: lambda m, x: Box(**vars(m) | {k: fn(m, x) for k, fn in fields.items()})
def own_pad(m, x): v = next(iter(m.values())); m.update({x.j: np.full(len(v), BIG)} if v.dtype == np.int64 else {}); return m
def no_pad(m, x): l, v = next(iter(m.items())); return {k: w for k, w in m.items() if k != l} | {x.j: (BIG + (v if x.j < l else -v)) % q}
def wide_share(g):      # a + 2^17 k meets the sums modulo 2^17, and q a wraps in 64 bits
    def share(m, x):
        a, want, t = m.a.copy(), g.mem[2][x.att.name].y, -BIG * pow(2**47, -1, q) % q
        for k in (k for top in (t, t - q) for k in range(top * 2**47 // q - 3, top * 2**47 // q + 4) if abs(k) < 2**46):
            a[5] = int(m.a[5]) + k * R17
            if (g.noise(x.att, 2, m.kappa, a)[0] == want).all(): break
        return a
    return {"noise": wide, "opening": claim(a=share)}
def two_rows(g):      # a key written twice equals the true key in a comparison by broadcast, and gives another stream
    s = lambda k, x: g.stream(k, Fq, 1536, ("term", x.att.name), 2, 3); key = lambda x: g.mem[2][x.att.name].keys[3]
    return {"term": lambda m, x: (m - s(key(x), x) + s(np.stack([key(x)] * 2), x)) % q, "opening": claim(keys=lambda m, x: m.keys | {3: np.stack([m.keys[3]] * 2)})}
def two_rows_noise(g):
    def noise(m, x): rec = g.mem[2][x.att.name]; rec.kappa = np.stack([rec.kappa] * 2); return g.noise(x.att, 2, rec.kappa, rec.a)
    return {"noise": noise}
def below_zero(g):
    def part(m, x): v = g.mem[x.j][x.att.name].d - x.att.notes[x.j].cells * OM; return m.low if x.att.notes[x.j].void else np.where(v >= OM, v - q, v)
    return {"cells": lambda m, x: (m + 3) % 2**r, "opening": claim(low=part)}
def high_byte(m, x): k = next(iter(m[0])); v = m[0][k].copy(); v[0] ^= 32; return m[0] | {k: v}, m[1]
for name, moves, rho, who in (
        ("a false low part, then a pad under its own number", lambda g: low | {"pads": own_pad}, 0, 2), ("then with a pad left out", lambda g: low | {"pads": no_pad}, 0, 2),
        ("false noise, then a share over 17 bits", wide_share, 0.5, 2), ("a false term, then a term key in two rows", two_rows, 0.5, 2),
        ("other noise, then a noise key in two rows", two_rows_noise, 0.5, 2), ("false cells, then a low part below zero", below_zero, 0.5, 2),
        ("false cells over 11 bits, with the true low part", lambda g: {"cells": lambda m, x: m + 3 + 3 * OM * 2**r}, 0.5, 2),
        ("the same on a term of another type", lambda g: {"term": lambda m, x: m.astype(object), "cells": lambda m, x: m + 3 + 3 * OM * 2**r}, 0.5, 2),
        ("a true point plus q", lambda g: {"core sums": lambda m, x: m + q}, 0.5, 3), ("a byte of Top over 31", lambda g: {"top": high_byte}, 0, 2)):
    twin(name, bent(moves, rho, who), "forms")
def empty_b(drop):
    g = group(4, 5, {2: {"b": lambda m, x: np.zeros(0, np.uint8)}}, drop); a = until(g, (1, 2, 3), None, 0); assert g.verdict(Ev(g, 0, 0), a.v).any()
    try: return g.slow(a) == "signed", "a refused response is released and verifies"
    except Event as e: return e.named != {2}, "named %s" % sorted(e.named)
twin("an empty point of b", empty_b, "forms")

print("5. Requests of a lying coordinator: under all rules, and with one test of the signers dropped")
def degree(drop):
    g = group(4, 5, {3: {}}, drop); a = until(g, (1, 2, 3), None, 0); g.check(a, ("check", a.name), lambda j: g.begin(j, a))
    for j in a.S: g.step(j, a, ("checking",), "passed")
    pts = {j: g.bpoint(j, a) for j in a.S}; assert fits(B, pts, 1).any()
    try: m = {j: g.respond(j, a, {0: B.zero(1), 1: pts[1], 2: pts[2]}) for j in (1, 2)}
    except Refuse as e: return False, "refused (%s)" % e
    z = (m[1] + m[2] + g.z(3, a, g.mem[3][a.name]) - sum(g.mask(g.key(j, 3), g.mem[j][a.name].vx, j, 3) for j in (1, 2))) % q
    return g.finish(a.v, z), "a refused response is released and verifies"
twin("degree of the polynomial", degree)
def below(drop):
    g, S, left = start(drop, n=16); g.index, g.dispute, M, first = lambda a: 0, lambda a: None, g.all, left[0]; g.audit(first)
    b = next(a for a in left[1:] if not a.void and g.attempt(a, MSG[0], lambda: g.kit(M)) in ("signed", "missed"))
    try: got = {j: g.show(j, b, -MASKS, ("answered",), "disputed").lists[-MASKS] for j in S}
    except Refuse as e: return False, "refused (%s)" % e
    y = sum(got[j] + g.noise(first, j, c.kappa, c.a)[0] - c.list for j, c in first.opened.items())
    n = int((divide((b.v.z - y) % q, b.v.c) == g.s1).sum()); return n == 1280, "%d of 1280 coefficients of s1" % n
twin("range of the index", below)
def core_twice(drop):
    g = group(4, 5, {3: {}}, drop); M, S = g.all, (1, 2, 3); g.slow = lambda a: "stop"
    while True:
        both = g.core(M), g.core(M)
        try: a, b = g.batch(M, S, [both + (g.nonce(M),), both + (g.nonce(M),)])
        except Refuse as e: return False, "refused (%s)" % e
        if not (a.void or b.void) and g.attempt(b, MSG[0], lambda: g.kit(M)) == "stop": break
    g.audit(a); W = sum(g.mv(y) + yp for y, yp in (g.noise(a, j, c.kappa, c.a) for j, c in a.opened.items())); d = sum(a.notes[j].cells * OM + c.low for j, c in a.opened.items())
    xi = 16 * (W + G2 - d) + sum(c.u for c in a.opened.values()); n = int((divide((xi + 16 * OM * b.J - np.concatenate(list(b.v.psi.values()))) * inv16 % q, b.v.c) == g.s2).sum())
    return n == 1536, "%d of 1536 coefficients of s2" % n
twin("a stage item in two attempts, against the test at Join and the test of its binding", core_twice, "one attempt for an item")
def unbound(drop):      # the items are free again at signer 1, and the attempt keeps its state
    g = group(4, 5, {}, drop); a = until(g, (1, 2, 3), None); b, c = g.batch(g.all, a.S, [(g.core(g.all), g.core(g.all), g.nonce(g.all)) for _ in range(2)])
    g.close(1, a, "release"); g.close(1, b, "ready"); g.top(1, c, MSG[0]); g.close(1, c, "stage 0"); g.mem[1][c.core[0].name].__dict__.update(state="bound", att=b.name); g.view(c, 1).c = a.v.c
    n = sum(not refused(fn) for fn in (lambda: g.begin(1, a), lambda: g.audit(b), lambda: g.stage(1, c, 0))); return n == 3 if drop else n > 0, "%d of Release, audit and a stage go on" % n
twin("on items that are not bound to the attempt", unbound, "one attempt for an item")
def set_twice(drop):
    g = group(4, 5, {3: {}}, drop); M, S, T = g.all, (1, 3, 3), (2, 3, 4)
    try:
        while (a := g.batch(M, S, [(g.core(M), g.core(M), g.nonce(M))])[0]).void: pass
    except Refuse as e: return False, "refused (%s)" % e
    tokens = {j: g.top(j, a, MSG[0])[1] for j in (1, 3)}; W = made_up(g, a, 1, tokens); g.take_top(3, a, W, tokens); c1 = g.view(a, 1).c
    x1 = (g.stage(1, a, 0)[0, 0] + g.stage(3, a, 0)[0, 0]) % q; b = g.batch(T, T, [a.core + (a.nonce,)])[0]; g.attempt(b, MSG[1], lambda: g.kit(T)); at = slice(0, 256)
    n = int((divide((x1 - 16 * OM * a.J[at] - b.v.psi[0][at] + 16 * OM * b.J[at]) * inv16 % q, b.v.c - c1) == g.s2[at]).sum()); return n == 256, "%d of 256 coefficients of s2" % n
twin("test of S", set_twice)
def one_name(drop):      # a corrupt prover signs two statements under one name: a row on the key, and the zero row
    g = group(4, 3, {1: {}}, drop); seen, answers = [], g.answers; g.answers = lambda *x: seen.append(answers(*x)) or seen[-1]
    for by in (0, 1):
        try: g.accounts((1,), ("response",), lambda ev: {Fq: by * ev.wire(g.k1)})
        except Event: pass
    good = (through(Fq, {l: (seen[1][l] - seen[0][l]) % q for l in (2, 3)}, 0) == dot(Fq, weights(Fq, 3, 1280, g.summary), g.s1 % q)).all()
    return good, "three sums of s1 %s" % ("show" if good else "stay hidden")
twin("rows in the summary", one_name)
def labels(drop):      # each label of a stream of seeds serves one ring, in a run with a failed tally and accounts
    tools, rings = sys.modules["_names_serac"], {}; old = tools.piece
    tools.piece = lambda seed, ring, n, whole, label: rings.setdefault(label, set()).add(ring.name) or old(seed, ring, n, whole, label)
    try: group(4, 2, {2: PLAYS["a tally, then a word that fits"]}, drop).serve(MSG[:2]); group(4, 2, {2: resp}, drop).serve(MSG[:2])
    finally: tools.piece = old
    n = sum(len(x) > 1 for x in rings.values()); return n > 0, "%d of %d labels serve two rings" % (n, len(rings))
twin("ring in labels", labels)
sys.exit(1 if bad else 0)
