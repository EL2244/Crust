"""The split of the tables' rows between checks C and D (section 3 of proofs/exact-stateless.md), on the parties of _names_stateless.py with the order of their rounds changed.

Run:  python3 names_stateless_overlap.py        (a few minutes)
Four parties sign at full size on real seeds and points, with one leader, one slot, one attempt and a dealt key. Party 1 coordinates and calls the parties as code, and party 2 cheats.
Under the rule each check covers the rows before its digest. In the control, check D covers all rows of the tables, and accounts stay as in row 47.
The tables take 23 rounds, of which 12 lie before the digest of check C. A check is one step of this engine, so the rounds that section 3 puts beside checks B and C run here after each pass.
Only step 4 and Shift run beside tables. A check that fails while later replies are out does not run.
"""
import sys
from pathlib import Path
FILE = str(Path(__file__).parent / "_names_stateless.py"); src = open(FILE).read()
a = src.index('    for t in S: th[t] = (bare(B, ("theta", t, 0)'); b = src.index('    def mark(t):')
body = src[a:b]
l_theta, l_top, l_w1, l_e = body.split("\n")[:4]
tables = body[body.index("    def tables(t):"):body.index("    def fetch(t):")]
fetch = body[body.index("    def fetch(t):"):body.index("    yield from par(fetch")]
shift = body[body.index('    v = {t: s.gate("open"'):].rstrip("\n"); assert shift.endswith("; yield")
new = tables + '''    live = [tables("w"), tables("y")]
    def step():
        for g in list(live):
            try: next(g)
            except StopIteration: live.remove(g)
    s.defer = MODE == "late"
    for _ in range(10):
        step(); yield
''' + l_theta + "\n" + l_top.replace("; yield", "; step(); yield") + "\n" + l_w1 + "\n" + l_e + "\n" + fetch + '''    fs = [fetch("w"), fetch("y")]
    for g in fs: next(g)
    step(); yield
    for g in fs: next(g, None)
    yield "check", "check C"
    s.rows += s.late; s.late, s.defer = [], False
    for _ in range(8):
        step(); yield
''' + shift[:-len("; yield")] + '''; step(); yield
    while True:
        step()
        if not live: break
        yield
'''
src = src[:a] + new + src[b:]
def put(old, new):
    global src
    assert src.count(old) == 1, old; src = src.replace(old, new)
put("if row: s.rows.append((ring, terms, ring.sub(lin, box.v)))", "if row: (s.late if s.defer and isinstance(name, tuple) and isinstance(name[0], tuple) and name[0][0] == 'mask' else s.rows).append((ring, terms, ring.sub(lin, box.v)))")
put("s.places, s.rows, s.sent, s.dealer, s.facts, s.log = [], [], [], None, {}, {}", "s.places, s.rows, s.sent, s.dealer, s.facts, s.log = [], [], [], None, {}, {}; s.late, s.defer = [], False")
put("o.dispute(live, used); assert o.out & {*used, me.dealer and me.dealer.d}", "o.dispute(live, used)\n                        if sum(x[1] == 'fails' for x in o.log) == 3: raise Stuck")
class Stuck(Exception): pass
done = []
def say(name, good): done.append(bool(good)); print("ok  " if good else "FAIL", name, flush=True)
def play(mode):
    g = {"__name__": "x", "__file__": FILE, "MODE": mode, "Stuck": Stuck}; exec(src, g); Stored, Coordinator, stock, np, p = (g[x] for x in ("Stored", "Coordinator", "stock", "np", "p"))
    def lie(*pref):
        def move(name, x):
            if name == "honest": return False
            if (name if isinstance(name, tuple) else (name,))[:len(pref)] != pref: return x
            x = x.copy(); x[0] = x[0] ^ 1 if x.dtype != np.int64 else (x[0] + 1) % p
            return x
        return move
    k = Stored(4, 1, 3); m0 = [m for m in (b"m%d" % i for i in range(60)) if stock(k, m)[2] == ["sign"]][0]; want = stock(k, m0)[0]
    base = Coordinator(k, form="folds"); head = base.head(m0, (0,), (0, 0), list=4); end, script = base.session(head)
    B = [i for i, s in enumerate(script) if s[0] == "check"][1] + 1; signs = base.last(m0, 0, 0, [(0, 0)]) == want; v0 = {t: base.seen["shift", t].copy() for t in "wy"}
    def fresh(**kw):
        o = Coordinator(k, **kw); o.facts, o.told = {x: v for x, v in base.facts.items() if x[0] == "gate"}, dict(base.told); return o
    ends = {}
    for r in (4, 12, 13, 22):      # the checks that fail, the parties that are named, and whether the standard's signature comes
        o = fresh(form="folds", cheat={2: lie(("mask", "w"), r)})
        try: good = o.sign(m0, start=(head, script[:B])) == want
        except Stuck: good = False
        ends[r] = ([x[0][-1] for x in o.log if x[1] == "fails"], o.out, good)
    def move(x):
        for n in x:
            if isinstance(n, tuple) and n[:2] == (("mask", "w"), 15): x[n][0] ^= 1; break
    o = fresh(form="folds", move=move); end, view = o.session(head, script=script[:B])
    shut = end == ("stop", "check D") and not any(o.ok.values()) and all(o.build(j, head, view + [("check", {})]).step == ("stop", "no pass") for j in k.all)
    return signs, ends, all((o.seen["shift", t] == v0[t]).all() for t in "wy") and shut
a, b = play("text"), play("late")
say("an honest session signs", a[0])
say("a false point in round 4 or 12 of the tables fails check C, and one in round 13 or 22 check D; each names its sender at one stop, and the signature stays", a[1] == {r: ([x], {2}, True) for r, x in ((4, "C"), (12, "C"), (13, "D"), (22, "D"))})
say("after a false reply in round 15 Shift opens the values of the true view, nobody passes check D, and no party goes on to the masks of Mark", a[2])
say("control: if check D covers all tables, a false point in round 4 or 12 fails check D three times with no name", all(b[1][r] == (["D"] * 3, set(), False) for r in (4, 12)))
say("   there an honest session still signs, and a false point in round 13 or 22 still names its sender", b[0] and all(b[1][r] == (["D"], {2}, True) for r in (13, 22)))
sys.exit(not all(done))
