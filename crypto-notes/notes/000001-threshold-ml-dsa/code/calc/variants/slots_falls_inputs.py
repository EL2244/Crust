"""Tables 2 and 3 of proofs/exact-on-slots-adaptive.md, played as messages among four and seven holders.

Run: python3 slots_falls_inputs.py        (about two minutes)
Holders take messages and make the tests of Table 2. Real: seeds, slots, bundles, covers, pads and chains, on linear forms modulo 32003, in one ring with one lane and four places a step.
Ideal: the key, set-ups, fresh runs, batches, marks and checks. One factor of each product is a constant, the challenge is a hash of attempt and message, and fallen holders go on by the code.
Each course runs twice, as the real run and as the game of the proof, in which carriers shift six places to fresh values. Ranks decide whether the two views
have one distribution, and a second rank counts the sums on the key that the real view fixes. There is one set-up. slots_falls_fill.py plays the rules on fill in the three rings of the signer.
"""
import sys

from _slots_falls_parties import *

done = []
def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)

arcs = lambda T, f: tuple(tuple((i + t) % T for t in range(f + 1)) for i in range(T))
def form(N, f, kappa, top, low, band, key="all", T=None, few=None, result=4, lift=False, panels=None, spread=None, cap=2):
    T = T or N
    return dict(result=result, lift=lift, N=N, f=f, T=T, kappa=kappa, few=few, streams="F", servers=False, cap=cap, senders=dict(rho=key, t=key, top=top, low=low, band=band, z=low),
                panels=panels or arcs(T, f), pattern=tuple(i % (spread or few or kappa) for i in range(n_)))

def decode(n, sent, atts, fill=False):
    """The reply of the coordinator to one round."""
    P, out = n.prof, {}
    for m in sent.values():
        for name, x in m["terms"].items(): out[name] = out.get(name, Lin()) + x
    for step, b in next(iter(sent.values()))["bundles"]:
        for u, a in enumerate(n.slots):
            v = sum(m["bundles"][step, b] * through([l for l in n.all if l != j], j, a) for j, m in sent.items())
            row = [(step, x, i) for x in (n.on(atts) if step in ("low", "z") else atts) for i in range(n_) if (i % P["kappa"] if step in ("rho", "t", "fetch") else P["pattern"][i]) == u]
            if b < len(row): out[row[b]] = v
            elif fill and P["few"] and u >= P["few"] and step in ("top", "low", "z"): out[step, atts[b * P["few"] // n_] if step == "top" else n.on(atts)[0], ("fill", b, u)] = v
    return out
def drive(n, run, sent, atts, falls={}, fill=False, lag=None):
    """Rounds until the end. falls maps a round to the holders that fall after it, and lag is a round with the holders whose messages are never sent."""
    O, r, out = tuple(sent), 0, {}
    while True:
        r += 1
        if None in sent.values(): return None
        n.see([sent[j] for j in O])
        for j in falls.get(r, ()): n.fall(j)
        out = decode(n, sent, atts, fill)
        if ("z", n.on(atts)[0], 0) in out: return out
        if lag and lag[0] == r + 1:
            n.see([n.at[j].reply(run=run, values=out) for j in O if j not in lag[1]])
            for j in falls.get(r + 1, ()): n.fall(j)
            return None
        sent = {j: n.at[j].reply(run=run, values=out) for j in O}
        if "check" in sent.values(): sent = {j: n.at[j].verdict(run=run) for j in O}
        if set(sent.values() if "stored" in sent.values() else ()) == {"stored"}: return True
def keygen(n, falls={}, **more):
    n.chains("key")
    return drive(n, H("keygen", more.get("panel")), {j: x.keygen(**more) for j, x in n.at.items()}, ("key",), falls)
def batch(n, rid, count):
    atts = [(rid, i) for i in range(count)]; n.chains(*atts)
    for x in n.at.values(): x.passed(attempts=atts, gates=[(rid, "gate", i) for i in range(count)])
    return atts
def sign(n, atts, message, O=None, S=None, who=None, **more):
    """One run. If who is given, only these holders get the request, and the run ends with Top."""
    O = O or n.all; S = S or O[-n.prof["f"] - 1:]; fields = {k: more.pop(k) for k in ("panel",) if k in more}
    for j in S: n.at[j].approve(message=message)
    got = {j: n.at[j].request(O=O, S=S, message=message, attempts=tuple(atts), gate=(atts[0][0], "gate", atts[0][1]), **fields) for j in who or O}
    if None in got.values(): return None
    n.show(got); run, total = got[S[0]]["run"], {}
    for v in got:
        total[v] = bytes(32)
        for a in S: total[v] = xor(total[v], got[a]["macs"][v]) if a != v else total[v]
    sent = {j: n.at[j].approval(run=run, total=total[j]) for j in got}
    if who:
        if None not in sent.values(): n.see(list(sent.values()))
        return None not in sent.values()
    out = drive(n, run, sent, atts, **more)
    a = n.on(atts)[0]; c = n.at[O[0]].runs[run]["c"][a]
    return out and (n.mode != "real" or all(out["z", a, i] == n.value((a, "y"), i) + c * n.key["s1"][i] for i in range(n_)))

def course(prof, B, last, runs=1, k=1, start=(), key={}, bare=False, marked=0, wide=False, **more):
    """Key generation, a batch and runs. The holders in start are corrupt from the start, and those in last fall at the end."""
    def go(n, mode):
        if not n.start(prof, mode, B, start, bare, wide) or not keygen(n, **key): return None
        atts = batch(n, "rid", runs * k); n.marked = set(atts[:marked]); out = [sign(n, atts[i * k:i * k + k], b"m%d" % i, **more) for i in range(runs)]
        for j in last: n.fall(j)
        n.end()
        return all(out)
    return go
def split(prof, B, start, sides, last=()):
    """Two requests on the same attempts, on two messages. A side is a set S and the holders that get this request."""
    def go(n, mode):
        if not n.start(prof, mode, B, start) or not keygen(n): return None
        atts = batch(n, "rid", 2); out = [sign(n, atts[::1 - 2 * i], b"side %d" % i, S=S, who=who) for i, (S, who) in enumerate(sides)]
        for j in last: n.fall(j)
        n.end()
        return all(out)
    def play(n): x, y, m = pair(n, go); return x and y and same(n, m) and n.fixes() == n_
    return play
def pair(n, go):
    m = World(n.seed, n.drop); a, b = go(n, "real"), go(m, "E" if n.prof["result"] == "erased" else "B"); n.met |= m.met
    return a, b, m
def differs(*a, **k):
    """The real course ends well, and the game of the proof shows another view."""
    def play(n): x, y, m = pair(n, course(*a, **k)); fixed.append(n.fixes()); return bool(x) and not same(n, m)
    return play
fixed = []      # the sums on the key in the real view of each such course
def holds(*a, ends=True, **k):
    def play(n): x, y, m = pair(n, course(*a, **k)); return bool(x) == bool(y) == ends and x is not None and same(n, m) and n.fixes() == n_
    return play
def stalls(*a, **k):
    """No holder refuses the profile, nobody lies, and no release comes."""
    def play(n): return not course(*a, **k)(n, "real") and all(x.prof for x in n.at.values())
    return play
def leaks(*a, **k):
    def play(n): return course(*a, **k)(n, "real") is not None and n.fixes() > n_
    return play
def make(seed, drop): n = World(seed, drop); n.seed = seed; return n

F4, F7 = (4, 1, 2), (7, 2, 3); PACK = ("bundle", "bundle", "all")
one4, one7, two7 = form(*F4, *PACK, few=1), form(*F7, *PACK, few=1), form(*F7, *PACK, few=2)
E4, E7 = form(*F4, "all", "panel", "panel", result="erased"), form(*F7, "all", "panel", "panel", "panel", result="erased")
HONEST = [holds(form(*F4, "bundle", "panel", "panel", "bundle"), (1, 3), (2,), 2, 2), holds(form(*F7, "bundle", "panel", "panel", "bundle"), (1, 4, 7), (2, 3)),
          holds(form(*F4, *PACK, "bundle"), (2, 3), (4,), 2), holds(form(*F7, *PACK, "bundle"), (2, 4, 6), (7,), start=(1,), k=2),
          holds(form(*F7, "panel", "panel", "panel"), (1, 4, 7), (5, 6)), holds(form(*F7, "panel", "panel", "panel", panels=((0, 1, 2), (3, 4, 5, 6))), (2, 5), (1, 3), 2),
          holds(form(*F7, "S", "all", "all"), (3, 7), (5, 6)), holds(form(*F4, "all", "all", "all"), (3,), (1,), 2, 2),
          holds(one4, (1,), (2,), 2, 2), holds(one4, (1,), (2,), 1, 2, marked=1), holds(one7, (4,), (1, 7), 2, 2), holds(two7, (2, 6), (3,), 2, 2, start=(1,)), holds(form(*F7, *PACK, few=2, lift=True), (6, 7), (1, 2)),
          holds(two7, (6, 7), (1,), S=(1, 2, 3), who=(1, 2, 3, 4, 5)), holds(two7, (6, 7), (4, 5), S=(1, 2, 3), who=(1, 2, 3)), holds(one4, (4,), (1,), S=(1, 2), who=(1, 2, 3)),
          split(two7, (3, 6), (1, 2), (((1, 2, 3), (1, 2, 3, 4, 5)), ((1, 2, 7), (1, 2, 6, 7)))), split(one4, (4,), (1,), (((1, 2), (1, 2, 3)), ((1, 4), (1, 4)))),
          split(form(*F7, *PACK), (3, 4, 6), (1, 2), (((1, 2, 3), (1, 2, 3, 4, 5)), ((1, 2, 7), (1, 2, 6, 7)))),
          holds(two7, (6, 7), (), ends=False, lag=(2, (6, 7)), falls={2: (4, 5)}), holds(two7, (6, 7), (), falls={1: (1,), 4: (2,)}),
          holds(form(*F4, "all", "all", "all", T=3), (1, 2), (3,), O=(2, 3, 4)), holds(form(*F7, "all", "all", "all", "bundle", T=5), (1, 2, 3), (5, 6), 2, O=(3, 4, 5, 6, 7)),
          holds(E4, (), (1,), 2, 2), holds(E4, (), (), falls={1: (1,)}), holds(E7, (), (2,), key=dict(falls={2: (1,)})), holds(E7, (), (), 2, falls={2: (1,), 4: (2,)}),
          holds(form(*F7, "all", "panel", "panel", T=5, result="erased"), (), (3, 4), O=(3, 4, 5, 6, 7))]

TABLE = [("panel size", "panels of f: honest runs stop", [stalls(form(*F7, "bundle", "panel", "panel", panels=((0, 1), (2, 3))), (), ()), stalls(form(*F7, *PACK, "panel", panels=((0, 1),)), (), ())]),
         ("senders from the profile", "a request names a panel that misses the carriers", [differs(form(*F4, *PACK, "panel"), (1, 3), (2,), key=dict(panel=(2, 4))), differs(form(*F4, "bundle", "panel", "panel"), (1, 3), (2,), panel=(2, 4))]),
         ("anchors for a packed key", "key generation falls back to panels on a set-up with no anchors", [differs(form(*F4, *PACK, "bundle"), (1, 2), (3,), 0, bare=True), differs(form(*F7, *PACK, "bundle"), (1, 2, 3), (4, 5), 0, bare=True)]),
         ("first slots", "places of Top, Low and Release lie above the first slots", [differs(form(*F4, *PACK, few=1, spread=2), (1,), (2,)), differs(form(*F7, *PACK, few=2, spread=3), (2, 6), (1, 3))]),
         ("key under pads", "rho and t are packed beside masked fill, with fewer than kappa carriers", [differs(form(*F4, *PACK, "bundle", few=1), (1,), (2,)), differs(form(*F7, *PACK, "bundle", few=2), (2, 6), (1, 3))]),
         ("a mask at fill", "the fill is zero", [differs(one4, (1,), (2,)), differs(two7, (2, 6), (1, 3))]),
         ("attempt in the label", "the label of a fill names batch and rank in the request", [differs(one4, (1,), (2,), 2), differs(two7, (2, 6), (1, 3), 2)]),
         ("step in the position", "Top, Low and Release share positions of fill", [differs(one4, (1,), (2,)), differs(two7, (2, 6), (1, 3))]),
         ("bundle in the position", "the bundles of a step share them", [differs(one4, (1,), (2,)), differs(two7, (2, 6), (1, 3))]),
         ("slot in the position", "two slots share them", [differs(one7, (4,), (1, 7))]),
         ("room for bundles", "three attempts overrun the field for the bundle, and the last one goes on", [differs(form(*F4, *PACK, few=1, cap=3), (1,), (2,), 1, 3, marked=2), differs(form(*F7, *PACK, few=1, cap=3), (4,), (1, 7), 1, 3, marked=2)]),
         ("fill apart", "positions of fill count from 0, as those of Fetch do: sums on the key show", [leaks(one4, (), (2,)), leaks(two7, (), (1, 3))]),
         ("no row at fill", "a row at fill: honest runs stop", [stalls(one4, (), ()), stalls(two7, (), ())]),
         ("no row at fill, no reply at fill", "a row and a reply at fill", [differs(one4, (1,), (2,), fill=True), differs(two7, (2, 6), (1, 3), fill=True)]),
         ("erased Top", "erased keys, and Top is packed", [differs(form(*F4, "bundle", "panel", "panel", result="erased"), (), (1,)), differs(form(*F7, "bundle", "panel", "panel", result="erased"), (), (1, 7))]),
         ("erased Low and Release", "erased keys, and Low and Release are packed", [differs(form(*F4, "all", "bundle", "panel", result="erased"), (), (1,)), differs(form(*F7, "all", "bundle", "all", result="erased"), (), (2,))]),
         ("erased key", "erased keys, and rho and t are packed", [differs(form(*F4, "all", "panel", "panel", "bundle", result="erased"), (), (1,)), differs(form(*F7, "all", "panel", "panel", "bundle", result="erased"), (), (3,))])]
IDLE = [("three packed", "the packing of all three", [differs(form(*F4, "panel", "bundle", "all", few=1), (1, 3), (2,)), differs(form(*F7, "bundle", "panel", "all", few=2), (1, 4, 7), (2, 3))]),
        ("no reply at fill", "the ban on a reply at fill, alone", [differs(one4, (1,), (2,), fill=True), leaks(two7, (), (1, 3), fill=True)]),
        ("chains step at bundles", "a step of the chains in a round of bundles", [differs(E4, (), (), falls={2: (1,)}), differs(E7, (), (), falls={2: (1,), 3: (2,)})])]

controls(lambda text, good: check(text.replace("honest runs end well", "courses under all rules, with falls, lags and split requests, in which the views agree and only t shows of the key"), good), TABLE, IDLE, HONEST, make)
check("in the %d real courses above that were compared with a game, with or without their rule, no sum on the key shows but those of t" % len(fixed), max(fixed) == n_)
def sums(drop, *a): n = make(0, drop); course(*a)(n, "real"); return n.fixes()
x = [sums(d, P, (), last) for d in ((), ("fill apart",)) for P, last in ((one4, (2,)), (two7, (1, 3)), (one4, ()))]
check("sums on the 8 values of the key, in one ring, after one run among four, among seven, and among four with no fall: %d, %d and %d under all rules (those of t), %d, %d and %d with positions of fill from 0" % tuple(x), x[:3] == [n_] * 3 and min(x[3:]) > n_)
TWINS = [holds(form(*F4, *PACK, "panel"), (1, 3), (2,)), holds(form(*F4, "bundle", "panel", "panel"), (1, 3), (2,)), holds(form(*F4, *PACK, "bundle"), (1, 2), (3,), 0), holds(form(*F7, *PACK, "bundle"), (1, 2, 3), (4, 5), 0),
         holds(one4, (1,), (2,)), holds(two7, (2, 6), (1, 3)), holds(one4, (1,), (2,), 1, 2, marked=1), holds(one7, (4,), (1, 7), 1, 2, marked=1), holds(E4, (), (1,)), holds(E7, (), (1, 7)), holds(E7, (), (2,)), holds(E7, (), (3,))]
x = [play(make(i, ())) for i, play in enumerate(TWINS)]
check("control: where a rule refuses the move, the nearest course that it admits has the same carriers and falls, and the views agree: %d of %d" % (sum(x), len(x)), all(x))
cap3 = lambda F: form(*F, *PACK, few=1, cap=3)
MORE = [("senders from the profile", holds(form(*F4, *PACK, "panel"), (1, 3, 4), (2,), key=dict(panel=(2, 4)))), ("senders from the profile", holds(form(*F4, "bundle", "panel", "panel"), (1, 3, 4), (2,), panel=(2, 4))),
        ("anchors for a packed key", holds(form(*F4, *PACK, "bundle"), (1, 3), (2,), 0, bare=True)), ("anchors for a packed key", holds(form(*F7, *PACK, "bundle"), (1, 4, 7), (2, 3), 0, bare=True)),
        ("key under pads", holds(form(*F4, *PACK, "bundle", few=1), (1, 3), (2,))), ("key under pads", holds(form(*F7, *PACK, "bundle", few=2), (2, 6, 7), (1, 3)))]
WIDE = [("first slots", holds(form(*F4, *PACK, few=1, spread=2), (1, 3), (2,), wide=True)), ("first slots", holds(form(*F7, *PACK, few=2, spread=3), (2, 6, 7), (1, 3), wide=True)),
        ("slot in the position", holds(one7, (4, 5, 6), (1, 7), wide=True)), ("room for bundles", holds(cap3(F4), (1, 3), (2,), 1, 3, marked=2, wide=True)), ("room for bundles", holds(cap3(F7), (4, 5, 6), (1, 7), 1, 3, marked=2, wide=True))]
WIDE += [(rule, holds(P, B, last, runs, wide=True, fill=", " in rule)) for rule, runs in (("a mask at fill", 1), ("attempt in the label", 2), ("step in the position", 1), ("bundle in the position", 1), ("no row at fill, no reply at fill", 1))
         for P, B, last in ((one4, (1, 3), (2,)), (two7, (2, 6, 7), (1, 3)))]
LATER = [(rule, holds(form(*F, *by, result="erased"), (), last)) for rule, by in (("erased Top", ("bundle", "panel", "panel")), ("erased Low and Release", ("all", "bundle", "panel")), ("erased key", ("all", "panel", "panel", "bundle")))
         for F, last in ((F4, (4,)), (F7, (6, 7)))]
for text, rows in (("without the rules on senders, anchors or a key under pads the views agree again if the carriers meet the new senders, or number kappa in key generation", MORE),
                   ("without the rule on the first slots or a rule on fill they agree again if kappa holders carry in runs too", WIDE),
                   ("with erased keys and a packed place they agree if the holders that fall are not among the first kappa", LATER)):
    x = [play(make(i, rule.split(", "))) for i, (rule, play) in enumerate(rows)]; check("%s: %d of %d" % (text, sum(x), len(x)), all(x))
BAD = (("a carrier falls", differs(one4, (1,), (1,))), ("one carries for two slots", differs(form(*F4, *PACK), (1,), (2,))), ("a panel misses the carriers", differs(form(*F4, "panel", "panel", "panel"), (1,), (2,))),
       ("f + 1 holders fall, and the key shows", leaks(one4, (), (1, 2))))
for text, play in BAD: check("control under all rules, outside the theorem: " + text, play(make(0, ())))
n, m = make(0, ()), make(0, ())
for x, mode in ((n, "E"), (m, "real")):
    x.start(E4, mode); keygen(x); atts = batch(x, "rid", 1); x.erased = list(x.at[1].chains[atts[0]].values()); sign(x, atts, b"m"); x.fall(1); x.end()
agree = same(m, n)
for x in (n, m): x.tell(*x.erased)
check("control under all rules, outside the theorem: with erased keys the views agree after a fall, and differ if the fall also shows the first keys of the chains", agree and not same(m, n))
print(f"{sum(len(x[2]) for x in TABLE)} plays in {len(TABLE)} rows; {sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
