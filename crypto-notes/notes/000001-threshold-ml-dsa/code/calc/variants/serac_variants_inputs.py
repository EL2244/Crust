"""Serac's variants on seeds (proofs/serac-variants-joined.md): parties that take messages, at full size, and plays for the rows of Tables A to C.

Run:  python3 serac_variants_inputs.py   (about two minutes)

The parties are in _serac_seeds_keys.py, _serac_seeds_batch.py and _serac_seeds_sign.py. Runs for pair keys, set-ups of seeds, deals, reports, salts, states, deposits, tags and both forms
of Release are real, on the ideal KEM and signatures of _inputs_kit.py. Batches and key generation are one ideal part. It hands the adversary all values of a run on seeds that it knows, the key of a spoiled key generation, and a block whose dealers all cheat.
It does not compare the requests of parties that join one name. One flag stands for all tests on one field of a profile, set-up, request or item, the like tests of the base among them:
B3 and C2 also stand for the rule of (S1) that no request names a set-up or run that is not admitted, and C3 and C14 for the order of (I4) at their steps. The key means s1, which gives s2 from t, and s2 means its 768 values in the first stage.
Honest runs sign for OpenSSL's verifier. In a play the coordinator lies, mostly beside one corrupt holder of four, with three
preparers, or two of six, with five. Outside is a response though the low part lies outside the window, and refused is a response that the test refuses.
The end of a line says if the holders take a second list (for a run) or a second f, which rows A1, A2 and A7 bar, or a second profile with another k, b or turn of openers, which they admit,
and if a dealer belongs to the adversary or works on another list or f. The honest coordinator reads the states of items at one signer.
In TABLE a move does harm once its rule is dropped. In ALONG the honest holders then go along, and we found nothing that the move gains here. In IDLE it still fails, and the row names what stops it.
"""
import re
import sys

from _serac_seeds_plays_c import *


def signs(count, par={}, dealt=False, restart=False, bad=None):
    def run(net):
        w = World(net, start=not dealt, **(par | ({} if bad is None else {"bad": bad}))); one = "1" in w.p.V
        if dealt: d = Dealer(net, w.p); w.su = None if one else w.dealt_setup(d, w.p.A, use=w.p.hash); w.dealt(d, w.su); w.run = w.pairs()
        ok = w.publish((d.vk, *[None if one else d.vk] * 2) if dealt else OWN); sus = [w.setup(x, use=w.kid) for x in w.p.sets] if one else [w.su]
        for i in range(count):
            w.su = sus[i % len(sus)]; w.approve(b"m%d" % i); w.sign(b"m%d" % i, alone="4" in w.p.V)
            if restart and i == count // 2: [x.restart() for x in w.J.values()]; w.stock, w.dep = {}, {}
            if restart and i == 1: r = w.ask("att", plan=[[w.get("non")] + [None] * len(w.p.blocks)]); rid = w.joined(r); net.eng.run(rid, fail=True); [w.J[j].verdict(rid=rid) for j in r["prep"]]
            if restart and i == 2: als = w.attempts([w.get("non")] * 3, end=dict(void=(0,))); ok &= [al for al in w.J[1].att if al[0] == w.pub["g"]] == als and len(als) == 2; w.end(*als)      # a void attempt leaves the others ready
        print("kind %d, %d of %d sign, %d prepare, f = %d, %d corrupt, variants %s, %d set-up(s)%s%s: %d of %d verify, after %d attempts and %d releases; refusals: %s" % (w.p.kind, w.p.T, w.p.N, w.p.M, w.p.f, len(net.bad), w.p.V or "none", len(sus),
              ", dealt" * dealt, ", a failed batch, a void and a restart" * restart, w.count["ok"], w.count["asked"], w.count["att"], w.count["rel"], ", ".join(sorted({r for _, _, r in net.refused})) or "none"), flush=True)
        return ok and w.count["ok"] == w.count["asked"] == count and {r for _, _, r in net.refused} <= {"admitted challenge", "window", "own pass"}
    return run


good, TABLE, ALONG, IDLE = [], A + B + C, B_ALONG + C_ALONG, [x for x in A_IDLE + B_IDLE + C_IDLE if x[3]]
TESTED = ", ".join(x[0] for x in A_IDLE + B_IDLE + C_IDLE if not x[2])      # rules with no play
NO_PLAY = ("A1 (one list), A2 (but for the first slot), A3 (scale, code, ranges, chains, degrees, schedules, layouts, folds, size of a pool), A4, A5 (adder, lengths), A6 (anchors, other panels, openers), A9, A13 and B2 (points, M and family in the terms, own number), "
           "A15 (links, erasure), A18 (preparers, program), A21 (key test, erasure), A22 (no holder), A23 (own number), A24 (the link), A25 (an erased share), A26 (with its set-up), A27 (fresh links), A28, A29 (salts, work, pools, attempts), A30, B1, B5 (a number outside the set-up, a list without the holder), "
           "B6 (admitted sets but for the size), B7 (turn, numbers of a dealer), B13 (places, slots, addresses), B14, B15 (own voids, squares, the engine), B16 (one deposit), B18 (keys), B19 (a spent block or kit), "
           "C2 (kid, S, items, openers, places, ranges, A, t, points, weights), ranges in C5, C7 and C14, the leave in C11, C12 (blinds), C13 (pool, panel, blinds, screens, pads), C15, C16")
SEEN, world, profile, dealer = set(), World.__init__, World.profile, Dealer.__init__      # what the plays of a row take beside one profile and honest dealers on it
other = lambda net, p: "list" if p.list != net.one.list else "f" if p.f != net.one.f else "profile" * (p.hash != net.one.hash)
def noted_world(w, net, *a, **k): "parties" in k or net.__dict__.pop("one", None); world(w, net, *a, **k)      # a play that starts again draws a new list
def noted_profile(w, **more): p = profile(w, **more); w.net.__dict__.setdefault("one", p); SEEN.update(["a second " + other(w.net, p)] * bool(other(w.net, p))); return p
def noted_dealer(s, net, p, corrupt=False): dealer(s, net, p, corrupt); SEEN.update(["a dealer of the adversary"] if corrupt else ["an honest dealer on another " + other(net, p)] * bool(other(net, p)))
World.__init__, World.profile, Dealer.__init__ = noted_world, noted_profile, noted_dealer
def check(text, ok):
    m = re.search(r": (\d+) of (\d+), and", text); ok = ok and (not m or m[1] == m[2])      # each play of a row must work
    print("%s  %s%s" % ("ok  " if ok else "FAIL", text.replace("no play found without ~: 0 of 0", "tested in the code, with no play: " + TESTED), "; with " + " and ".join(sorted(SEEN)) if m and SEEN else ""), flush=True); good.append(ok); SEEN.clear()
def named_run(drop): n = Net(0, drop); n.run_in_name = True; return n
def stopped(rules, text, plays, by):
    """Each play works once the rules that stop it are dropped too, and fails if only these are dropped. Where no rule is named, it ends with no refusal but the named ones."""
    if isinstance(by, str): return all(p(Net(i, (rules + ", " + by).split(", "))) and not p(Net(i, by.split(", "))) for i, p in enumerate(plays))
    return all(not p(n) and {r for _, _, r in n.refused} <= {"admitted challenge", *by} for i, p in enumerate(plays) for n in [Net(i, rules.split(", "))])
def spare(rules, text, plays, by):
    """The named rules that stop no play of an idle row."""
    d = by.split(", ") if isinstance(by, str) else []
    return [x for x in d if len(d) > 1 and all(p(Net(i, {*rules.split(", "), *d} - {x})) for i, p in enumerate(plays))]
joint = lambda rules, text, plays: not any(p(Net(i, set(d) - {x})) for d in [rules.split(", ")] if len(d) > 1 for x in d for i, p in enumerate(plays))
if __name__ == "__main__":
    six = TWO | dict(S=(1, 2, 3))
    controls(check, TABLE + [(r, t + ", with no gain found", p) for r, t, p in ALONG], [(r, "%s (stopped by %s)" % (t, by if isinstance(by, str) else by[0]), p) for r, t, p, by in IDLE] + [(TESTED, "~", [])], [signs(12, bad=()), signs(12, dealt=True, restart=True), signs(12, SECOND | dict(N=5, M=4, sets=((1, 2, 3, 4), (1, 2, 3, 5))), restart=True), signs(8, six, restart=True),
                                  signs(8, six | dict(N=7, M=6, T=5, kind=2, V="1245", S=(1, 2, 3, 4, 5), sets=((1, 2, 3, 4, 5, 6), (1, 2, 3, 4, 5, 7))), dealt=True), signs(8, MAIN, dealt=True), signs(8, dict(V="35", sets=None), bad=())])
    names, count = lambda rows: "".join(" [%s]" % r[0] for r in rows), lambda rows: sum(len(r[2]) for r in rows); off = [r for r in IDLE if not stopped(*r)]; loose = [r for r in TABLE + ALONG if not joint(*r)]
    check("each idle play is stopped by what its row names: other rules in %d rows%s" % (sum(isinstance(r[3], str) for r in IDLE), names(off)), not off)
    more = ["%s: %s" % (r[0], x) for r in IDLE for x in spare(*r)]; check("each rule that an idle row names stops one of its plays" + "".join(" [%s]" % x for x in more), not more)
    check("each play of a joint row fails while one of its rules is kept" + names(loose), not loose)
    check("with no e in the view, other values of e give a response on a kit that passes", JUDGE(Net(0, ["e in the view"])))
    check("on a name that hashes the run, old salts give no key with the three rules of their row dropped", not play(old_salt)(named_run(["setup salt", "replaces nothing", "admitted with its run"])))
    check("in attempts under all rules the judge of false lifts finds none", not any(false_lift(w, al) for w in [World(Net(0))] for _, (al,) in zip(range(8), tries(w))))
    check("under all rules, false copies of terms, M', mu, c and set-up in the requests leave a true release open", play(copies)(Net(0)))
    print("%d plays in %d rows that work, on %d rules; %d rows with %d plays where the holders go along and no gain was found; %d idle rows with %d plays" % (count(TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(ALONG), count(ALONG), len(IDLE), count(IDLE)))
    print("rows with no play: " + NO_PLAY)
    sys.exit(0 if all(good) else 1)
