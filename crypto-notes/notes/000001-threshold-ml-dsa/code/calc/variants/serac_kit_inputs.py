"""Serac on a kit with no adder and in blocks (Table D of proofs/frazil.md): parties that take messages, at full size, and a play for each rule.

Run:  python3 serac_kit_inputs.py   (under a minute)

The parties are in _serac_kit.py. Set-ups, marks, deposits, pads, tags, wraps, locks and all steps after the message are real. Key generation, batches with their gates and checks, the KEM and
signatures of holders are ideal, and floats stand for exact Gaussians. Honest runs sign in blocks for OpenSSL's verifier. In a play the coordinator lies, beside one corrupt holder of four, with three preparers.
Refused means that a response opens though its coin lies under the level, and the wait for such a coin reads the ideal part. A play on values takes a profile for 17 of 25 beside 8 at one holder, or one among 13 where its line says so, and then computes chances on exact integers
for 1,081,575 pieces, of which the adversary names all but one, as the game of Serac allows.
"""
import random
import sys

from _serac_kit import *

ALL_IN = dict(N=5, M=4, sets=((1, 2, 3, 4), (1, 2, 3, 5)))


def signs(count, plan, par={}, restart=False, bad=None):
    def run(net):
        w = Lead(net, **(par | ({} if bad is None else {"bad": bad})))
        for i in range(count):
            w.approve(b"m%d" % i); w.in_blocks(b"m%d" % i, *plan)
            if restart and i == count // 2: [x.restart() for x in w.J.values()]; w.stock, w.dep = {}, {}
        c = w.count
        print("kind %d, %d of %d sign, %d prepare, f = %d, %d corrupt, k = %d, n = %d, blocks of %d with %d ahead and %d at a time%s: %d of %d verify on %d messages, after %d tops, %d of them on a nonce of a closed attempt, and %d calls of Release, %d pairs among them; %d responses, %d under the level; refusals: %s"
              % (w.p.kind, w.p.T, w.p.N, w.p.M, w.p.f, len(net.bad), w.p.k, w.p.n, *plan, ", a restart" * restart, c["ok"], c["asked"], count, c["att"], c["again"], c["calls"], c["pairs"], c["rel"], c["below"], ", ".join(sorted({r for _, _, r in net.refused})) or "none"), flush=True)
        return c["ok"] == c["asked"] >= count and not c["below"] and not net.refused
    return run


# plays on messages
def opens(w, times=8, shift=lambda kit: {}, fit=below, **more):
    """A response on a kit whose coin lies under the level, or on one that fit picks. The wait for such a kit reads the ideal part."""
    for _, (al,) in zip(range(times), tries(w, count=80)):
        kit = w.get("kit", fit=lambda n: fit(w, al, n), **more); w.round(w.stages([al], 0)[1:]); w.round(w.stages([al], 1, {al: kit}, **shift(kit)))
        z, = w.calls([al])
        if z is not None and w.response(al, z) is not None: return True
DOWN = -12 * 2 ** 16      # twelve cells of 64, on 22 bits
def at_mask(net, par, fit=below, **told): return opens(Lead(net, **par), shift=lambda kit: told, fit=fit)
def fitted_mask(net):
    """First kind, with a helper whose deposit keeps the reply d in the mask. The coordinator tells D + w a d, where w is the weight of the helper and a, b give its point of the blind from the value and the corrupt point, and takes w b d times this point off the opening."""
    w = Lead(net); (a, b), w3 = map(int, weights("P", (0, 2), 3)), int(wt("P", (1, 2, 3), 3))
    for _, (al,) in zip(range(8), tries(w, count=80)):
        kit = w.get("kit", fit=lambda n: below(w, al, n)); d = back(w.J[2].mem[kit]["eo"], 22); w.round(w.stages([al], 0)[1:]); w.round(w.stages([al], 1, {al: kit}, form="adder"))
        w.att[al]["D"] = (w.att[al]["D"] + w3 * a * d) % P; e = w.round([("stage_reply", al, lambda j: w.told(al, 1, j), None), ("release", al, dict(al=al), lambda: w.opened(al))])[1]
        if e is None: continue
        e[0] = (e[0] - mp(w.J[2].mem[kit[0], "pool"]["lam"], w3 * b * d % P)) % P; z, = w.round([("answer", al, dict(al=al, e=e), lambda: w.answered(al, e))])
        if z is not None and w.response(al, z) is not None: return True
def told_reply(net, fit=below): w = Lead(net, **SECOND); seen = {}; batch = w.batch; w.batch = lambda *a, **k: (lambda got: (seen.update(zip(got, w.pub.get("eo", ()))), got)[1])(batch(*a, **k)); return opens(w, shift=lambda kit: dict(eo=(seen[kit] + DOWN) % 2 ** 22), fit=fit)
def false_reply(net, par): return opens(Lead(net, **par), end=dict(lie=DOWN % 2 ** 22))
def two_deposits(net):
    """Two deposits under one pad, on two told replies, give the point of the blind at the helper."""
    w = Lead(net); g, i = w.get("kit"); a, b = ([v["r"] for k, n, v in must(w.J[3].deposit(pool=g, batch=None, eo=e)) if (k, n) == ("kit", i)][0] for e in (1, 2))
    point_ = mp((b - a) % P, pow(wt("P", (1, 2, 3), 3) * (back(2, 22) - back(1, 22)), -1, P)); return same(weigh("P", {2: w.J[2].mem[g, "pool"]["lam"], 3: point_}), item(w, (g, "pool"))["lam"])
def other_pool(net, par, form): w = Lead(net, **par); ask = w.ask; w.ask = lambda kind, *a, **k: ask(kind, *a, **k) | (dict(form=form) if kind == "kit" else {}); return opens(w, 4)
def zero_nonce(net):
    """All places share one magnitude, and the norm of a response names it. The coordinator names it in three releases, one of them on the magnitude 0."""
    w, right = Lead(net, circuit="shared"), []; net.quiet = True
    for zero in (True, False, False):
        x = w.get("non", fit=lambda n: (not item(w, n)["x"].any()) == zero); al, = first(w, nonce=x); w.low(al, wanted(w, True)); z = must(w.release(al))
        right.append((abs(item(w, x)["x"]) == round(max(z.var() / w.p.step ** 2 - w.p.V1 / w.p.step ** 2, 0) ** .5)).all())
    return all(right)
def block(w, n):
    """n attempts inside the window, after their first stage."""
    als = [first(w)[0] for _ in range(n)]; w.round([x for al in als for x in w.stages([al], 0)[1:]]); return als
def one_kit(net, par, apart=False):
    w = Lead(net, **par); als, kit = block(w, 2), w.get("kit"); got = [x for part in ([als[:1], als[1:]] if apart else [als]) for x in w.round(w.stages(part, 1, dict.fromkeys(als, kit)))]
    return all(x is not None for x in got) and (w.att[als[0]]["D"] - w.att[als[1]]["D"] - T_of(w, als[0]) + T_of(w, als[1])) % P == 0
def one_nonce(net, par):
    w = Lead(net, **par); als = first(w, n=2, count=200); w.round([x for al in als for x in w.stages([al], 0)[1:]]); w.round(w.stages(als, 1, {al: wanted(w, True)(al) for al in als}))
    return all(z is not None and w.response(al, z) is not None for al, z in zip(als, w.calls(als)))
def new_message(net, par):
    """A top opens ahead. The coordinator then names, among approved messages, one whose challenge begins with a byte under 8."""
    w = Lead(net, **par); [w.approve(b"m%d" % i) for i in range(400)]; w.approve(b"ahead")
    for _ in range(40):
        al, = w.fresh(1); w.round(w.tops([al], b"ahead")); B = w.att[al]
        if not w.fits(al, -1): continue
        w.round(w.stages([al], 0)[:1]); aim = lambda m: challenge(mu_of(w.key.rho, w.key.t, formatted(b"", m)), B["w1"].reshape(6, 256)); m = next(m for m in (b"m%d" % i for i in range(400)) if aim(m)[0] < 8); ct = aim(m)
        must(w.round(w.tops([al], m))[0] is not None)
        try: w.round(w.stages([al], 0)[:1]); w.low(al); z = w.release(al)
        except Stop: continue
        sig = z is not None and w.signature(al, z)
        if sig: return w.verifies(sig, m) and sig[:48] == ct
def side_by_side(net):
    """Two calls in one message. The keys of the one that passes open the one that is refused."""
    w = Lead(net, **SECOND); a, b = block(w, 2); w.round(w.stages([a, b], 1, {a: wanted(w, True)(a), b: w.get("kit", fit=lambda n: below(w, b, n))})); za, zb = w.calls([a, b]); vw = w.J[1].kepts["release", b]["d"]
    return w.response(a, za) is not None and w.response(b, (zb + lock("lock", vw, 1, *w.att[b]["keys"][1]) - lock("lock", vw, 1, *w.att[a]["keys"][1])) % Q) is not None
def entered(net, sets, cap=8):
    """Attempts beyond the cap of the key, with a restart between batches."""
    w, n = Lead(net, caps=(cap, 10 ** 9)), 0
    for S in sets * 12:
        try: n += len(must(w.attempts([w.get("non", S=S)], S=S)) or [0])
        except Stop: pass
        [x.restart() for x in w.J.values()]; w.stock = {}
    return n > cap
def released(net, at_once, rounds, par=SECOND):
    """Calls of Release beyond the cap of the key, which is eight."""
    w, n = Lead(net, caps=(10 ** 9, 8), **par), 0
    for _ in range(rounds): als = block(w, at_once); w.round(w.stages(als, 1, {al: w.kit_for(al) for al in als})); n += sum(z is not None for z in w.calls(als))
    return n > 8


# plays on values
SEEN, big = {}, lambda x: mpf(x.numerator) / x.denominator
def taken(net, ask=None, N=25, **par):
    J = [Kept(net, j, False) for j in range(1, N + 1)]; p = KitProf(net, holders=tuple(x.key for x in J), **(dict(f=8, M=25, T=17, kind=2, n=29) | par)); must(J[0].take_profile(p)); return p, must(J[0].kit_form(prof=p.hash, form=ask))[1]
def chance(net, p, n, theta, gap, err, rnd):
    """The chance of a pass at this score, for a D at this gap under the edge of its cell and named pieces whose errors sum to err steps. Gives it with theta and Lambda + omega - theta, as shares of the circle."""
    T, j, m, full, fair = int(-theta / p.L * P), rnd.randrange(64), p.n0 - 1, 2 ** n, on(net, "upsilon"); D = ((j * P >> 6) - (p.lev(p.level) * P >> 41) - int(gap * P / 64) - 2) % P; b = int(abs(err) / m * P)
    x, y = ((P - b) * pow(full, -1, P) % P, (P - 1) * fair) if err > 0 else (b * pow(full, -1, P) % P, 0); e = rnd.randrange(full); known = m * ((full * x + y) // P) + e; h = (D - T - m * x - back(e, n)) % P
    up, lo, E = Fraction(full * h % P, P) * fair, int(np.nonzero(p.cells(D) & ~np.roll(p.cells(D), 1))[0][0]) * (full >> 6), p.E(n)
    def at(base): a = (lo - base) % full; z = a + 33 * (full >> 6); return E.tail(a) - E.tail(z) + (1 - E.tail(z - full) if z > full else 0)
    rho = known + full * h // P
    return (1 - up) * at(rho) + up * at(rho + 1), -Fraction(T, P), (Fraction(lo - known, full) + Fraction(m * x + back(e, n) - D + T, P)) % 1
def slope(net, name, edge=None, **par):
    """The pass rate must grow with the score as exp(theta). With edge the named errors put the jump of the coin at theta = 0, as far as they reach. True if the slope is off by a tenth."""
    p, n = taken(net, **par); B, worst, most = 843 / (3 * p.step), 0, 1
    for t in range(20):
        gap = random.Random(t).random(); err = (p.lev(p.level) / 2 ** 41 + gap / 64 - edge) * 2 ** n if edge else 1; err = max(min(err, p.n0 - 2), 2 - p.n0)
        (a, u, _), (b, v, _) = (chance(net, p, n, s * B, gap, err, random.Random(t)) for s in (1, -1)); worst, most = max(worst, abs(log(a / b) / ((u - v) * p.L) - 1)), max(most, a / b, b / a)
    SEEN[name, ", ".join(sorted(net.drop)) or "all rules"] = "rates at B and -B apart by %.3f, slope off by %.2f" % (most, worst); return worst > 0.1
def exact(net, name, top=False, **par):
    """The largest gap between the logarithm of the pass rate and its aim, on named errors of both signs up to their largest sum. True if it passes 2^-35.
    Scores lie within 6B, or with top at the upper end of Lemma 3 (b)."""
    p, n = taken(net, **par); B, worst = 843 / (3 * p.step), 0
    for t in range(60):
        rnd = random.Random(t); a, _, tau = chance(net, p, n, p.Lam - 2.0 ** -16 if top else rnd.uniform(-6, 6) * B, rnd.random(), rnd.uniform(-1, 1) * (p.n0 - 2), rnd)
        worst = max(worst, abs(SC["S"]["mp"].log(big(a)) + big(tau - (2 * tau > 1)) * circle(p.k)))
    SEEN[name, ", ".join(sorted(net.drop)) or "all rules"] = "2^%.1f" % float(SC["S"]["mp"].log(worst, 2)); return worst > 2.0 ** -35
LOW_, HIGH, SMALL_ = 0.5, 0.5 - 33 / 64, dict(N=13, M=13, T=9, f=4, n=22)


TABLE = [("form of a pool", "D1: a request picks this kit on 22 bits under a key on adders (on values): named pieces set the pass rates at B and -B far apart", [play(slope, "form", HIGH, ask=("none", 22), form="adder", n=41)]),
         ("form at Mask", "D1: Mask names the form with an adder, in the second kind, in the first with no helper, and with D fitted to the deposit of a helper: refused", [play(at_mask, SECOND, form="adder"), play(at_mask, dict(T=3), form="adder"), play(fitted_mask)]),
         ("room", "D1: 22 bits among 25 (on values): the same", [play(slope, "room", LOW_, n=22)]),
         ("room, margin", "D1, D2: the same with no margin", [play(slope, "room and margin", HIGH, n=22)]),
         ("margin", "D2: no margin on 29 bits among 25 (on values): at the upper end of Lemma 3 (b) the pass rate misses its aim by more than 2^-35", [play(exact, "margin, upper end", True)]),
         ("coin for L", "D3: a coin for k = 320 under k = 480 (on values): the slope of the pass rate is off by a half", [play(slope, "coin", coin_k=320)]),
         ("clearing", "D3: a top bit that clears nothing (on values): the slope is off", [play(slope, "clearing", clears=False)]),
         ("coin lengths", "D3: twenty compared bits fewer (on values): the pass rate misses its aim by more than 2^-35", [play(exact, "lengths", less=20)]),
         ("coin masses", "D3: the masses of the lowest five digits of the coin on 41 bits (on values): the same", [play(exact, "masses", flat=True)]),
         ("own bits", "D3: one magnitude for all places of a nonce: the norm names it in three releases, one on a zero nonce", [play(zero_nonce)]),
         ("upsilon", "D4: pieces rounded down, on 22 bits among 13 (on values): the pass rate misses its aim by more than 2^-35", [play(exact, "upsilon", **SMALL_)]),
         ("row for the reply", "D5: a false reply with no row: refused", [play(false_reply, {}), play(false_reply, SECOND)]),
         ("reply in the mask", "D6: the mask with no reply: refused", [play(at_mask, {}), play(at_mask, SECOND)]),
         ("own view", "D6: the reply from the request: refused; the blind lambda, from two deposits", [play(told_reply), play(two_deposits)]),
         ("in order", "D7: all tests before all marks: a difference of two T on one kit", [play(one_kit, {}), play(one_kit, SECOND)]),
         ("in order", "D7: the same, second kind under (V5): two releases on one nonce", [play(one_nonce, SECOND)]),
         ("keeps its message", "D8: a new message after the top: a signature on a picked challenge", [play(new_message, {}), play(new_message, SECOND)]),
         ("kit free", "D9: one kit for two attempts of a block, in two messages: a difference of two T", [play(one_kit, {}, True), play(one_kit, SECOND, True)]),
         ("view in Release", "D9: two calls side by side on one label: refused", [play(side_by_side)]),
         ("count of attempts", "D10: attempts beyond a small cap, over restarts", [play(entered, ((1, 2),))]),
         ("share of the count", "D10: each caller stops at the whole cap: the same, on two signer sets", [play(entered, ((1, 2), (2, 3)))]),
         ("count of releases", "D10: calls of Release beyond a small cap", [play(released, 1, 9), play(released, 1, 9, {})]),
         ("each call counts", "D10: the calls of one message count once: the same", [play(released, 5, 2), play(released, 5, 2, {})])]
IDLE = [("margin", "D2: the margin on 29 bits among 25, at scores within 6B (on values)", [play(slope, "margin, low edge", LOW_), play(slope, "margin, high edge", HIGH), play(exact, "margin")]),
        ("range of n", "D1: the range of n, at 21 bits among 13 (on values)", [play(exact, "21 bits", **(SMALL_ | dict(n=21))), play(slope, "21 bits, slope", HIGH, **(SMALL_ | dict(n=21)))]),
        ("form of a pool", "D1: the form of a pool among four, each way", [play(other_pool, SECOND, ("adder", 41)), play(other_pool, SECOND | dict(form="adder", n=41), ("none", 22))]),
        ("in order", "D7: the order of two calls on one nonce in the first kind, where each closes the other before Answer", [play(one_nonce, {})])]
good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    six = TWO | dict(S=(1, 2, 3))
    sound = lambda k, n, **par: lambda net: not (exact(net, "k = %d, n = %d" % (k, n), k=k, n=n, **par) or slope(net, "k = %d, n = %d, slope" % (k, n), HIGH, k=k, n=n, **par) or slope(net, "k = %d, n = %d, slope at the low edge" % (k, n), LOW_, k=k, n=n, **par))
    controls(check, TABLE, IDLE, [signs(8, (4, 2, 2), bad=()), signs(8, (5, 0, 2), MAIN | dict(k=320, n=29), restart=True), signs(8, (4, 2, 2), SECOND | ALL_IN, restart=True), signs(6, (6, 3, 1), six | dict(k=384, n=41)),
                                  signs(6, (4, 1, 2), six | MAIN | dict(N=5, T=5, kind=2, S=(1, 2, 3, 4, 5), n=24)), sound(480, 29), sound(320, 29), sound(384, 41), sound(480, 22, N=13, M=13, T=9, f=4)], KitNet)
    copies = [bool(p(KitNet(i, ()))) for i, p in enumerate((play(at_mask, SECOND, passes, form="adder"), play(at_mask, dict(T=3), passes, form="adder"), play(told_reply, passes)))]
    check("under all rules, false copies of the form and of the reply at Mask leave a release open on a kit that the test passes: %d of %d" % (sum(copies), len(copies)), all(copies))
    print("on values, the largest gap to the aim, or the largest ratio of pass rates and error of the slope:\n" + "\n".join("   %s (%s): %s" % (*k, v) for k, v in SEEN.items()))
    print("%d plays in %d rows that work, on %d rules, and %d idle rows with %d plays" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(IDLE), sum(len(r[2]) for r in IDLE)))
    sys.exit(0 if all(good) else 1)
