"""The moves on the third test of ML-DSA-44 (proofs/other-sets-yedoma.md, item 7 of section 7 and Table 3), at the standard's own bound on c t0.

Run: python3 sets_yedoma_third_test.py              (about a minute)
     python3 sets_yedoma_third_test.py --search     (about seven minutes on four cores; it finds the numbers of FOUND again)
Holders, the coordinator and the ideal engine are those of sets_yedoma_inputs.py. Nothing is planted. Plays pick attempts and messages by their true values, in place of more runs.
The chance that a challenge fails the test depends on the key, and the two seeds give keys near the median. FOUND holds the first number of each of three searches by _third_test.c, which reads public values and w1 only.
In the first search the number names a message, and the run on it has true replies. This stands for luck over as many runs, since w1 shows only after the message is fixed.
In the others it names a false Top on a fixed message. A lying coordinator sees the true sum before it replies. A cheater of the robust form hears the other terms on open links, and has to end its search before the deadline of round 1.
"""
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from _sets import pack
from _sets_yedoma_plays import *

FOUND, BASE, ROBUST = dict(message=129904051, base=71603627, robust=37967406), 1, 0      # numbers; seeds
done = []
def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)


def start(n, **more):
    """A key, an attempt a whose places all lie 50 steps or more off the values that fail and whose K has a live slot, a message on which a signs, a gate, and an attempt b whose low part passes."""
    w = world(n, **more); room = w.S.BETA + 50
    clear = lambda t: room < w.cell(t.w.x)[1].min() and w.cell(t.w.x)[1].max() < w.P.G - room and abs(t.y).max() < w.S.G1 - room and t.parts["K"].slots.live.any()
    e, a = next((e, a) for _ in range(20) for e in [w.batch(32, gates=1)] for a in e.attempts if clear(w.true[a])); m = w.find(a, ("sign",))
    return w, a, m, e.gates, next(b for b in e.attempts if b != a and not w.stock(b, m).low)
message = lambda i: b"m" + i.to_bytes(8, "little")
def high(v, names): return (v & 3) + 4 * np.array(names)[v >> 2]
def forced(a, i, more=lambda told, r: None):
    """Puts the digits of i in base 44 on the last eight places of the Top of attempt a, under their names in the public table."""
    def move(told, r):
        names = r.w.true[a].names
        if ("top", a, "w") in told: told["top", a, "w"][-8:] = [(d & 3) + 4 * names.index(d >> 2) for k in range(8) for d in [i // 44**k % 44]]
        more(told, r)
    return move
def standard(w, a, m): K = w.K; return w.S.attempt(dict(A=K.A, s1=K.s1, s2=K.s2, t0=K.t0), mu_of(K.pk, m), w.true[a].y)[1]      # FIPS 204 on the nonce of the attempt


TAKEN = set()
def opens(**more):
    def play(n):
        w, a, _, g, _ = start(n); m = message(FOUND["message"]); r = Run(w, [a], g, m, **{k: v(w) for k, v in more.items()}).all()
        if r.out: TAKEN.add((r.signature() is not None, abs(centre(times(r.c(), w.K.t0))).max()))
        return r.out == a and standard(w, a, m) == "ct0" and (r.z == w.true[a].y + centre(times(r.c(), w.K.s1))).all()
    return play
def dropped(n): w, a, m, g, b = start(n); return w, w.true[a].K, Run(w, [a, b], g, m, lie=forced(a, FOUND["base"])).go(1)
def ready(w, K, *whys):
    """Batches that carry K, until the stock pass on the new attempt ends so on some message."""
    for _ in range(200):
        e = w.batch(1, K=[K])
        if not e: raise Refused("batch")
        m = e.attempts and w.find(e.attempts[0], whys, 100 * w.turn, 12)
        if m: return e, m
def shown(n):
    w, K, r = dropped(n); y = w.batch(1, K=[K], spoil=True)[K]; r.end(); e, m = ready(w, K, "sign"); two = Run(w, e.attempts, e.gates, m).all()
    return two.signature() is not None and ((two.z[:len(y)] - y - times(two.c(), w.K.s1)[:len(y)]) % Q == 0).all()
def twice(n):
    w, K, r = dropped(n); one = ready(w, K, "K", "hints", "sign"); r.end(); two = ready(w, K, "K", "hints", "sign")
    rs = [Run(w, e.attempts, e.gates, m).go(6) for e, m in (one, two)]; t = w.true[two[0].attempts[0]].parts["K"]; v, u = (x.shown("shift", None, "K") for x in rs)
    return v is not None and u is not None and ((v - u) % w.p == times(rs[0].c(rs[0].atts[0]) - rs[1].c(rs[1].atts[0]), w.K.s1, w.p).ravel()[t.at][t.slots.place]).all()
NAMES = []
def robust(two):
    def play(n):
        w, a, m, g, b = start(n, **FIRM, flat=True); r = Run(w, [a, b][:1 + two], g, m, cheat=forced(a, FOUND["robust"], marked("w", b))).all(); named = r.audits(); NAMES.append((named, r.late))
        return r.out is None and not named and r.late == set(w.h)
    return play


def chance(t0, bound=95232):
    """The chance over c that c t0 has a coefficient of this size, by a saddle point and a sum over places. A coefficient sums 39 of the 256 values of a polynomial, under random signs."""
    at, out = np.linspace(1e-4, 1.6e-3, 151), 0
    for row in t0:
        e = np.zeros((40, len(at))); e[0] = 1
        for x in row: e[1:] += e[:-1] * np.cosh(at * x)
        K = np.log(e[39] / math.comb(256, 39)); K1 = np.gradient(K, at); i = np.searchsorted(K1, bound); t = at[i]; u, v = math.sqrt(2 * (t * K1[i] - K[i])), t * math.sqrt(np.gradient(K1, at)[i])
        out += 512 * (math.erfc(u / 2**.5) / 2 + math.exp(-u * u / 2) / (2 * math.pi)**.5 * (1 / v - 1 / u)) * math.exp(t * (K1[i] - bound))
    return out
def search(mode, w, a, m, good=lambda i: True, size=2**22):
    K = w.K; w1 = high(w.true[a].w.top, w.true[a].names); head = hashlib.shake_256(K.pk).digest(64) if mode == "m" else mu_of(K.pk, m); data = head + pack(w1, 6) + K.t0.astype("<i4").tobytes()
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(4) as pool:
        subprocess.run(["cc", "-O3", "-march=native", "-o", d + "/find", str(Path(__file__).resolve().parent / "_third_test.c")], check=True)
        part = lambda k: subprocess.run([d + "/find", mode, str(k * size), str((k + 1) * size)], input=data, capture_output=True, check=True).stdout.split()
        for at in itertools.count(0, 4):
            hits = [int(x) for xs in pool.map(part, range(at, at + 4)) for x in xs if good(int(x))]
            if hits: return hits[0]
if "--search" in sys.argv:
    w, a, m, *_ = start(Net(BASE)); few = lambda i: standard(w, a, message(i)) == "ct0" and (lambda x: hints(x.u, x.e0, x.w1, w.P.G).sum() <= w.S.OMEGA)(w.stock(a, message(i)))
    got = dict(base=search("w", w, a, m), message=search("m", w, a, m, few)); w, a, m, *_ = start(Net(ROBUST), **FIRM, flat=True); got["robust"] = search("w", w, a, m)
    check(f"the searches give {got}", got == FOUND); FOUND = got

rng = np.random.default_rng(1); xs = np.array([chance(rng.integers(-4095, 4097, (4, 256))) for _ in range(3000)]); K = world(Net(BASE)).K
print("     log2 of the chance on 3,000 uniform t0: mean %.1f, median %.1f, 5%% and 95%% at %.1f and %.1f, and of the mean of its inverse %.1f" % tuple(np.log2([xs.mean(), *np.quantile(xs, [.5, .05, .95]), (1 / xs).mean()])) + "; on the two keys %.1f and %.1f" % (math.log2(chance(K.t0)), math.log2(chance(world(Net(ROBUST), **FIRM, flat=True).K.t0))))
S = par(44).S; hits = sum(abs(centre(times(S.sample_in_ball(b"%d" % i), K.t0))).max() >= 62000 for i in range(20000))
check(f"at a bound of 62,000 the estimate gives {20000 * chance(K.t0, 62000):.0f} failures in 20,000 challenges, and a count gives {hits}", .8 < hits / (20000 * chance(K.t0, 62000)) < 1.1)
print("     challenges tried: " + ", ".join(f"{k} 2^{math.log2(v + 1):.1f}" for k, v in FOUND.items()))
n = Net(BASE); w, a, m, g, _ = start(n); Run(w, [a], g, m, lie=forced(a, FOUND["base"])).all()
check("under all rules a false Top closes a run of one attempt at the test, and K and the gate are free", {x[2] for x in n.refused} == {"third test"} and w.state(w.true[a].K) == w.state(g[0]) == {"free"})
w, K, r = dropped(Net(BASE)); (a, b), g = r.atts, w.h[2].holds[r.g0][2]
check("under all rules a false Top drops its attempt from a run of two: K stays bound, the gate stays locked, and the other attempt goes on", w.state(K) == {("bound", a)} and w.state(g) == {("locked", r.g0)} and {t[:2] for t in r.sent[2]["places"]} == {("fetch", b)})
DROP, OWN, BOUND = "a drop frees nothing", "own bindings", "K bound"
for seed, rules, text, play in ((BASE, [["own t0"]], "z opens where FIPS 204 refuses at its test on c t0", opens(t0=lambda w: 0 * w.K.t0)), (BASE, [["third test"]], "z opens where FIPS 204 refuses at its test on c t0", opens()),
                                (BASE, [[DROP, OWN], [DROP], [OWN]], "after a false Top, a release on a K that a spoil has shown gives c s1 on K", shown),
                                (BASE, [[DROP, OWN, BOUND], [DROP, OWN], [DROP, BOUND], [OWN, BOUND]], "after a false Top, two Shifts on K differ by coefficients of (c - c')s1", twice),
                                (ROBUST, [["refused in round 1"]], "a false Top ends an attempt that would sign, the honest holders refuse the audit, and nobody is named", robust(False)),
                                (ROBUST, [["third test on facts"]], "honest holders refuse the case, so a false Top and false marks name nobody", robust(True))):
    n = Net(seed); under = safe(play)(n); fewer = [safe(play)(Net(seed, x)) for x in rules[1:]]
    check(f"[{', '.join(rules[0])}] {text}; under all rules it does not (refusals: {', '.join(sorted({x[2] for x in n.refused}))})" + ", nor with any one of these rules kept" * bool(fewer), safe(play)(Net(seed, rules[0])) and not under and not any(fewer))
check("under all rules of the robust form the cheater alone is named, and no holder is late", NAMES[0] == NAMES[2] == ({1}, set()))
print("     the response that opens against the test: " + "; ".join(f"c t0 reaches {x:,}, and OpenSSL {'accepts' if ok else 'refuses'} the signature" for ok, x in TAKEN))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
