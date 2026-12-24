#!/usr/bin/env python3
"""The budget of Nilas and Flurry under copies: the tables of proofs/resets-short-keys.md, a model of Flurry's ledgers, and two runs of least squares.
Run: python3 resets-short-keys-budget.py [numbers] [ledgers] [squares]      (it reads the rows of the references in specs/reference; about four minutes)
Nothing here runs the protocol. The model of ledgers keeps one root of unity and no messages, with B = 20,000 and charges drawn from an exponential law of mean 49, cut at the peak.
Its scheduler keeps the premises of Theorems 5 and 6, or all but one, and can resume a snapshot of each first state at any time. Least squares works on one polynomial with true challenges and Gaussian nonces.
That a session shows c s2 under the second part of a nonce is tested on the reference code in resets-short-keys-branches.py."""
import importlib, random, sys
from math import exp, log, log1p, pi, sqrt
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
R, F = importlib.import_module("nilas"), importlib.import_module("flurry")
good = []
def verdict(ok): good.append(ok); return "ok" if ok else "FAIL"

# ---- numbers ----
width = lambda u: 12.8 * sqrt(sum(x * x for x in u))
def post(s, y, B): return 1 / sqrt(1 / width(s) ** 2 + B / (width(y) ** 2 - 4))
def ripple(a, step): return 2 * sum(exp(-2 * (pi * a * p / step) ** 2) for p in range(1, 40))
def k9(a1, a2): return sum(n * (log1p(ripple(a, 9)) - log1p(-ripple(a, 1))) for n, a in ((1280, a1), (1536, a2))) / log(2)
SIZES = ((2, 3), (3, 5), (7, 10), (17, 25), (67, 100))
def numbers():
    nilas = lambda T: next(r for r in R.ROWS if T <= r.Tmax)
    print("Table 2. Nilas under the budget E B: posterior width of the second part; log2 K9")
    for T in (3, 17, 67, 128):
        r = nilas(T); print("  T = %d: %s" % (T, " | ".join("%.2f; %.3f" % (a := post(r.us2, r.uy2, E * r.B), k9(post(R.US1, r.uy1, E * r.B), a)) for E in (1, 2, 3, 4))))
    print("Nilas with handles and tags: bytes added in a session, up; down, and their share of the bytes in Table 3 of specs/nilas.md")
    for T, up, down in ((2, 4720, 1985), (3, 4720, 2097), (7, 5104, 2929), (17, 5104, 4049), (67, 5136, 9841)):
        print("  T = %d: %d; %d | %.0f%%; %.0f%%" % (T, 32 * T, 32 * (T + 1), 3200 * T / up, 3200 * (T + 1) / down))
    print("The tail bound on E L challenges over E B, for a chance of 2^-128, at E = 2; 4")
    for T in (3, 17, 67, 128):
        r = nilas(T); bound = lambda n: min((log(128) + 128 * log(2) - n * log(1 - 49 * t)) / t for t in np.linspace(1e-5, 0.0203, 20000))
        print("  T = %d: %s" % (T, "; ".join("%.2f" % (bound(E * r.L) / (E * r.B)) for E in (2, 4))))
    print("Table 5 and Theorem 6. Flurry with nobody corrupt: phi; width and log2 K9 at B; at phi B; log2 K9 at nu_D B")
    for T, n in SIZES:
        r, nu = F.row_of(range(n)), n - T + 1; at = lambda x: (post(F.US1, r.uy1, x * r.B), post(F.US2, r.uy2, x * r.B))
        print("  %d of %d: %.2f; %.2f, %.1f; %.2f, %.0f; %.0f" % (T, n, n / nu, at(1)[1], k9(*at(1)), at(n / nu)[1], k9(*at(n / nu)), k9(*at(nu))))
    print("Table 6. A: left after one restart; all in turn; all at once | B, beta = T - 2: h; gone | beta = T - 1: h; gone | h = T - 1 at b = T - 2: r; gone")
    for T, n in SIZES:
        nu, h = n - T + 1, lambda beta: (n - 1 + beta) // 2 + 1
        print("  %d of %d: %.2f; %.2f; %.2f | %d; %d | %d; %d | %d; %d" % (T, n, nu / (nu + 1), (nu / (nu + 1)) ** n, nu / n, h(T - 2), n - 1 - h(T - 2), h(T - 1), n - 1 - h(T - 1), (n - 1 - (T - 2)) // (T - 1 - (T - 2)), n - 1 - (T - 1)))

# ---- the ledgers at one root, under copies ----
moved = [0]
class Version:  # one version of a key state; base is the number of steps of its trunk at the time of the copy
    def __init__(s, party, led, acct, trunk): s.party, s.led, s.acct, s.trunk, s.given, s.base = party, led, acct, trunk, 0, 0
def run(n, t, f, rule, rng, greedy, drop=None, steps=20000):
    """Parties 0 to f - 1 are corrupt and sign in each session. Gives the leak over B in the plain form (weight 1 / k') and in the gated form (weight 1 / k)."""
    B, peak, unit = 20000, 640, 1 << 20
    H, nu_d = list(range(f, n)), n - t + 1
    procs = [Version(i, B * unit // nu_d, i, True) for i in H]; mark, acts, accts = {}, {}, n  # acts counts the steps on each trunk
    plain, gated, least = 0.0, 0.0, peak * unit // nu_d ** 2
    rate = 0 if greedy else rng.choice((0, 0.01, 0.1))  # how often a state on a trunk gives when it is picked, since true gifts burn budget
    def fork(p):
        q = Version(p.party, p.led, p.acct, False); q.given, q.base = p.given, acts.get(p.acct, 0) if p.trunk else p.base
        procs.append(q); return q
    def act(p):
        if p.trunk: acts[p.acct] = acts.get(p.acct, 0) + 1
    snaps = {p.party: fork(p) for p in list(procs)}; del procs[len(H):]  # a snapshot of each first state, which only its resumptions use
    for _ in range(steps):
        move = 1.0 if greedy else rng.random()
        if move < 0.03:  # a copy
            fork(rng.choice(procs if rng.random() < 0.5 else list(snaps.values())))
            if len(procs) > 3 * n: procs.remove(min(procs, key=lambda q: (q.trunk and q.led >= least, q.led)))
            continue
        if move < 0.06:  # Enter, gifts and Take
            i = rng.choice(H); accts += 1; own, others, bad, own_sound = 0, [1 << 55] * f, f, True
            for j in rng.sample(H, len(H)):
                mine = [q for q in procs if q.party == j]
                p = rng.choice(mine) if mine and rng.random() < 0.5 else Version(j, snaps[j].led, j, False); amt = p.led * rng.randrange(1, 5) // 4 if p.trunk else p.led
                if p.trunk and rng.random() >= rate: continue
                if rule == "B2" or rule == "B1" and j == i:
                    if amt == 0 or mark.get(p.acct, 0) > p.given and drop != "the marks": continue
                    if not p.trunk and drop != "the marks":
                        tr = [q for q in procs if q.acct == p.acct and q.trunk]
                        if not tr or p.base != acts.get(p.acct, 0) and drop != "the place of the trunk": continue  # else paid steps would fall off the trunk
                        tr[0].trunk, tr[0].base, p.trunk = False, p.base, True  # the trunk now runs through this gift
                        if p not in procs: procs.append(p)
                        moved[0] += 1
                    p.given += amt; mark[p.acct] = p.given
                elif not p.trunk and (j != i or rule == "A"):
                    if bad >= t - 1 and drop != "(T1)": continue
                    bad += 1
                elif not p.trunk: own_sound = drop == "(T2)"
                p.led -= amt; act(p)
                if j == i and rule != "A": own = amt
                else: others.append(amt)
            procs.append(Version(i, own + sum(sorted(others)[:max(0, len(others) - t + 1)]), accts, own_sound))
            if len(procs) > 3 * n: procs.remove(min(procs, key=lambda q: (q.trunk and q.led >= least, q.led)))
            continue
        size = n if greedy else rng.randint(t, n); nu, k = size - t + 1, size - f  # a session
        res, c, top = -(-peak * unit // nu ** 2), min(peak, int(rng.expovariate(1 / 49)) + 1), {}
        for q in procs:
            if q.led >= res and q.led > getattr(top.get((q.party, q.trunk)), "led", -1): top[q.party, q.trunk] = q
        best = lambda j, tr: top.get((j, tr))
        signers = sorted(rng.sample(H, k), key=lambda j: -(best(j, True).led if best(j, True) else -1))
        need = nu - (drop == "one sound signer")
        picks = [best(j, True) for j in signers[:need]] + [Version(j, snaps[j].led, j, False) if greedy or rng.random() < 0.9 else best(j, False) or best(j, True) for j in signers[need:]]
        if None in picks:
            if greedy: break
            continue
        for q in picks: q.led -= -(-c * unit // nu ** 2); act(q)
        plain += c / max(1, sum(q.trunk for q in picks)); gated += c / k
    return plain / B, gated / B
def worst(rule, drop, rng):
    """The largest leaks over phi B and over B in random schedules at four sizes, for f = 0, T - 2 and T - 1."""
    got = [[(a * (n - t + 1) / (n - f), g) for t, n in SIZES[:4] for f in [(0, t - 2, t - 1)[k]] for _ in range(4) for a, g in [run(n, t, f, rule, rng, False, drop)]] for k in range(3)]
    return [max(a for a, _ in x) for x in got], [max(g for _, g in x) for x in got]
def ledgers():
    show = lambda xs: "; ".join("%.2f" % x for x in xs)
    print("Random schedules: the largest plain leak over phi B and gated leak over B, each at f = 0; T - 2; T - 1")
    for rule in ("printed", "A", "B1", "B2"):
        moved[0] = 0; a, g = worst(rule, None, random.Random(1))
        print("  under all premises, rule %s: %s | %s | gifts of copies that counted %d: %s" % (rule, show(a), show(g), moved[0], verdict(max(a + g) <= 1 and min(a) > 0.9)), flush=True)
    for rule, drop in (("A", "(T1)"), ("printed", "(T2)"), ("B1", "the marks"), ("B2", "the marks"), ("B1", "the place of the trunk"), ("printed", "one sound signer")):
        a, g = worst(rule, drop, random.Random(3))
        print("  without %s, rule %s: %s | %s: %s" % (drop, rule, show(a), show(g), verdict(min(a) > 1 and max(g) > 1)), flush=True)
    for t, n in SIZES[:4]:
        a, g = run(n, t, 0, "printed", random.Random(2), True, steps=40000)
        print("all makers sign, T - 1 of them from snapshots, %d of %d, nobody corrupt: plain leak over B %.3f (phi %.3f), gated %.3f: %s" % (t, n, a, n / (n - t + 1), g, verdict(0.98 < a * (n - t + 1) / n <= 1 and 0.98 < g <= 1)))
    a, g = run(5, 3, 0, "printed", random.Random(2), True, "one sound signer", steps=40000)
    print("the same at 3 of 5 with T of them from snapshots: plain leak over B %.2f (phi 1.67), gated %.2f: %s" % (a, g, verdict(a > 5 / 3 and g > 1)))

# ---- least squares on one polynomial ----
TW = np.exp(1j * np.pi * np.arange(256) / 256); ev = lambda v: np.fft.fft(v * TW); back = lambda V: (np.fft.ifft(V) / TW).real
def challenges(rng, n):
    c = np.zeros((n, 256)); pos = np.argsort(rng.random((n, 256)), 1)[:, :49]
    np.put_along_axis(c, pos, rng.choice([-1., 1.], (n, 49)), 1); return ev(c)
def reused(seed, new, trials=40):
    """3 of 5, nobody corrupt, all five sign 3,000 times. Two of them reuse one nonce each under random rotations, or draw new ones. The error variance of least squares, in units of sigma^2 / sum |c|^2."""
    rng, sig, n, out = np.random.default_rng(seed), 100., 3000, []
    for _ in range(trials):
        s = rng.normal(0, 40, 256); C = challenges(rng, n); noise = ev(rng.normal(0, sig * sqrt(5 if new else 3), (n, 256)))
        cols = [C] + ([] if new else [np.exp(1j * np.pi * np.outer(rng.integers(0, 512, n), 1 - 2 * np.arange(256)) / 256) for _ in range(2)])
        Z = C * ev(s) + noise + sum(m * ev(rng.normal(0, sig, 256)) for m in cols[1:])
        A = np.stack(cols, 2).transpose(1, 0, 2); est = np.linalg.solve(A.conj().transpose(0, 2, 1) @ A, A.conj().transpose(0, 2, 1) @ Z.T[:, :, None])[:, 0, 0]
        out.append(np.mean((back(est) - s) ** 2) * 49 * n / sig ** 2)
    return np.mean(out), np.std(out) / sqrt(trials)
ROW = F.row_of(range(5))
PRIOR, STEP = sqrt(3) * width(F.US2), R.Q / 2 ** ROW.bw; NOISE = sqrt(width(ROW.uy2) ** 2 + STEP ** 2 / 12)
def rule(sessions, d): return 1 / sqrt(1 / PRIOR ** 2 + 49 * sessions / (NOISE / d) ** 2)  # the error that the widths predict
def recover(seed, count, d=8):
    """3 of 5 with two corrupt. The secret is one polynomial of the three honest pieces of s2, and the noise is the second part of one nonce and the rounding of Enc.
    The noise is divided by d and B by d^2, and peak and reserve stay. Each ledger of B / 3 is spent beside the two corrupt parties.
    Gives sessions, the share of the ledgers that the challenges used, right coefficients and the error."""
    rng, B = np.random.default_rng(seed), ROW.B / d ** 2
    s = sum(np.rint(rng.normal(0, width(F.US2), 256)) for _ in range(3)); S, num, den, sessions = ev(s), 0, 0, 0
    for _ in range(count):
        C = challenges(rng, 6400 // d ** 2); e = np.abs(C) ** 2; C, e = C[e.max(1) <= 640], e[e.max(1) <= 640]
        left = (B / 3 - np.cumsum(e, 0)).min(1); assert left[-1] < 640
        n = int(np.argmax(left < 640)) + 1; C = C[:n]; sessions += n
        noise = np.rint((rng.normal(0, width(ROW.uy2), (n, 256)) + rng.uniform(-STEP / 2, STEP / 2, (n, 256))) / d)
        num = num + (C.conj() * (C * S + ev(noise))).sum(0); den = den + e[:n].sum(0)
    est = back(num / (den + (NOISE / d / PRIOR) ** 2))
    return sessions, 49 * sessions / (count * B / 3), int((np.rint(est) == s).sum()), float(np.std(est - s))
def squares():
    (a, da), (c, dc) = reused(1, False), reused(1, True)
    print("two of five signers reuse their nonces under rotations: error of %.2f +- %.2f nonces, against %.2f +- %.2f with new ones: %s" % (a, da, c, dc, verdict(abs(a - 3) < 0.2 and abs(c - 5) < 0.2)))
    print("least squares beside two corrupt signers (sessions, share of the ledgers used, right coefficients of 256, error, error by the rule (1 / %.1f^2 + 49 sessions d^2 / %.0f^2)^(-1/2))" % (PRIOR, NOISE))
    per = {}
    for d, count, seeds in ((1, 3, 3), (1, 100, 1), (2, 100, 1), (4, 100, 1), (8, 3, 3), (8, 100, 3), (8, 8000, 3)):
        got = [recover(s, count, d) for s in range(seeds)]; per[d] = got[0][0] / count
        fit = all(abs(err / rule(n, d) - 1) < 0.15 for n, _, _, err in got) and (count != 3 or max(x for _, _, x, _ in got) < 32) and (count != 8000 or min(x for _, _, x, _ in got) >= 250)
        print("  noise over %d, %d ledgers: %s: %s" % (d, count, "; ".join("%d, %.2f, %d, %.2f, %.2f" % (*x, rule(x[0], d)) for x in got), verdict(fit)), flush=True)
    n = 64 * 8000 * per[8]
    print("  by the rule, the error of the last line takes %.0f million sessions at full width, or %.0f ledgers of %.0f sessions (scaled, not run)" % (n / 1e6, round(n / per[1], -2), per[1]))

if __name__ == "__main__":
    for part in sys.argv[1:] or ["numbers", "ledgers", "squares"]: {"numbers": numbers, "ledgers": ledgers, "squares": squares}[part]()
    sys.exit(0 if all(good) else 1)
