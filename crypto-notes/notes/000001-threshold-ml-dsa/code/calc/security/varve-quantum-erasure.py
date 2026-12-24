# Counts of cases and levels of the bounds in proofs/varve-quantum-erasure.md, in the models of the margins.
# Run: python3 varve-quantum-erasure.py
import copy, importlib, itertools, os, sys
from math import ceil, comb, cosh, log, log2, sinh, sqrt
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
margins = importlib.import_module("_margins")  # the shared module of the folder margins


def cases(n, form="plain"):
    """Sizes (w, r) of the cases (W, R), with their number. strict: |W| = min(f, |R|). first: also |R| <= f."""
    f = (n - 1) // 3
    for r in range(f + 1 if form == "first" else n - f):
        low = min(f, r)
        for w in range(low, (min(r, 2 * f) if form == "plain" else low) + 1):
            yield w, r, comb(n, r) * comb(r, w)


def counts(n, form="plain"):
    """log2 of M_W, E, M and F."""
    top = (n - 1) // 3 * (2 if form == "plain" else 1)
    return (log2(sum(comb(n, w) for w in range(top + 1))),
            log2(sum(comb(n, w) * (n - w) * (n - w - 1) for w in range(top + 1))),
            log2(sum(c for _, _, c in cases(n, form))),
            log2(sum(c * (n - w) * (n - r) for w, r, c in cases(n, form))))


def by_hand(n):
    """The cases that ends of runs give: read set R, parties off the tested list, exposed set C, live reads off the list."""
    f, seen, parties = (n - 1) // 3, set(), range(n)
    subsets = lambda s, k: (set(x) for j in range(k + 1) for x in itertools.combinations(sorted(s), j))
    for off in subsets(parties, f):
        for R in subsets(parties, n - f - 1):
            for C in subsets(R - off, f):
                for live in subsets(R & off, f):
                    W = C | live
                    W |= set(sorted(R - W)[:max(0, min(f, len(R)) - len(W))])
                    assert len(W - off) <= f and W <= R and min(f, len(R)) <= len(W) <= 2 * f
                    seen.add((frozenset(W), frozenset(R)))
    return len(seen)


total = lambda n, form: sum(c for _, _, c in cases(n, form))
assert all(by_hand(n) == total(n, "plain") for n in (4, 5, 6, 7))
print("M equals the number of cases that ends of runs give, at N = 4 to 7: pass")
print("control, sets W of at most f parties only:", "fails as wanted" if by_hand(7) != total(7, "strict") else "DID NOT FAIL")

margins.FUNCS["cD"] = lambda d: 1 + (min(J * sinh(d * log(2) / 2 / J) / sqrt(cosh(d * log(2) / 2 / J)) for J in range(1, 60)) if d > 0 else 0)
files = [os.path.join(HERE, "..", "margins", "_data", f + ".json") for f in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds")]
instances, designs = margins.load(files)
pricers = {n: margins.Pricer(instances, designs, m) for n, m in margins.models().items()}
base = lambda e, N: copy.deepcopy(next(d for d in designs if d.get("entry") == e and d["model"] == "QROM" and d["setting"]["N"] == N))
kem = lambda loss, **kw: dict({"instance": "mlkem-1024", "role": "machinery", "loss": {"x": loss}}, **kw)
h = lambda x, short, **kw: dict({"log2": x, "short": short}, **kw)
BETA, BETA0 = "log2(4*dq*dq + 4*dq*sqrt(m))", "log2(m)"  # the part of beta that grows with the queries, and the rest
RUNS = "log2(1 + 2**(Hn - Qh))"


def entry(N, form="plain", second=False, reset=None, early="attacker", plans=0):
    """form: plain or strict (Theorem 1), or first (Theorem 2). reset: log2 of a in Theorem 3. second: Theorem 4.
    early: attacker (early calls are calls and layers of the attacker) or all (n_e = n)."""
    d, f, a = base("varve-unique", N), (N - 1) // 3, 2 ** (reset or 0)
    MW, E, M, F = counts(N, "strict" if reset is not None and form == "plain" else form)
    d["let"].update({"Np": "S + log2(N*%d)" % a, "MW": str(MW), "M": str(M), "m": "2*n + N*N*%d" % (a * a),
                     "K": "log2(N*N*%d) + M" % (a * a + a) if reset is not None else repr(log2(2 ** E + 2 ** F)),
                     "X": "4 + D + Qh + log2(2**S*%d + 1) - 256" % a})
    share = {"M": N * a * a + 2 * N * a + a + 1} if reset is not None else {"M": N * f + 1 if second else N + 1, "MW": N + 1}
    each = "S + "  # one attempt at a time
    if form == "first" and reset is None:  # all attempts at once: the strings of all attempts share an input
        each, share = "", {"M": N * ((f if second else 1) + 1) * 2 ** d["counts"]["S"] + 1}
        d["let"]["m"] = "2*n + N*N*2**S"
    d["terms"] = d["terms"][:2] + [kem("S + K")]
    # eps_halt = (sqrt(growing + fixed) + x)^2, with the cross term 2 x sqrt(fixed) <= 64 x^2 + fixed/64
    d["hash"] = [x for x in d["hash"] if x["short"] == "collisions on 48 bytes"]
    d["hash"] += [h("X", "halts", root=True), h("6 + X", "halts"), h(BETA + " - 1 + %d + LF" % plans, "the seed's input"),
                  h("%d + D + Qh - 256" % (3 if early == "attacker" else 4), "keys that open", under={"x": each + "M"})]
    d["hash"] += [h(BETA + " + log2(%d) - 256" % v, "never shown", under={"x": each + k}) for k, v in share.items()]
    d["stat"] = [{"log2": "log2(65/64) + " + x} for x in ("2 + 2*Np - 256", "Np + log2(N*%d) - 174.8" % (a + 1), "log2((N + 3)*%d) + Hn + S - 256" % a)]
    d["stat"] += [{"log2": "%s - 1 + %d + LF" % (BETA0, plans)}]
    d["stat"] += [{"log2": each + "%s + %s + log2(%d) - 256" % (k, BETA0, v)} for k, v in share.items()]
    if early == "all":  # 8 (a + b)^2 <= 16 a^2 + 16 b^2
        d["stat"].append({"log2": each + "M + 4 + 2*Hn - 256"})
    return d


up = lambda x: min(0, ceil(x - 0.05))  # rounded up, as in the margins


def show(name, **kw):
    d, N = entry(**kw), kw["N"]
    lv = [pricers[m].level(d) for m in ("q40", "q64")]
    other = entry(**dict(kw, early="all"))
    env = pricers["q40"].env(d, None, {})
    losses = {"mldsa-65": env["Nsig"], "mldsa-87": env["Np"], "mlkem-1024": env["S"] + env["K"]}
    flat = [up(margins.lsum([x + pricers[m].adv(k, env["Hn"] + 21) for k, x in losses.items()])) for m in ("q40", "q64")]
    print("  %-30s %s; online %d; n_e = n: %.1f, %.1f, online %d; plateau %d, %d; void from %.0f, %.0f" % (
        name, "; ".join("%.1f (%s)" % (x[0], x[2].replace("hash: ", "")) for x in lv), up(pricers["q40"].online(d)),
        *[pricers[m].level(other)[0] for m in ("q40", "q64")], up(pricers["q40"].online(other)), *flat, lv[0][3], lv[1][3]))


print("log2 of M_W, E, M, F, E + F: Theorem 1 | each live read counted among the f | at most f corrupted")
for N in (10, 25, 37, 100):
    print("  N = %3d: %s" % (N, " | ".join(str([round(x, 1) for x in counts(N, form) + (log2(sum(2 ** x for x in counts(N, form)[1::2])),)]) for form in ("plain", "strict", "first"))))
for N in (10, 25, 100):
    print("N = %d, 2^20 attempts, levels at depth 2^40 and 2^64" % N)
    show("Theorem 1", N=N)
    show("  live reads among the f", N=N, form="strict")
    show("  2^20 values of V", N=N, plans=20)
    show("at most f corrupted", N=N, form="first")
    show("  second committees", N=N, form="first", second=True)
    show("state reset, a = 1", N=N, reset=0)
    show("  at most f corrupted", N=N, form="first", reset=0)
    show("state reset, a = 2^5", N=N, reset=5)
    show("second committees", N=N, second=True)


def weak(N):
    """Theorem 2 of proofs/adaptive-seed.md with weak tests on both sides."""
    d = base("varve-secret", N)
    d["terms"][3] = kem("1 + log2(cD(D)) + Nct/2", power=0.5, runs=RUNS)
    d["hash"][0] = h("3 + (Nct + D + Qh - 256)/2", "search on shared keys")
    d["stat"] = [x for x in d["stat"] if x["log2"] != "2 + (Nct + Hn - 256)/2"]
    return d


def whole(d, m, w):
    """The whole bound at work 2^w, with the honest work that the reductions run."""
    d = copy.deepcopy(d)
    for t in d["terms"]:
        t["runs"] = RUNS
    return min(0.0, margins.lsum([pricers[m].bound(d, w, {})[0], pricers[m].online(d)]))


print("least work at which the bound of weak tests is smaller by more than 0.05 bit, at depth 2^40 and 2^64")
for N in (10, 25, 100):
    for name, form in (("Theorem 1", "plain"), ("at most f corrupted", "first")):
        best = [[w for w in range(21, 200) if whole(weak(N), m, w) < whole(entry(N, form), m, w) - 0.05] for m in ("q40", "q64")]
        print("  N = %3d, %-20s %s" % (N, name, [b[0] if b else "none" for b in best]))
print("the bound of weak tests at N = 100, work 2^21 and 2^64: " + "; ".join("depth 2^%s: %.1f, %.1f" % (m[1:], whole(weak(100), m, 21), whole(weak(100), m, 64)) for m in ("q40", "q64")))
d = entry(25)
d["let"]["M"] = d["let"]["K"] = "80"
print("control, 2^80 cases:", "fails as wanted" if pricers["q40"].level(d)[0] < 150 else "DID NOT FAIL")
