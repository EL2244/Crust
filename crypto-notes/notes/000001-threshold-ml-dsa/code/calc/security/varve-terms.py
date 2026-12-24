# Levels of the bounds in proofs/varve-terms.md for lists with a prepared seed, in the models of the margins.
# Run: python3 varve-terms.py
# 2^20 epochs with one session each, in 2^K terms with N new bundles each. A bundle is listed in at most v sessions:
# the epochs of one term if all posts are final in time and no node follows a false turn, and else all epochs.
# The quantum rows leave out collisions of the hash of lists, which lie under the term for Varve's 48-byte digests.
import copy, importlib, os, sys
from math import log, sinh, cosh, sqrt, log2, comb
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
margins = importlib.import_module("_margins")  # the shared module of the folder margins

margins.FUNCS["cD"] = lambda d: 1 + (min(J * sinh(d * log(2) / 2 / J) / sqrt(cosh(d * log(2) / 2 / J)) for J in range(1, 60)) if d > 0 else 0)
files = [os.path.join(HERE, "..", "margins", "_data", f + ".json") for f in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds")]
instances, designs = margins.load(files)
pricers = {n: margins.Pricer(instances, designs, m) for n, m in margins.models().items()}
base = lambda e, model, N: copy.deepcopy(next(d for d in designs if d.get("entry") == e and d["model"] == model and d["setting"]["N"] == N))
kem = lambda loss, **kw: dict({"instance": "mlkem-1024", "role": "machinery", "loss": {"x": loss}}, **kw)
h = lambda x, short, **kw: dict({"log2": x, "short": short}, **kw)

def chain(d, K, timely):
    """The counts of the chain: Nb bundles with two ML-DSA-65 keys each, and the cap v."""
    let = {"Nb": "log2(N) + %d" % K, "v": "S - %d" % (K if timely else 0)}
    for name, value in d["let"].items():
        let[name] = value
    let["Nsig"] = "Nb + 1"
    let["Nct"] = "log2((N - 1)*2**Nk + N*2**(v + Nb))"
    if d["model"] == "QROM":
        let["LG"] = "log2(3*2**(S + R) + 2 + 2**Nb) - 256"
        let["Ed"] = "(" + let["Ed"].split("*(2**0.2")[0] + ")*2**0.2"
    d["let"] = let
    d["stat"] = d["stat"] + [{"log2": "Hn + Nb - 256"}]
    return d

def classical(entry, N, K, timely):
    d = chain(base(entry, "ROM", N), K, timely)
    d["hash"] += [h("Nb + Qh - 256", "search on 32-byte secrets"), h("2*Qh - 385", "collisions of lists")]
    return d

def rooted(entry, N, K, timely):
    """Part (a): Theorem 2 of the adaptive file, with one more layer."""
    d = chain(base(entry, "QROM", N), K, timely)
    d["hash"] += [h("2 + (Nb - 256)/2 + log2(rt)", "search on 32-byte secrets")]
    d["stat"] += [{"log2": "2 + (Hn + Nb - 256)/2"}]
    return d

def squared(N, K, timely, stop=False):
    """Part (b), and with stop the term eps_stop of part (c)."""
    d = chain(base("varve-unique", "QROM", N), K, timely)
    d["let"]["Nd"] = "S + log2(N*N)"
    d["hash"] = [x for x in d["hash"] if x["short"] in ("collisions on 48 bytes", "false fits")]
    d["hash"] += [h("log2(81) + LG + 2*log2(rt)", "search on seeds", root=True),
                  h("2 + Nb + D + Qh - 256", "search on 32-byte secrets", root=True),
                  h("4 + Nd + D + Qh - 256", "search on shared keys", root=True), h("2 + Nd + D + Qh - 256", "stops")]
    d["terms"] = d["terms"][:2] + [kem("1 + Nct"), kem("2*log2(cD(D)) + Nd", root=True)]
    d["stat"] = [x for x in d["stat"] if "/2" not in x["log2"]] + [{"log2": "log2(81) + Hn + LG", "root": True}]
    if stop:
        d["stat"] += [{"log2": "Hn + Nct - 256"}, {"log2": "2*Nb - 256"}]
    return d

def counts(n, first):
    """log2 of M_W, M and E + F of proofs/varve-quantum-erasure.md, or with first of M_1, M_1 and G_1."""
    f = (n - 1) // 3
    if first:
        sets = [(r, comb(n, r)) for r in range(f + 1)]
        m1 = log2(sum(c for _, c in sets))
        return m1, m1, log2(sum(c * (n - r) * (2 * n - 2 * r - 1) for r, c in sets))
    cases = [(w, r, comb(n, r) * comb(r, w)) for r in range(n - f) for w in range(min(f, r), min(r, 2 * f) + 1)]
    e = sum(comb(n, w) * (n - w) * (n - w - 1) for w in range(2 * f + 1))
    return (log2(sum(comb(n, w) for w in range(2 * f + 1))), log2(sum(c for _, _, c in cases)),
            log2(e + sum(c * (n - w) * (n - r) for w, r, c in cases)))

def split(N, K, timely, first, all_early=False):
    """Part (c) in form P, for all 2^K terms. A term has at most v names on trusted headers (first), and else N v / T.
    Early calls count as calls of the attacker, or with all_early each honest call counts as early."""
    d = squared(N, K, timely, True)
    d["let"].update({"fa": "2*dq + sqrt(2**Np*q)", "fb": "n + sqrt(2**Np*n + n)"})  # runs with values: at most one for each process
    more = log2(1.5)  # eps_fail / 2 is half of eps_stop without advantages; a factor 3/2 on these terms covers it
    for x in d["hash"] + d["stat"]:
        x["log2"] = "%r + %s" % (more, x["log2"])
    f = (N - 1) // 3
    one = d["counts"]["S"] - (K if timely else 0) + (0 if first else log2(N / (N - f)))  # the cap on names of one term
    S = K + one  # the sum of the caps
    MW, M, G = counts(N, first)
    if first:
        share, keys = M + log2(N * (f + 1) * 2 ** S + (N + 1) * 2 ** K), M + K
    else:
        share, keys = S + log2(2 ** MW * (N + 1) + 2 ** M * (N * f + N + 1)), S + M
    d["let"]["m"] = "2*n + N*N*2**%r" % one
    grow, rest = "log2(4*dq*dq + 4*dq*sqrt(m))", "log2(m)"  # the part of beta that grows with the queries, and the rest
    d["terms"] += [kem(repr(1 + S + G))]
    d["hash"] += [h(grow + " + LF", "the seed's input"), h(grow + " - 256", "never shown", under={"x": repr(1 + share)}),
                  h("%d + D + Qh - 256" % (4 if all_early else 3), "keys that open", under={"x": repr(1 + keys)})]
    d["stat"] += [{"log2": rest + " + LF"}, {"log2": "%r + %s - 256" % (1 + share, rest)}, {"log2": "Hn - 257"}]
    if all_early:  # 8 (x + y)^2 <= 16 x^2 + 16 y^2
        d["stat"].append({"log2": "%r + 4 + 2*Hn - 256" % (1 + keys)})
    return d

def extra(N, K, timely, first):
    """The online error with all honest calls as early ones, and the plateau from the honest work that reductions run."""
    d = split(N, K, timely, first, True)
    flat = dict(d, hash=[])
    work = pricers["q40"].env(d, None, {})["Hn"] + 21
    print("      online %.1f; all honest calls early: %.1f, %.1f, online %.1f; plateau %.1f, %.1f" % (
        pricers["q40"].online(split(N, K, timely, first)),
        *[pricers[m].level(d)[0] for m in ("q40", "q64")], pricers["q40"].online(d),
        *[min(0, pricers[m].bound(flat, work, {})[0]) for m in ("q40", "q64")]))

def show(name, d, models):
    out = ["%.1f (%s)" % (pricers[m].level(d)[0], pricers[m].level(d)[2].replace("hash: ", "")) for m in models]
    print("  %-44s %s; online %.0f" % (name, "; ".join(out), pricers[models[0]].online(d)))
    return [round(pricers[m].level(d)[0], 1) for m in models]

assert [round(x, 1) for x in counts(25, False) + counts(25, True)] == [24.9, 37.4, 44.7, 20.8, 20.8, 30.0]
for N in (25, 100):
    print("N = %d" % N)
    one = show("one set of keys, the chain as a premise", base("varve-secret", "ROM", N), ["gates"])
    assert N != 25 or one == [199.1]
    for K in (15, 20):
        for timely in (True, False):
            print(" 2^%d terms, %s" % (K, "posts in time" if timely else "no cap from time"))
            show("classical, one seed or secrecy", classical("varve-secret", N, K, timely), ["gates"])
            show("classical, a sealed message", classical("varve-keys-secret", N, K, timely), ["gates"])
            show("(a) secrecy of seeds", rooted("varve-secret", N, K, timely), ["q40", "q64"])
            show("(a) a sealed message", rooted("varve-keys-secret", N, K, timely), ["q40", "q64"])
            show("(b) one seed", squared(N, K, timely), ["q40", "q64"])
            for name, first in (("at most f taken", True), ("reads after erasure", False)):
                show("(c) seeds, " + name, split(N, K, timely, first), ["q40", "q64"])
                extra(N, K, timely, first)
worst = max(((2**128 % n) * (n - 2**128 % n) / n, n) for n in range(4, 129))
print("distance of a leader from uniform, worst over 4 to 128 members: 2^%.1f at N = %d" % (log2(worst[0]) - 128, worst[1]))
d = classical("varve-secret", 25, 20, True)
d["hash"][-2] = h("Nb + Qh - 128", "search on 16-byte secrets")
print("control, a secret of 16 bytes:", "fails as wanted" if pricers["gates"].level(d)[0] < 130 else "DID NOT FAIL")
