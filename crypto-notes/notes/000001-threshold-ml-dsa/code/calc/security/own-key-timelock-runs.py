# Constants and levels of proofs/own-key-timelock-runs.md, the levels in the models of the margins.
# Run: python3 own-key-timelock-runs.py
import copy, importlib, os, sys
from math import log2, pi, sqrt
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
margins = importlib.import_module("_margins")  # the shared module of the folder margins
V, DEC = 3329.0 ** 21, 2.0 ** -174.8
lg = lambda x: "2^%.2f" % log2(x)
print("|V| = %s" % lg(V))


def collide(Q, d, n, bits):
    a = 2 * sqrt(2 * d * Q)
    return min((a + n) ** 2, 4 * (a + sqrt(n)) ** 2) * (Q + n) * 2.0 ** -bits


def gap(N, Q, d, n, cca, tgt=1, m=1, nu=1, r=1, strings=0):
    """Corollary 2 without the term for forgeries. strings = 0 stands for roots and bytes that are not hashed."""
    s, seal = Q + n, tgt * m
    g = (sqrt(s) + sqrt(Q)) ** 2 * 2.0 ** -256
    h = lambda x: 2 * sqrt(d * x * g) + x * g
    W = r * N * tgt * 2.0 ** -256 + seal / V
    drawn = strings or N + seal
    draw = (h(strings) + h(nu) + h(r) + sqrt(s * W) + s * W / 2 + N * seal * DEC + r * r * N * tgt * 2.0 ** -256 + m * seal / V
            + seal * (V + n) * 2.0 ** -512 + (drawn + 1) ** 2 * 2.0 ** -257)
    F = N * seal * (cca + g + seal * 2.0 ** -256) + m * g * 2.0 ** 256 / V
    return collide(Q, d, n, 512) + 2 * draw + 2 * sqrt(d * F) + F


def miss(N, Q, d, n, views=1, h=None):
    """Theorem 4 (b), with a uniform salt or a seed of h bits, whose own term is left out."""
    s = Q + n
    root = ((2 * sqrt(d * Q) + sqrt(n)) * sqrt(views * N * DEC) + 2 * pi * sqrt(3 * (2 * Q + n) * 2.0 ** -256) * (2 * sqrt(d * Q) + n)
            + 2 * sqrt(s * 2.0 ** -256) + (2 * sqrt(s * 2.0 ** -h) if h else 0))
    return root ** 2


Q, n = 2.0 ** 64, 2.0 ** 12
print("Q = d = 2^64, n = 2^12, one target and one sealing")
for N in (25, 37, 100):
    print("  N = %3d: terms without ML-KEM %s (all roots at a place %s, hashed forms %s); with Adv = Q^2 2^-256 %s" % (
        N, lg(gap(N, Q, Q, n, 0)), lg(gap(N, Q, Q, n, 0, nu=N)), lg(gap(N, Q, Q, n, 0, nu=N, strings=3 * N + 3)), lg(gap(N, Q, Q, n, Q * Q * 2.0 ** -256))))
print("verdicts at Q = d = 2^64, n = 2^12")
print("  plain readers split: %s" % lg(collide(Q, Q, n, 256)))
for N in (25, 37, 100):
    print("  N = %3d: a split in one view %s, under a seed of 192 bits %s, in 64 views %s, in 65,536 %s; a miss on an honest sealing, the search %s" % (
        N, lg(miss(N, Q, Q, n)), lg(miss(N, Q, Q, n, h=192)), lg(miss(N, Q, Q, n, 64, 192)), lg(miss(N, Q, Q, n, 65536, 192)), lg((2 * Q + sqrt(n)) ** 2 * N * DEC)))
assert miss(100, Q, Q, n, h=192) < 2.0 ** -38
print("zero salt: Q^4 eps_dec reaches 1 at Q = 2^%.1f, where the weak keys fail at the rate %s" % (174.8 / 4, lg(2.0 ** (174.8 / 2) * DEC)))

files = [os.path.join(HERE, "..", "margins", "_data", f + ".json") for f in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds")]
instances, designs = margins.load(files)
pricers = {k: margins.Pricer(instances, designs, x) for k, x in margins.models().items()}
base = lambda model, N: copy.deepcopy(next(d for d in designs if d.get("entry") == "own-key-timelock-secret" and d["model"] == model and d["setting"]["N"] == N))
term = lambda name, role, loss, **kw: dict({"instance": name, "role": role, "loss": {"x": loss}}, **kw)
h = lambda x, short="": {"log2": x, "short": short}


def runs(N):
    """Corollary 2 for one committee that is named before its keys show, with hashed roots and bytes and one root for each key.
    Kt counts targets, Kv sealings to one target and Hn honest calls."""
    d = base("QROM", N)
    d["counts"] = {"Kt": 0, "Kv": 0, "Hn": 12}
    d["let"] = {"LF": "-21*log2(3329)", "Ks": "Kt + Kv", "St": "log2(3*N + 3*2**Ks)", "q": "2**Qh", "n": "2**Hn",
                "r": "log2(2*sqrt(q) + sqrt(n))", "W": "log2(N*2**(Kt - 256) + 2**(Ks + LF))"}
    d["terms"] = [term("mldsa-65", "machinery", "log2(N)"), term("collision-512", "machinery", "0"), term("mlkem-1024", "core", "log2(N) + Ks"),
                  term("mlkem-1024", "core", "1 + (D + log2(N) + Ks)/2", power=0.5, runs="log2(1 + 2**(Hn - Qh))")]
    d["hash"] = [h("1 + D/2 + r + log2(N*2**(Ks - 256) + 2**(Kv + LF))/2", "search on message keys"),
                 h("1 + (D + log2(N) - 256)/2 + Ks", "equal keys"),
                 h("3 + D/2 + r - 128", "search on roots and releases"), h("2 + D/2 + r + St/2 - 128", "search on long-term secrets"),
                 h("log2(3) + (Qh + W)/2", "redrawn cells"),
                 h("3 + Qh + log2(N*2**(Ks - 256) + 2**(Kv + LF) + 2**(St - 253))", "finds"), h("1 + Ks + Qh - 512", "heads")]
    d["stat"] = [h(x) for x in ("1 + log2(N) + Ks - 174.8", "1 + log2(N*2**(Kt - 256) + 2**(Kv + Ks + LF))", "1 + Ks - LF - 512", "1 + Ks + Hn - 512",
                                "2*(St + 1) - 256", "log2(N) + 2*Ks - 256", "1 + Hn + log2(N*2**(Ks - 256) + 2**(Kv + LF) + 2**(St - 253))",
                                "log2(2*2**((Hn + W)/2) + 2**(Hn + W))")]
    return d


def show(name, d, over):
    a, b = pricers["q40"].level(d, over), pricers["q64"].level(d, over)
    print("  %-44s depth 2^40 %.1f (%.1f), 2^64 %.1f (%.1f), binds: %s; online %.1f" % (name, a[0], a[3], b[0], b[3], b[2], pricers["q40"].online(d, over)))
    return [round(a[0], 1), round(b[0], 1)]


for N in (10, 25, 100):
    print("N = %d" % N)
    one = show("one target, one sealing, 2^12 honest calls", runs(N), {})
    assert N != 25 or one == [123.9, 117.7]
    show("one target, one sealing, 2^44 honest calls", runs(N), {"Hn": 44})
    show("2^26 targets, 2^26 sealings, 2^44 calls", runs(N), {"Kt": 26, "Hn": 44})
    show("2^26 targets, 2^36 sealings, 2^48 calls", runs(N), {"Kt": 26, "Kv": 10, "Hn": 48})


def chosen(N, signatures):
    """The same with Lemma E' of proofs/resets-lift-short-keys.md for 2^signatures signatures a key. The attacker has its calls and
    layers on the hash of ML-DSA too, honest parties make 2^20 calls for each signature, and (x + y)^2 <= 2 x^2 + 2 y^2."""
    d = runs(N)
    d["hash"].append(h("log2(N) + 4 + D + Qh - 256", "search on the seeds of vote keys"))
    d["stat"] += [h("2*log2(N) + 2 + %d + 20 - 256" % signatures), h("log2(N) + 2*%d - 257" % signatures)]
    return d


print("N = 25, with the step from chosen bytes to the stock game")
for over, most in (({}, 68), ({"Hn": 44}, 76), ({"Kt": 26, "Hn": 44}, 82), ({"Kt": 26, "Kv": 10, "Hn": 48}, 86)):
    moved = max(abs(pricers[k].level(chosen(25, most), over)[i] - pricers[k].level(runs(25), over)[i]) for k in ("q40", "q64") for i in (0, 3))
    at, past = (pricers["q40"].online(chosen(25, x), over) for x in (most, most + 1))
    print("  levels and brackets move by %.2f at most; online %.2f at 2^%d signatures a key, %.2f at 2^%d" % (moved, at, most, past, most + 1))
    assert moved < 0.05 and int(at) == int(pricers["q40"].online(runs(25), over)) != int(past)
print("pass")
