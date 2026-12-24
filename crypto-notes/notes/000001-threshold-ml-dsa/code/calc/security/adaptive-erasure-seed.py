# Levels of the quantum bounds in section 2 of proofs/adaptive-seed.md (Theorem 2, part 1 of Theorem 2' and weak tests), in the models of the margins.
# Run: python3 adaptive-erasure-seed.py
import copy, importlib, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
margins = importlib.import_module("_margins")  # the shared module of the folder margins
from math import log, sinh, cosh, sqrt

cD = lambda d: 1 + (min(J * sinh(d * log(2) / 2 / J) / sqrt(cosh(d * log(2) / 2 / J)) for J in range(1, 60)) if d > 0 else 0)
margins.FUNCS["cD"] = cD
files = [os.path.join(HERE, "..", "margins", "_data", f + ".json") for f in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds")]
instances, designs = margins.load(files)
pricers = {n: margins.Pricer(instances, designs, m) for n, m in margins.models().items()}
base = lambda e, N: next(d for d in designs if d.get("entry") == e and d["model"] == "QROM" and d["setting"]["N"] == N)
RUNS = "log2(1 + 2**(Hn - Qh))"
kem = lambda loss, **kw: dict({"instance": "mlkem-1024", "role": "machinery", "loss": {"x": loss}}, **kw)
h = lambda x, short, **kw: dict({"log2": x, "short": short}, **kw)

def unique(N):
    """Theorem 2', part 1: the roots are squared. Only dealings count."""
    d = copy.deepcopy(base("varve-unique", N))
    d["let"]["Nd"] = "S + log2(N*N)"
    keep = [x for x in d["hash"] if x["short"] in ("collisions on 48 bytes", "false fits")]
    d["hash"] = keep + [h("log2(81) + LG + 2*log2(rt)", "search on seeds", root=True),
                        h("4 + Nd + D + Qh - 256", "search on shared keys", root=True), h("2 + Nd + D + Qh - 256", "stops")]
    d["terms"] = d["terms"][:2] + [kem("1 + Nct"), kem("2*log2(cD(D)) + Nd", root=True)]
    d["stat"] = [x for x in d["stat"] if "/2" not in x["log2"]]
    return d

def weak(N):
    """Theorem K1, both sides, in place of the first term of eps_hide."""
    d = copy.deepcopy(base("varve-secret", N))
    d["terms"][3] = kem("1 + log2(cD(D)) + Nct/2", power=0.5, runs=RUNS)
    d["hash"][0] = h("3 + (Nct + D + Qh - 256)/2", "search on shared keys")
    d["stat"] = [x for x in d["stat"] if x["log2"] != "2 + (Nct + Hn - 256)/2"]  # honest calls count only in A', which eps_Q holds
    return d

def show(name, d):
    out = []
    for m in ("q40", "q64"):
        lv = pricers[m].level(d)
        out.append("%.1f (%s)" % (lv[0], lv[2].replace("hash: ", "")))
    print("  %-46s %s; online %.0f" % (name, "; ".join(out), pricers["q40"].online(d)))
    return [round(pricers[m].level(d)[0], 1) for m in ("q40", "q64")]

for N in (10, 25, 100):
    print("N = %d, levels at depth 2^40 and 2^64" % N)
    show("uniqueness or secrecy, Theorem 2", base("varve-unique", N))
    one = show("uniqueness, Theorem 2' (1)", unique(N))
    row = [round(pricers[m].level(base("varve-unique-squared", N))[0], 1) for m in ("q40", "q64")]
    assert all(abs(a - b) < 0.11 for a, b in zip(one, row))
    w = weak(N)
    show("secrecy, weak tests on both sides", w)
    print("  %-46s %s against %s" % ("  work at which that bound reaches 1", [round(pricers[m].level(w)[3], 1) for m in ("q40", "q64")],
          [round(pricers[m].level(base("varve-secret", N))[3], 1) for m in ("q40", "q64")]))
print("Theorem 2' (1) agrees at each size with the entry that the row on uniqueness in security/margins.md reads: pass")
d = unique(25)
d["terms"][3] = kem("log2(cD(D)) + Nd/2", power=0.5, runs=RUNS)
print("control, the term of weak tests left as a root:", "fails as wanted" if pricers["q40"].level(d)[0] < 120 else "DID NOT FAIL")

def copies(in_part, in_digest):
    """Section 5 of the file on erasure: corrupt c posts the ciphertext and digest of honest j for dealer i and complains."""
    import hashlib
    H = lambda *a: hashlib.shake_256(repr(a).encode()).digest(64)
    late = lambda K, j, i: H("late", j if in_part else 0, i, K)
    dig = lambda B, j, i: H("digest", j if in_digest else 0, i, B)
    i, j, c, K = 1, 2, 4, b"secret of the ciphertext from j to i"
    B = late(K, c, i)  # what the dealer derives at the place of c
    answer = B if dig(B, c, i) == dig(late(K, j, i), j, i) else b"a string in the clear"
    return answer == late(K, j, i)
assert not (copies(True, True) or copies(True, False) or copies(False, True))
print("a copied ciphertext opens no point if the late part or its digest names the sender; control, neither does:",
      "fails as wanted" if copies(False, False) else "DID NOT FAIL")
