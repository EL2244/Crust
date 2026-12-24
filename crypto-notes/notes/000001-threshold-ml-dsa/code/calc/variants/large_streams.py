"""Streams and pads that a party reads from Keccak for a signature on the engine for large groups
(limit 3 of proofs/seed-engine-large-adaptive.md, and the paragraph after Table 2 of proofs/large-others-adaptive.md).

Run:  python3 large_streams.py              (under a minute)

Section 1 reads the counts of the crate frazil-large from prototypes/stream-count/runs.txt, and scales them to the attempts of tables_large_costs.py.
Section 2 counts the streams that deal on the models of the three signers, on pair keys, by section 2 of specs/large-engine.md. A dealer reads one point toward
each holder for each part of a word, itself included, and a holder one from each other dealer. A value takes whole bytes of a stream. Serac and Yedoma have no crate on this engine,
and their pads are not counted. All counts are for the printed check rings.
The time of a block of 136 bytes is that of the row for SHAKE256 in benchmarks/rows/mldsa.jsonl, which runs the Keccak of these crates.
"""
import contextlib
import io
import json
import re
import sys
from math import ceil
from pathlib import Path

from _large import Large, blocks

HERE, Q, bad = Path(__file__).resolve().parent, 8380417, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def load(name):
    space = {"__file__": str(HERE / name), "__name__": name}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().rsplit('if __name__ == "__main__":', 1)[0], space)
    return space


FR, YE = load("tables_large_costs.py"), load("exact_large_costs.py")
SE = FR["ML"]
ROWS = {x["setting"].get("part"): x["value"] for x in map(json.loads, (HERE / "../../../benchmarks/rows/mldsa.jsonl").read_text().splitlines()) if x["what"] == "part-time"}
BLOCK = ROWS["shake256-64KiB"] / (65536 / 136)      # milliseconds
WIDE = {("residue", 23): 24 * 2**23 / Q, ("residue", 10): 16 * 1024 / 1021, ("wire", 4): 8, ("wire", 17): 24, ("wire", 62): 64}      # bits of stream for a value of this many bits
ELEMENT = {32: 33 * 2**23 / Q, 32.5: 52 * 1024 / 1021}      # bytes of stream for an element of the check fields modulo q and p


class Read(Large):
    """Adds to what a party sends the bits of the streams that it reads for the words behind it. cover False leaves out the covers of gates."""
    inside, cover = False, True
    def points(s): return 2 * s.M - 1
    def words(s, parts, n, kind, over, k=None): return s._per(parts * s.points() / over, 0, kind, WIDE.get((kind, n), n), k)[0]
    def listed(s, *a): return Large.listed(s, *a) + s.points() * (not s.inside)      # a word that a model prices by itself
    def plain(s, unit, more, *a):
        was, s.inside = s.inside, True
        x = unit(s, *a); s.inside = was
        return x[0] + more, x[1]
    def gate(s, n=1, kind="wire"): return s.plain(Large.gate, s.words(1 + s.cover, n, kind, s.out), n, kind)
    def drawn(s, n=1, kind="wire", single=False): return s.plain(Large.drawn, s.words(1, n, kind, s.out, 1 if single else s.k), n, kind, single)
    def owned(s, n=1, kind="wire", chosen=False, single=False): return s.plain(Large.owned, s.words(1, n, kind, s.M, 1 if single else s.k), n, kind, chosen, single)
    def opened(s, n=1, kind="wire", public=True): return s.plain(Large.opened, s.words(1, n, kind, s.out), n, kind, public)
    def unpack(s, n=1, kind="wire"): return s.plain(Large.unpack, s.words(s.k + 1, n, kind, s.out), n, kind)
    def lift(s, n, m=None, points=True, masks=True):      # the zero cover is dealt in the whole ring
        return s.plain(Large.lift, s.words(1, n, "wire", s.out) - s.words(1, m or n, "wire", s.out) + masks * s.words(1, 1, "wire", s.out), n, m, points, masks)
    def batch(s, entries, rings=(), leaves=0, dealers=None, primes=(), n_rho=9, n_p=0, forms=()):
        s.inside = True; x = Large.batch(s, entries, rings, leaves, dealers, primes, n_rho=n_rho, n_p=n_p, forms=forms); s.inside = False
        K, dealers = s.ell / 8, dealers or s.M
        checks = [(K, s.w, entries + dealers * x["depth"] / s.k)] + [(s.ell * ceil(n / 8), s.w, e) for n, e in rings] + [(ELEMENT[e], 1, y) for e, y in primes]
        checks += [(ELEMENT[32], 1, -1)] * bool(leaves and not any(e == 32 for e, _ in primes))
        drawn = sum(e * (2 + 4 * t + sum(ceil((2 * b - 2) / s.k) for b in blocks(y + 3))) for e, t, y in checks) + sum(ELEMENT.get(e, 2 * e) for e in forms) + 2 * K * bool(leaves)
        owned = dealers * (x["listed"] / s.k + 3 * n_rho + 2 * n_p) * bool(leaves)      # masks of the lists of links, and the values that their notes hide
        return dict(x, sent=x["sent"] + s.points() * (drawn / s.out + owned / s.M))


def frazil(kind, M, f, T, size, profile):
    """kB for an attempt and for a kit, each with its share of a batch, and attempts for a signature."""
    x = FR["rows"](kind(M, f), T, size, profile=profile); a = float(re.search(r"([\d.]+) attempts", x["at"])[1])
    y = FR["rows"](kind(M, f), T, (size[0], 1e18), profile=profile)      # with no batch of kits
    kit = x["parts"]["kits"][0] + x["parts"]["batches"][0] - y["parts"]["batches"][0]
    return (sum(x["parts"][t][0] for t in ("nonces", "kits", "blinds", "batches")) - kit) / a / 1e3, kit / a / 1e3, a


print("1. Frazil as built, kB and permutations for a signature at the busiest party: streams that deal | pads in batches, in Commit, in lists | MACs and keys | all of these, and milliseconds | other hashes")
text = (HERE / "../../prototypes/stream-count/runs.txt").read_text()
built = {}
for part in text.split("$ streams ")[1:]:
    T, M, f = map(int, part.split("\n")[0].split())
    seen = [(m[0], m[1].strip(), float(m[2]), float(m[3])) for m in re.findall(r"(\w+) \| (.+?) \| .+? \| \S+ (\S+) (\S+)\n", part) if m[0] in ("kit", "attempt", "list")]
    size = tuple(map(int, re.search(r"batches of (\d+) attempts and (\d+) kits", part).groups()))
    profile = {25: (13, 19, 12), 50: (25, 36, 13), 100: (50, 68, 13)}[M]      # panels and digits of Profile::row in the crate
    a = frazil(Large, M, f, T, size, profile)[2] if M > 25 else float(re.search(r"([\d.]+) attempts", FR["rows"](Large(M, f, w=5, lanes=3), T, (30, 255))["at"])[1])
    of = lambda *names: [a * sum(x[i] for x in seen if x[1] in names) for i in (2, 3)]
    groups = [of("KMAC large-engine/deal"), of("KMAC large-engine/pad"), of("KMAC frazil-large/commit"), of("KMAC frazil-large/pad")]
    keyed = [a * sum(x[i] for x in seen if x[1].startswith("KMAC")) for i in (2, 3)]
    rest, other = [keyed[i] - sum(g[i] for g in groups) for i in (0, 1)], [a * sum(x[i] for x in seen if not x[1].startswith("KMAC")) for i in (2, 3)]
    show = lambda g: "%.0f, %.0f" % (g[0] / 1e3, g[1])
    print("   %d of %d, %.2f attempts: %s | %s; %s; %s | %s | %s, %.1f ms | %s, %.1f ms" % (T, M, a, *map(show, groups), show(rest), show(keyed), keyed[1] * BLOCK, show(other), other[1] * BLOCK))
    built[M] = f, T, size, profile, [sum(x[2] for x in seen if x[:2] == (t, "KMAC large-engine/deal")) / 1e3 for t in ("attempt", "kit")]
check("control: the count gives 1,000 bytes and ten permutations for a call that reads 1,000 bytes", text.count("control | KMAC control | 1.00 1000.0 10.00") == len(built))
print("   a block takes %.0f ns, and a permutation alone %.0f" % (BLOCK * 1e6, ROWS["keccak-f"] * 1e6))

print("\n2. Streams that deal, by the models")
for M in (50, 100):
    f, T, size, profile, got = built[M]
    model = lambda: [u - v for u, v in zip(frazil(Read, M, f, T, size, profile)[:2], frazil(Large, M, f, T, size, profile)[:2])]
    x = model(); Read.cover = False; y = model(); Read.cover = True
    check("Frazil among %d: %.1f kB for an attempt and %.1f for a kit, in all within 2%% of the crate's %.1f and %.1f" % (M, *x, *got), abs(sum(x) / sum(got) - 1) < 0.02)
    check("control: with no covers of gates the model gives %.1f and %.1f" % tuple(y), abs(sum(y) / sum(got) - 1) > 0.1)
print("   kB and milliseconds for a signature: Serac | Yedoma")
SET = ((25, 8, 17, 5, 3, (24, 24, 30, 255)), (34, 11, 23, 6, 3, (20, 20, 36, 270)), (50, 16, 34, 8, 4, (14, 14, 36, 288)), (64, 21, 43, 8, 4, (12, 12, 44, 264)), (100, 33, 67, 8, 4, (8, 8, 68, 272)))      # as in large_others_costs.py
for M, f, T, w, l, size in SET:
    x = SE["pick"](SE["rows"](Large(M, f, w=w, lanes=l), T, size=size), 10.3)
    serac = next(z for z in SE["rows"](Read(M, f, w=w, lanes=l), T, size=size) if z["profile"] == x["profile"])["kB"] - x["kB"]
    y = YE["row"](M, f, T, 2, w=w, lanes=l)["up"]; YE["Large"] = Read
    yedoma = YE["row"](M, f, T, 2, w=w, lanes=l)["up"] - y; YE["Large"] = Large
    print("   %d: %.0f, %.1f | %.0f, %.1f" % (M, serac, serac * 1e3 / 136 * BLOCK, yedoma, yedoma * 1e3 / 136 * BLOCK), flush=True)
sys.exit(1 if bad else 0)
