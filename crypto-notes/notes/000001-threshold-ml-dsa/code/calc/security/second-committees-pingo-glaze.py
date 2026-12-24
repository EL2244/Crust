"""Pingo and Glaze beside committees that the adversary holds (proofs/second-committees.md): two toys with controls, and the counts.

Run: python3 second-committees-pingo-glaze.py   (a second)
"""
from hashlib import shake_256
from itertools import combinations
from math import comb, cosh, log, log2, pi, sinh, sqrt
from random import Random

rng = Random(1)
fresh = lambda n=32: rng.randbytes(n)
H = lambda label, *x, n=32: shake_256(repr((label, x)).encode()).digest(n)
xor = lambda a, b: bytes(u ^ v for u, v in zip(a, b))
N, HOLD, MOD = 5, 3, 2**61 - 1
SETS = list(combinations(range(N), HOLD))
DEALER = {s: s[m % HOLD] for m, s in enumerate(SETS)}
num = lambda b: int.from_bytes(b, "little") % MOD
SECRET, SIGNED = {}, set()  # an ideal KEM (key, ciphertext) -> secret, and ideal signatures


def encaps(ek):
    ct, ss = fresh(), fresh()
    SECRET[ek, ct] = ss
    return ct, ss


class Run:
    """One party's run of the five rounds. ties names the inputs that hold the hash of the description."""

    def __init__(s, keys, i, ties, seeds=None):
        s.keys, s.i, did = keys, i, H("description", keys)
        s.d = {k: did if k in ties else b"" for k in ("coin", "pad", "view", "record")}
        s.coin = fresh(64)
        s.cm = H("coin", s.d["coin"], i, s.coin)
        s.seeds = seeds or {u: fresh() for u in SETS if DEALER[u] == i}
        s.out = {j: encaps(keys[j][1]) for j in range(N) if j != i}

    def parcel(s, j, cm=None, i=None, seeds=None):
        i, cm, seeds = (s.i, s.cm, s.seeds) if i is None else (i, cm, seeds)
        ct, ss = s.out[j] if i == s.i else encaps(s.keys[j][1])
        body = b"".join(seeds[u] for u in SETS if DEALER[u] == i and j in u)
        x = (s.d["pad"], i, j, cm, ct, ss)
        box = xor(body, H("pad", *x, n=len(body)))
        return ct, box, H("tag", *x, box)

    def root(s, g):
        return H("root", s.sid, g, [s.held[u] for u in SETS if set(g) <= set(u)])

    def compare(s, cms, parcels):
        assert cms[s.i] == s.cm
        s.held, s.cms, s.got = dict(s.seeds), cms, {}
        for j, (ct, box, tag) in parcels.items():
            ss = SECRET.get((s.keys[s.i][1], ct), H("reject", ct))
            x = (s.d["pad"], j, s.i, cms[j], ct, ss)
            assert tag == H("tag", *x, box), "tag"
            body, s.got[j] = xor(box, H("pad", *x, n=len(box))), (ct, ss)
            for k, u in enumerate(u for u in SETS if DEALER[u] == j and s.i in u):
                s.held[u] = body[32 * k:32 * k + 32]
        s.sid = H("view", s.d["view"], cms)

    def commit(s, coins, same):
        for l in range(N):
            assert H("coin", s.d["coin"], l, coins[l]) == s.cms[l], "coin"
        for j, v in same.items():
            assert v == H("same", s.sid, j, s.i, *s.out[j], s.root(tuple(sorted((s.i, j))))), "same"
        s.toss = H("toss", s.sid, coins)
        s.op = contribution(s.sid, s.toss, s.i, s.held), fresh()
        return H("commit", s.sid, s.i, s.op)

    def certify(s, coms, ops):
        for l in range(N):
            assert H("commit", s.sid, l, ops[l]) == coms[l], "commit"
        s.record = (s.d["record"], s.sid, H("list", s.sid, coms), s.toss, sum(o[0] for o in ops) % MOD)
        SIGNED.add((s.keys[s.i][0], H("id", s.record), s.i))


def contribution(sid, toss, i, held):
    root = lambda g: H("root", sid, g, [held[u] for u in SETS if set(g) <= set(u)])
    piece = sum(num(H("piece", toss, u, root(u))) for u in SETS if DEALER[u] == i)
    masks = sum((1 if j > i else -1) * num(H("mask", toss, root(tuple(sorted((i, j)))))) for j in range(N) if j != i)
    return (num(toss) * piece + masks) % MOD


def verifies(keys, record, honest, ties):
    """A verifier on this list. The adversary signs for its own lines."""
    named = record[0] == (H("description", keys) if "record" in ties else b"")
    return named and all((keys[p][0], H("id", record), p) in SIGNED for p in honest)


def split_lists(ties):
    """Three honest machines, each on a list of its own whose other four lines the adversary holds. Goal: a certificate under the trusted list on a key that the adversary knows."""
    honest, own = {p: (fresh(), fresh()) for p in range(3)}, {p: (fresh(), fresh()) for p in range(N)}
    trusted = [honest.get(p, own[p]) for p in range(N)]
    runs = {p: Run([honest[p] if l == p else own[l] for l in range(N)], p, ties) for p in honest}
    mine = {l: Run(runs[0].keys, l, ties) for l in (3, 4)}
    seeds = {u: v for r in mine.values() for u, v in r.seeds.items()}
    for p, r in runs.items():  # the adversary holds the keys toward which each honest run sealed its seeds
        for j in r.out:
            ct, box, _ = r.parcel(j)
            body = xor(box, H("pad", r.d["pad"], p, j, r.cm, ct, SECRET[own[j][1], ct], n=len(box)))
            for k, u in enumerate(u for u in SETS if DEALER[u] == p and j in u):
                seeds[u] = body[32 * k:32 * k + 32]
    # Toward each run the adversary relays a value of another run if it opens there, and else puts in one of its own.
    lines = {p: [x if x.d["coin"] == r.d["coin"] else Run(r.keys, x.i, ties) for x in {**runs, **mine}.values()] for p, r in runs.items()}
    made = {}
    for p, r in runs.items():
        cms = [x.cm for x in lines[p]]
        r.compare(cms, {j: r.parcel(p, cms[j], j, seeds) for j in range(N) if j != p})
    for p, r in runs.items():
        root = lambda g: H("root", r.sid, g, [seeds[u] for u in SETS if set(g) <= set(u)])
        same = {j: H("same", r.sid, j, p, ct, SECRET[own[j][1], ct], root(tuple(sorted((p, j))))) for j, (ct, _) in r.out.items()}
        r.commit([x.coin for x in lines[p]], same)
        made[r.sid, p] = r.op
    for r in runs.values():
        ops = [made.setdefault((r.sid, l), (contribution(r.sid, r.toss, l, seeds), fresh())) for l in range(N)]
        r.certify([H("commit", r.sid, l, ops[l]) for l in range(N)], ops)
    taken = [r.record for r in runs.values() if verifies(trusted, r.record, honest, ties)]
    if not taken:
        return f"all tests of the runs pass, and they sign {len({r.record for r in runs.values()})} records: no certificate"
    record = taken[0]
    sid, toss = record[1], record[3]
    key = sum(num(H("piece", toss, u, H("root", sid, u, [seeds[u]]))) for u in SETS)
    return "certified, and the adversary holds the key" if num(toss) * key % MOD == record[4] else "certified on another key"


print("1. Pingo: one stranger for each honest machine. Inputs that hold the hash of the description | result")
found = {}
for ties in (("coin", "pad", "view", "record"), ("coin",), ("view",), ("record",), ("pad",), ()):
    found[ties] = split_lists(ties)
    print("  ", ", ".join(ties) or "none", "|", found[ties])
assert all(v.endswith("no certificate") for k, v in found.items() if set(k) - {"pad"})
assert found[()].startswith("certified, and") and found[("pad",)].startswith("certified, and")


class Host:
    """A host of Glaze parties, with ideal pools. off holds the rules of section 11 of specs/glaze.md that it drops. Coins name g, the signer set and the party."""
    RULES = ("one deal", "all parties", "one party", "compare", "drop pools", "clear")

    def __init__(s, off):
        s.off, s.entries, s.pools, s.approved = off, {}, {}, set()

    def take(s, deal, party, g, signers):
        if "one deal" not in s.off and any(e[1] == g and (e[0] == party or "all parties" not in s.off) for e in s.entries.values()):
            return
        if "clear" not in s.off:
            s.pools = {d: e for d, e in s.pools.items() if e[1] != g or d in s.entries}
        s.entries[deal] = s.pools[deal] = party, g, signers

    def drop(s, deal):
        g = s.entries.pop(deal)[1]
        s.approved = {a for a in s.approved if a[2] != g}
        if "drop pools" not in s.off:
            del s.pools[deal]

    def approve(s, deal, m):
        if deal in s.entries:
            s.approved.add((deal, *s.entries[deal], m))

    def reveal(s, deal, m):
        fits = lambda a: a[2:] == (*s.pools[deal][1:], m) and (a[1] == s.pools[deal][0] or "one party" in s.off) and (a[0] == deal or "compare" in s.off)
        return deal in s.pools and any(map(fits, s.approved))

    def takes_coins(s, deal, other):
        return deal in s.pools and other in s.pools and s.pools[deal] == s.pools[other]


def second_dealer(off, g, party, drop):
    h = Host(off)
    h.take("live", 0, "g", (0, 1, 2))
    if drop:
        h.drop("live")
    h.take("second", party, g, (0, 1, 2))
    h.approve("second", "m")
    return h.reveal("live", "m"), h.takes_coins("live", "second")


print("2. Glaze: a second dealer copies the public key. Rules: one deal under g at a party, over all parties, an approval for one party, Reveal compares deals, a drop ends pools, a taking clears.")
print("   Its party and time | least sets of dropped rules under which the first pool reveals a message approved for the second deal alone | takes its coins")
for text, party, drop in (("the same party", 0, False), ("another party", 1, False), ("the same party, after a drop", 0, True)):
    least = [[], []]
    for off in (c for k in range(len(Host.RULES) + 1) for c in combinations(Host.RULES, k)):
        for gain, sets in zip(second_dealer(off, "g", party, drop), least):
            if gain and not any(set(x) <= set(off) for x in sets):
                sets.append(off)
    print(f"   {text} |", " | ".join(" or ".join(" + ".join(x) for x in sets) or "never" for sets in least))
    assert least[0] and bool(least[1]) == (party == 0) and () not in least[0] + least[1] and all("compare" in x for x in least[0])
    assert second_dealer(Host.RULES, "g2", party, drop) == (False, False), "control: another public key gains nothing"

two, D0 = lambda e: 2.0**e, 2.0**-512


def bound(d, machines, lists, runs_all, adaptive, priced, size=25, f=8, active=17):
    """Theorems 1 and 2 of proofs/pingo-quantum.md at Q = 2^128, n = 2^96, with the counts of the section on Pingo; lists is the cap R_1."""
    q, n, qn, qa, qs = two(128), two(96), two(64), two(72), two(64)
    s, u, keys = q + n, d * q * two(-256), (size * lists) // (size - f) if adaptive else lists
    slots, ell, m = machines * (size - 1) * lists, 4 * f * qa + 2 * f, machines + runs_all

    def chain(eps, w):
        a = 2 * sqrt(d * q) * (sqrt(eps) + sqrt((w + 2) * s * D0)) + n * sqrt(2 * s * D0)
        return (a + sqrt(n * eps + 2 * a * sqrt(n * eps)))**2
    x1 = 2 * sqrt(2 * lists * u) + 2 * sqrt(d * q * n * D0) + 2 * sqrt(keys * u)
    outer = x1 + 2 * sqrt(d * q / two(255)) + 2 * pi * sqrt(3 * s * D0) * (sqrt(d * q) + n)
    ext, put = 8 * s * sqrt(ell * D0), sqrt(s * two(-256)) + sqrt(2 * s * D0) + sqrt(s * qn * D0)
    put += (sqrt(s * D0) + sqrt(f * s * two(-256))) if adaptive else 0
    inner = chain(14 * two(-256), 47) + chain(two(-254), 5) + 2 * sqrt(9 * s * qs * active * two(-508)) + (pi * sqrt(2 * d * q) + 2 * sqrt(2) * n)**2 * (s + ell) * D0 + put**2 + ext**2
    y = (sqrt(inner) + ext + put)**2 * (1.05 if adaptive else 1)
    small = (2 * lists + 2 * keys + 3) * n * two(-256) + lists * (sqrt(n) + 2 * sqrt(d * q))**2 * D0 + n * n * two(-509) + 2 * size * runs_all * two(-256)
    seed = 2 * (2 * sqrt(d * q * m * D0) + sqrt((n + m) * m * D0))**2
    kem, beside = slots * (4 * u if priced else 0), 4 * (2 * sqrt(2 * d * q) + sqrt(n))**2 * s * D0
    if adaptive:
        mu, ln = 1 / (two(256) - n), log(d)
        c = 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 60))
        a = 2 * q * mu * (1 + kem) / (1 - 8 * d * q * mu)
        outer += c * sqrt(kem) + 4 * sqrt(d * a)
        beside += (2 * sqrt(d * a) + sqrt(2 * n * mu * (1 + kem + 4 * d * a)))**2
    rest = beside + kem + (sqrt(small + keys * y) + outer)**2
    return log2((sqrt(rest) + sqrt(6 * seed))**2 if adaptive else rest + seed)


row = lambda *a: [round(bound(two(64), *a, x, p), 2) for p in (False, True) for x in (False, True)]
print("3. Pingo at 17 of 25. Machines, R_1, all runs | log2 of slots; of ciphertexts made | terms in queries at depth 2^64: static, adaptive, and both with ML-KEM priced by a search")
assert row(25, 1, 25) == [-55.97, -55.06, -52.62, -43.85], "control: the printed figures for one description"
assert row(50, 1, 25) != row(25, 1, 25), "control: twice the machines must show"
for lm, ll, lr in ((None, 0, None), (None, 0, 64), (10, 10, 64), (10, 20, 64), (20, 20, 64)):
    machines, runs_all = 25 if lm is None else 2**lm, 25 if lr is None else 2**lr
    print(f"   {machines}, 2^{ll}, {'25' if lr is None else '2^64'} | {log2(machines * 24 * 2**ll):.1f}; {log2(600 * 2**ll):.1f} |", row(machines, 2**ll, runs_all))
print("   the guess of the corrupt places, bits:", round(log2(sum(comb(25, j) for j in range(9))), 1), "; false tags in 2^64 runs:", round(log2(50 * two(64 - 256)), 1))
ROWS = [(5, 3), (7, 3), (7, 5), (9, 3), (10, 4), (10, 7), (13, 7), (13, 9), (19, 13), (25, 17)]  # N, T'
seeds_under = lambda n, t, k: comb(n - k, n - t + 1 - k)
same = [(a, b, seeds_under(*a, 1)) for a, b in combinations(ROWS, 2) if seeds_under(*a, 1) == seeds_under(*b, 1)]
print("4. rows (N, T') whose root for one party lists equally many seeds, so that one input fits both:", same)
assert same, "control: an input under root does not always tell the row"
fits = lambda g: [r for r in ROWS if r[0] - r[1] + 1 == g]
print("   rows with holder sets of seven parties, whose root lists one seed:", fits(7))
assert len(fits(7)) == 4 and len(fits(6)) != 4
