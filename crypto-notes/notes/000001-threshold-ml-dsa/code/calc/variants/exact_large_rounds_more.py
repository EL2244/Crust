"""First batches, memory and what did not pay for Yedoma for large groups in fewer rounds (proofs/exact-large-rounds.md, section 4).

Run:  python3 exact_large_rounds_more.py              (under a minute)

Units, forms and picks are those of exact_large_rounds.py, on pair keys. First batches make one part of each kind and one attempt at each position and one gate
in each slot, in the order parts, turn, attempts, turn, and end with one signature in six rounds. A cold start takes the rounds of the base's batches,
with none for (B0) to (B2). The roads of section 2 are priced and not written out.
"""
import contextlib
import io
import sys
from math import ceil
from pathlib import Path

from _large import Large, blocks

HERE, bad = Path(__file__).resolve().parent, []
R = {"__file__": str(HERE / "exact_large_rounds.py"), "__name__": "rounds"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "exact_large_rounds.py").read_text().split('\nif __name__ == "__main__":')[0], R)
done, RAW, PLACE, row, pick = R["done"], R["RAW"], R["PLACE"], R["row"], R["pick"]
R["done"] = lambda part, more, up, down, *a: dict(done(part, more, up, down, *a), got=down / 1e3)      # got: kB received after the message
total = lambda part: [sum(v for (_, j), v in part.items() if j == i) / 1e3 for i in (0, 1)]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def turn(e, parts):
    """kB of the check of a turn that names one item of these kinds at each position. It has the ring modulo p only."""
    z, bits = e.batch(1, (), 0, None, ((32.5, e.l * sum(RAW[x][2] * (PLACE[x][2] + 2**PLACE[x][0]) for x in parts)),)), e.batch(1)
    return [(z[a] - bits[a] + bits[b]["echoes"]) / 1e3 for a, b in (("sent", "up"), ("down", "parts"))]


def first(N, f, o, **k):
    e = Large(N, f, 2, None, o.get("w", 8), o.get("lanes", 4)); n = e.k * e.l; made = dict.fromkeys("wKF", n)
    keys, masks = ((2 * n, 2 * n, n, e.k, e.k), dict(made, K=n + 1e-9)) if k["turn"] == "full" else ((0,) * 5, made)      # more masks than parts: the payload of K moves, by (B1')
    return total(R["ahead"](N, f, 2, e.w, e.l, made, masks, e.k, keys, 1, **k)[0]), e


print("1. Six rounds: more for a fixed keeper, also at 4.5 | signatures a batch | MB that the coordinator takes in and sends | first batches, MB sent; received (the base) | kB of new wires, of those that go, and the rest | rounds of a cold start")
for N, f, T, o in R["SIZES"]:
    res, fixed, base = R["plans"](N, f, T, 2, **o), R["plans"](N, f, T, 2, fixed=True, **o), row(N, f, T, 2, first=True, **o)
    x, (none, e), c = pick(res, 6), first(N, f, o, turn="none", hot=""), R["counts"]((N, f))
    check("among %d the first batches with no turn send %.0f kB and receive %.0f, as in the base less its run and kits" % (N, *none), all(abs(none[i] - base[a] + base[b]["after"] + base[b]["kits"]) < 0.2 for i, (a, b) in enumerate((("up", "parts"), ("down", "downs")))))
    full, one, two = first(N, f, o, turn="full", lane=True)[0], turn(e, "wKF"), [a + b for a, b in zip(turn(e, "KF"), turn(e, "w"))]
    cold = [(full[i] - one[i] + two[i] + x[a]) / 1e3 for i, a in enumerate(("post", "got"))]
    assert "k 4, turn full, eager 2, chain, ride" in x["at"]
    pp = sum(RAW[t][2] * ceil(RAW[t][1] / 64) + 64 for t in "wKF")
    kit = sum(2 * i - 2 for i in blocks(pp)) * 32.5 + sum(2 * i - 2 for i in blocks(3 * 58)) * 32 + 3 * (32 * e.w + 33)
    go = sum(J * (10 * (sum(2**i - 1 for i in dig) + ceil(raw / 64)) + (c["mask", "w" if t == "w" else "y"]["rows"] + 32) * e.w / e.l) / e.k + J * sum(dig) for t, (_, raw, J, _, dig) in RAW.items() if t in "wKF") / 8 + kit / e.k + 64.5
    stay = 17 * 12 * e.w / e.l / e.k / 8      # K keeps its payload, nu' and lambda until it is spent
    r = row(N, f, T, 2, **o)
    print((N, f), "%.1f, %.1f | %.1f | %.1f, %.1f | %.2f; %.2f (%.2f; %.2f) | %.1f, %.1f, %.1f | %d + %d + %d + %d = %d" % (
        pick(fixed, 6)["up"] - x["up"], pick(fixed, 4.5)["up"] - pick(res, 4.5)["up"], x["sigs"], (N * x["up"] - (N - T) * 4 * 0.768) / 1e3, N * x["down"] / 1e3, *cold, base["up"] / 1e3, base["down"] / 1e3,
        x["held"], go / 1e3, x["held"] + (stay - go) / 1e3, r["before"], x["long"], r["ahead"], x["long"], r["before"] + r["ahead"] + 2 * x["long"]), flush=True)

print("\n2. What did not pay, among 100 at six rounds")
N, f, T, k, eager = 100, 33, 67, 4, 2
e, c, x = Large(N, f), R["counts"]((N, f)), R["plan"](N, f, T, 2, k, eager=eager, joint=True)
q = 1 - R["p"]; ok = (1 - q**k) * (1 - R["MISS"]); a, e3 = k / ok, (1 - q**k) / ok
calls, made = eager / ok + (q**eager - q**k) / ok, dict(w=1, K=x["y"] / a / R["filled"]("K"), F=1 / R["filled"]("F"))
single = (N - f - 2 + (e.k - 1) / e.k) / e.out      # elements for one value that the aim of its last place puts on a single wire
powers = sum(RAW[t][2] * (made[t] * sum(2**i - 1 for i in RAW[t][4]) + max(made[t], 1)) for t in "wKF") * 10 * single / 8e3
tables = sum(RAW[t][2] * max(made[t], 1) * (c["mask", "w" if t == "w" else "y"]["rows"] + 33) for t in "wKF") * e.w / e.l * single / 8e3
masks = sum(RAW[t][2] * max(made[t], 1) * ceil(RAW[t][1] / 64) for t in "wKF") * (e.drawn(10, "residue", True)[0] - e.drawn(10, "residue")[0]) / 8e3
print("   single wires for an attempt, kB: powers %.1f, tables %.1f, in all %.1f, and single masks of Fetch %.1f more; a full turn %.1f and its tables %.1f, in all %.1f" % (powers, tables, powers + tables, masks, x["parts"]["turn"] / a, x["parts"]["tables"] / a, (x["parts"]["turn"] + x["parts"]["tables"]) / a))
lane, whole = e.drawn(e.ell)[0] / 8, e.drawn(e.ell, "residue", True)[0] / 8
print("   a blind takes %.1f bytes as a single whole value and %.2f in a lane, %.1f times as much" % (whole, lane, whole / lane))
mine = lambda one: (f + 1) * (a * (2 * e.drawn(e.ell, "wire", one)[0] + 2 * e.owned(e.ell, "wire", False, one)[0] + e.drawn(260, "residue", one)[0]) + e3 * e.drawn(256, "residue", one)[0]) / 8e3
equal = (f + 1) * e3 * 256 * (N - e.d - 2 + e.k - 1) / e.out / 8e3      # the blind of lock 2, with equal slots
each = (f + 1) * e3 * 256 * (e.k * (N - f - 1) - 1) / e.out / 8e3      # the same as one sharing of degree f for each slot, on one value
check("blinds and keys in lanes take %.1f kB a signature, as in the pick" % (mine(False) + equal), abs(mine(False) + equal - x["parts"]["keys"]) < 0.1)
T2, low, free = e.d + f + 1, calls * 4416 + 3680 + e3 * R["BAND"][0] * R["BAND"][1] * 23 / 8, a * 32
more = mine(True) - mine(False) + (low * (e.d + 1) + free * (f + 1)) * (1 / T2 - 1 / N) / 1e3
print("   at degree f, %d holders sign: a blind takes %.0f bytes, a key %.0f and a blind modulo p %.0f, and a signer sends %.0f kB more, %.0f%% of %.0f, beside lock 2" % (T2, e.drawn(e.ell, "wire", True)[0] / 8, e.owned(e.ell, "wire", False, True)[0] / 8, e.drawn(260, "residue", True)[0] / 8, more, 100 * more / x["up"], x["up"]))
print("      lock 2 has terms at several slots, and a gate serves each slot. With one sharing of its blind for each slot a signer sends %.0f kB more, %.0f%%" % (more + each - equal, 100 * (more + each - equal) / x["up"]))
R["WRONG"] = True; toward = R["plan"](N, f, T, 2, k, eager=eager, joint=True)["post"] - x["post"]; R["WRONG"] = False      # the switch that doubles the values toward keepers
hand = (f + 1) * (32 * (3 * a + e3 * (1 + R["BAND"][0]) + calls) + 32.5 / ok) / 1e3
check("the values toward keepers take %.1f kB a signature, as a list of them gives" % toward, abs(toward - hand) < 0.01)
wide = e.k / 16      # values lie in bundles of 16
save = lambda n, times: (times * n * (23 * (e.d + 1) / N - wide * e.opened(23, "residue")[0]) - a * n * wide * e.gate(23, "residue")[0]) / 8e3 / a
keepers = f + e.k
print("   by elements, with one more place for each value in the batch: Low saves %.2f kB a position and Release %.2f; %d keepers in place of %d cost %.2f kB a position" % (save(1536, calls), save(1280, 1), keepers, f + 1, (keepers / (f + 1) - 1) * (toward + x["parts"]["keys"] + free * (f + 1) / N / 1e3) / a))
print("      at a position that always sends Low it saves %.2f kB" % save(1536, a))
sys.exit(1 if bad else 0)
