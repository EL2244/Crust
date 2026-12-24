#!/usr/bin/env python3
"""Checks and figures for proofs/rime-carried.md.
Run, from code/: python3 calc/security/rime-carried.py      (it imports code/rime/reference; about a minute)

Part 1 lists the lengths of the inputs on which ML-DSA-87 and ML-KEM-1024 call SHAKE, and those of the inputs under
the labels that a step of the quantum proofs changes, for all group sizes. Part 2 records both kinds in whole runs of
the reference and compares them with part 1. Part 3 prices caps on streams. Part 4 prints adaptive factors."""
import importlib
import sys
from fractions import Fraction as Fr
from math import comb, log2
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "rime" / "reference")]
fips, core, keygen, suites, honest = map(importlib.import_module, "fips core keygen suites honest".split())
word = lambda ok: "pass" if ok else "fail"
fr = lambda *parts: 64 + sum(8 + p for p in parts)
MOST = range(0, 2600 // 32 + 1)  # counts of seeds, keys or parties; longer inputs pass every inner length

print("Part 1. Lengths of inputs")
signed = {"round": 64, "certify": 64, "ack": 64}
DSA = {34, 66, 128, 64, 64 + 1024, 2592}  # seed, ExpandS and ExpandMask, rho'', SampleInBall, mu with w1, pk
KEM = {33, 32 + 1568}  # PRF, J
MU = {use: 64 + 2 + len("rime/keygen/" + use) + size for use, size in signed.items()}
inner, mus = DSA | KEM, set(MU.values())
print("SHAKE256 inside the standards:", sorted(inner), "; calls for mu:", sorted(mus), "; SHAKE128: [34]")
CHANGED = {
    "identity": {fr(32)}, "run": {fr(32, 64, 32)}, "box": {fr(32, 64)},
    "mac": {fr(32, 64, 2, 32 * x) for x in MOST if x},
    "draw": {fr(64, 64, len(x)) for x in ("role", "nonce", "kem", "sig")} | {fr(64, 64, 1, 2, 1568)},
    "dkg/draw": {fr(64, 4, 2), fr(64, 7, 64)}, "dkg/coin": {fr(64, 2, 32)},
    "dkg/deal": {fr(64, 2, 2, 32 * x) for x in MOST} | {fr(64, 2, 32)},
    "dkg/rho": {fr(64, 32 * x) for x in MOST if x > 1},
    "pair": {fr(32, 64, 2, 2, 1568)} | {fr(64, 2, *[32] * x) for x in MOST if x},
    "pad": {fr(64)}, "give": {fr(64)}, "dkg/pairkey": {fr(64)}, "open": {fr(64, 64)},
    "tag": {fr(64, 32 * x) for x in MOST}, "root/key": {fr(32)}, "piece/key": {fr(32, 64, 2)},
    "dkg/image": {fr(64, 2, 48)}, "commit": {fr(64, 2, 48)},
    "repair": {fr(32, 64, 2, 2, 0), fr(32, 64, 2, 2, 1568)}, "wrap": {fr(32, 64, 2, 2, 1568)},
    "hedge": {fr(32, 32, 32)},
}
meets = lambda used: sorted(tag for tag, sizes in CHANGED.items() if sizes & used)
print(f"{len(CHANGED)} labels; none has the length of an inner call other than for mu: {word(not meets(inner))}")
FIXED = sorted(set().union(*(v for tag, v in CHANGED.items() if tag not in ("mac", "tag", "dkg/rho", "dkg/deal", "pair")), {fr(32, 64, 2, 2, 1568), fr(64, 2, 32)}))
print("lengths under the labels with no count of seeds or keys:", FIXED)
print(f"control, a call of 136 bytes would meet: {meets({136})}")
print(f"all inner inputs have under 2,600 bytes, and none has 48 or 832: {word(max(inner | mus) < 2600 and not {48, 832} & (inner | mus))}")
WIDER, LISTS = 64 + 2 + len("rime-wider/keygen") + 64, {len("rime-wider/family") + 2 + 4}
print(f"wider Rime: calls for mu have {WIDER} bytes; families of holder sets come from inputs of {sorted(LISTS)} bytes,"
      f" which no inner call has: {word(not LISTS & (inner | mus | {WIDER}) and WIDER not in (48, 832))}")
sign, verify, kem = 73 + 56 + 3 + 9 * 1000, 60, 25 + 24 + 26
run = lambda N, rounds: rounds * sign + (rounds * (N - 1) + N) * verify + 24 + (N - 1) * kem
print(f"inner calls at 1,000 passes of each signature: a run with its first Recover 2^{log2(run(10, 2)):.1f} at N = 10,"
      f" in wider Rime 2^{log2(run(64, 8)):.1f} at N = 64; 2^48 encapsulations drawn ahead 2^{48 + log2(25):.1f}")
print(f"an acknowledgement with its Recover at N = 10 2^{log2(sign + 10 * verify):.1f}; a step of a repair 2^{log2(2 * 10 * verify + 10 * kem):.1f};"
      f" a refused reply at N = 64 2^{log2(64 * verify):.1f}")

print("\nPart 2. Whole runs of the reference")
INSIDE = {"keygen", "sign", "kem_keygen", "kem_encaps", "kem_decaps"}
seen = {"inner": set(), "xof": set(), "label": {}, "mu65": set(), "label65": set()}


def record(real, key):
    def call(data):
        f, inside = sys._getframe(1), False
        while f:
            name, file = f.f_code.co_name, Path(f.f_code.co_filename).name
            inside |= (file == "fips.py" and name in INSIDE) or name in ("identity_verifies", "identity_verifies_afresh")
            f = f.f_back
        if inside:
            seen[key].add(len(data))
            if len(data) in mus:
                seen["mu65"].add(data[64])
        elif key == "inner" and data[:5] == b"rime/" and len(data) >= 64:
            tag = data[:64].rstrip(b"\0").decode().split("/", 2)[2]
            seen["label"].setdefault(tag, set()).add(len(data))
            if tag in CHANGED:
                seen["label65"].add(data[64])
        return real(data)
    return call


fips.shake256, fips.shake128 = record(fips.shake256, "inner"), record(fips.shake128, "xof")
byte = {s.byte: s for s in suites.SUITES.values()}
for number, option, T, N in ((1, 128, 2, 3), (2, 0, 3, 4), (3, 128, 2, 2), (7, 128, 4, 5), (11, 128, 2, 4), (12, 0, 2, 3)):
    suite, tries = suites.suite_of(number + option), 0
    while True:
        world = honest.World(bytes([number, tries]) * 16)
        try:
            seeds, data = world.make_key(suites.params(suite, T, N))
            break
        except core.Abort:
            tries += 1
    record_ = world.confirm(seeds, data)
    shares = {i: keygen.recover(seeds[i], world.description, data) for i in list(seeds)[-T:]}
    if suite.seed_keys:
        shares[N] = world.repair(seeds, record_, N, list(range(1, T + 1)))
    sig = world.sign(shares, b"", b"m")
    print(f"parameter set {number}{' with bound sessions' if option else ''}, {T} of {N}: signed {word(bool(sig))}")
ek, dk = fips.kem_keygen(bytes(32), bytes(32))
fips.kem_decaps(dk, bytes(1568))  # a refused ciphertext calls J
print("inner lengths seen:", sorted(seen["inner"]), sorted(seen["xof"]))
print(f"each is in part 1: {word(seen['inner'] <= inner | mus and seen['xof'] == {34})}; not seen: {sorted((inner | mus) - seen['inner'])}")
print(f"byte 65 of calls for mu {sorted(seen['mu65'])}, under changed labels {sorted(seen['label65'])}: {word(seen['mu65'] == {0} and seen['label65'] == {32, 64})}")
odd = {tag: sorted(sizes - CHANGED[tag]) for tag, sizes in seen["label"].items() if tag in CHANGED and sizes - CHANGED[tag]}
print(f"lengths under changed labels agree with part 1: {word(not odd)} {odd or ''}; labels met: {len(set(seen['label']) & set(CHANGED))} of {len(CHANGED)}")
print("changed labels that no whole run calls:", sorted(set(CHANGED) - set(seen["label"])))
print("labels that are only logged:", sorted(set(seen["label"]) - set(CHANGED)))

print("\nPart 3. Caps on streams, log2 of the share of streams that run short")
lg = lambda x: log2(x.numerator) - log2(x.denominator)


def ball(tau, size):
    room = size - 8 - tau
    mass = [Fr(1)] + [Fr(0)] * room  # mass[r]: r bytes were refused so far
    for i in range(256 - tau, 256):
        no, new = Fr(255 - i, 256), []
        for r in range(room + 1):
            new.append(mass[r] * (1 - no) + (new[r - 1] * no if r else 0))
        mass = new
    return lg(1 - sum(mass))


def matrix(turns):
    no = Fr(2**23 - fips.q, 2**23)
    return lg(sum(comb(turns, r) * no**r * (1 - no)**(turns - r) for r in range(turns - 255, turns + 1)))


BOTH = ((65, 49), (87, 60))
for name, size, turns, levels in (("the crate", 256, 448, BOTH), ("wider Rime", 256, 336, BOTH[:1]), ("least bounds of FIPS 204", 221, 298, BOTH)):
    for level, tau in levels:
        a, b = ball(tau, size), matrix(turns)
        e = max(a, b)
        quantum = [2 * log2(2 ** ((90 + e) / 2 - (128 + d + e) / 2) + 2) + 128 + d + e for d in (40, 64)]
        print(f"{name}, ML-DSA-{level}: SampleInBall at {size} bytes {a:.1f}, RejNTTPoly at {turns} candidates {b:.1f};"
              f" term at Qh = 2^128 {128 + e:.1f}; at Q = 2^128, n = 2^90, D = 2^40 and 2^64 {quantum[0]:.1f}, {quantum[1]:.1f}")
print(f"control, 136 bytes at ML-DSA-87: {ball(60, 136):.1f}")

print("\nPart 4. Factors under adaptive corruption for the released win, in bits: black box, smaller, on lattice terms with bound sessions")
bits = lambda T, N: (log2(sum(comb(N, f) for f in range(T))), log2(comb(N, T - 1) if N > T else N * (N + 1) // 2), log2(comb(N, T - 1)))
for T, N in ((2, 3), (3, 5), (4, 5), (5, 5), (4, 7), (5, 9), (7, 10), (8, 8)):
    print(f"{T} of {N}: " + ", ".join(f"{x:.2f}" for x in bits(T, N)))
for numbers in ((2, 4), (11, 12), (7, 8)):
    rows = {tuple(map(int, line.split()[:2])) for x in numbers for line in byte[x].table.strip().splitlines() if line[0].isdigit()}
    rows = {(T, N) for T, N in rows if N > T or not byte[numbers[0]].seed_keys}
    for name, part in (("N <= 5", {r for r in rows if r[1] <= 5}), ("all rows", rows)):
        print(f"parameter sets {numbers}, {name}: at most " + ", ".join(f"{max(bits(*r)[m] for r in part):.2f}" for m in range(3)))
