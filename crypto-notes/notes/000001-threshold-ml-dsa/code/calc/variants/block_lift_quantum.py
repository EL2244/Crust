"""One block per session against quantum queries: counts of calls, the terms in queries and the points of the centred pick.

Run: python3 block_lift_quantum.py

Part 1 counts what honest code asks of the oracles in one run of a block, in rows 0, 1 and 3, at 128 signers. Part 2 evaluates the terms of
proofs/adaptive-quantum-moulin-unaided.md by the script of that file, first at its printed setting (the control) and then at the counts of Part 1.
Part 3 prices the points of H. Part 4 gives the lengths of the lists that solvers read. Logarithms are base 2. No instance is priced.
"""
import importlib.util
import os
from math import ceil, log2

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("aq", os.path.join(here, "..", "security", "adaptive-quantum-moulin-unaided.py"))
aq = importlib.util.module_from_spec(spec)
spec.loader.exec_module(aq)

P, q, N, S, RATE = 16476570255361, 8380417, 16384, 128, 136
bad = []


def check(text, ok):
    print(("ok    " if ok else "FAIL  ") + text)
    if not ok:
        bad.append(text)


# name: ciphertexts, pairs, attempts, projections, small vectors at Upload, masks at Commit, table draws of 16 bytes, opened values,
# constant streams of the string and their residues, streams and residues under one seed, interval values, public signs
RING = lambda c: (4 * c + 4 + 3 + 2 + 2 + 72, N * (4 * c + 11) + 72 * 1024)
MOD = lambda c: (4 * 64 * 64 * c + 3 * (64 * 65 + 1376 * 64) + 2 * 576 + 64 * (2 * 64 + 2 * 39 + 4 * 39),) * 2
ROWS = {
    "batch of 32 (control)": (176, 192, 32, 3, 11, 9, 154112 + 191935688, 2006912 + 585129, *RING(176), S * 32 * 6 * 2, S * 32 * 6 * 2 * 1024, 24 + 2 * N, 0),
    "row 0": (656, 728, 238, 3, 11, 9, 154112 + 732739040, 5805993 + 4130000, *RING(656), S * 32 * 6 * 2, S * 32 * 6 * 2 * 1024, 24 + 2 * N, 18),
    "row 1": (648, 728, 238, 3, 11, 9, 154112 + 730510816, 5805993 + 4030000, *RING(648), S * 32 * 6 * 2, S * 32 * 6 * 2 * 1024, 24 + 2 * N, 18),
    "row 3": (648, 728, 238, 21, 14, 11, 5062144 + 755928776, 5805993 + 4030000, MOD(648)[0], 256 * MOD(648)[1], S * 128 * 24 * 2, S * 128 * 24 * 2 * 256,
              24 + 2 * 532480, 18),
}


def calls(c, p, na, proj, small, masks, draws, opened, const, constres, seeded, seedres, iv, signs):
    """Streams of one run before the message, streams of one attempt at one party, bytes read, the longest stream and draws with a cap."""
    g = 4 * (small + c + proj + 1 + 2 + p + masks + 2) + 2 + p + 2          # draws under the four keys dk; hw for each pair
    g += 256 * proj + signs + 36 + 3 + 1 + 4 + 4 * S                        # tosses 1 to 3, own and listed commitments
    f = 4 + 4 + 3 + 4 + 8 * na + (S - 1) * (10 + 4 + 2 * 6)                 # keys, pieces, rnd, dithers; pads (round 3 too), tags made and tested
    listed = 9 * S                                                          # nonces, first parts and openings in replies
    run, att = g + f + listed + 31, 4 * (S - 1) + 33
    word = lambda m: 6 * (2 * m + 1024)
    byt = 16 * draws + word(N) * p + 3 * word(opened) + 256 * (c * N // 4 + (proj - 1) * 2 ** 18) + signs * 468025
    byt += (S - 1) * (word(opened) + word(2816 * na) + word(768 * na + 5895) + 15 * 532480 * 3) + 16 * 21 * 2816 * na
    return run, att, byt, word(opened), p + 39 + iv + (S - 1) * 14 + 4 * (S - 1) * na


print("Part 1. One run at 128 signers, at the caps of its row")
n_by = {}
for name, r in ROWS.items():
    run, att, byt, longest, capped = calls(*r)
    const, constres, seeded, seedres = r[8:12]
    names = log2(const + seeded)                                            # key generation reads the seeded matrices with no seed, at constant names
    once = aq.lsum(64 + log2(run + seeded), 60 + log2(S * att + 32), names, 38 + log2(50))
    each = aq.lsum(64 + log2(run + seeded + const), 60 + log2(S * att + 32))
    blocks = aq.lsum(64 + log2(run + (byt + 7 * (constres + seedres)) / RATE), 60 + log2(S * (att + (S - 1) * 27000 / RATE)))
    n_by[name] = (once, each, blocks)
    print(f"{name:22s} streams of a run {log2(run):.1f}, of an attempt {log2(att):.1f}, of the string {log2(const):.2f}, of a seed {log2(seeded):.1f}, of both {names:.2f}; "
          f"bytes {log2(byt):.1f}, longest stream {log2(longest):.2f}; n at the caps {once:.1f} with constants once, {each:.1f} at each call, "
          f"{blocks:.1f} in blocks of 136 bytes; draws with a cap {aq.lsum(64 + log2(capped + seeded), names):.1f}")
    check(f"{name}: fewer than 2^100 draws with a cap", aq.lsum(64 + log2(capped + seeded), names) < 100)
check("control: the batch of 32 stays under the printed n = 2^82", n_by["batch of 32 (control)"][1] < 82)
check("rows 0 and 1 stay under n = 2^82 at each call", max(n_by["row 0"][1], n_by["row 1"][1]) < 82)
check("row 3 stays under n = 2^84 with constants once, and under 2^88 at each call", n_by["row 3"][0] < 84 and n_by["row 3"][1] < 88)
check("all rows stay under n = 2^93 in blocks of 136 bytes", max(v[2] for v in n_by.values()) < 93)
check("seven readings of each matrix in a run add under three bits: under 2^91 streams and 2^96 blocks", log2(7) < 3 and n_by["row 3"][1] + log2(7) < 91 and max(v[2] for v in n_by.values()) + log2(7) < 96)
check("plant: row 3 does not stay under 2^82 at each call", n_by["row 3"][1] > 82)
check("a commitment fits one block of 136 bytes; the 18 streams of signs and the lists 1 to 21 have numbers apart", 128 <= RATE and 21 < 64 and 468025 == 97 * 193 * 25)

print("Part 2. Terms in queries at Q = 2^128, Q_run = 2^64, Q_s = 2^60")
printed = {("17 of 25", 30): (-77.0, -213, -77.0, -63.2), ("17 of 25", 54): (-53.0, -195, -53.0, -37.7), ("128 parties", 30): (-70.0, -213, -70.0, -51.2),
           ("128 parties", 64): (-36.0, -185, -36.0, -15.1), ("no cap Q_ks", 64): (-22.0, -185, -22.0, -14.9)}
sets = {"17 of 25": (25.9, log2(2 * 2 ** 15 + 1)), "128 parties": (38, log2(2 * 2 ** 22 + 1)), "no cap Q_ks": (38, 64)}
for (name, d), want in printed.items():
    ct, ks = sets[name]
    out = {}
    for n in (82, 97, 170):
        t = aq.terms(128, d, n, 64, 60, ct, ks)
        k = aq.terms(128, d, n, 64, 60, ct, ks, kem=ct + 2 + d + 128 - 256)
        static = 2 * aq.lsum(aq.lsum(t["e64"], t["col"] * 0.9992) / 2, t["x64"], t["xpad"], t["xtoss"])
        out[n] = (2 * t["xpair"], 2 * t["xpad"], t["query"], k["query"], t["e32"], static)
        print(f"{name:12s} D=2^{d} n=2^{n}: xpair^2 {out[n][0]:.1f} xpad^2 {out[n][1]:.1f} xtoss^2 {2 * t['xtoss']:.1f} e32 {t['e32']:.1f} col {t['col']:.1f} | "
              f"falls: queries {out[n][2]:.1f}, with a search on ML-KEM {out[n][3]:.1f} | static, beside KEM and PRF {static:.1f}")
    check(f"control: {name}, D = 2^{d} returns the printed row", all(abs(a - b) < 0.06 + 0.5 * (b < -100) for a, b in zip(out[82], want)))
    check(f"{name}, D = 2^{d}: the two sums stay to a tenth at n = 2^97, and the static terms stay under 2^-180",
          abs(out[97][2] - want[2]) < 0.06 and abs(out[97][3] - want[3]) < 0.06 and out[97][5] < -180)
    check(f"plant: {name}, D = 2^{d}: the sum moves at n = 2^170", out[170][2] > want[2] + 1)
for row, snd, fac in (("rows 0 and 1", 130.7, 73.8), ("row 3", 130.3, 73.7)):
    stat = aq.lsum(64 - snd, log2(2.718282) * 2 ** (64 - fac) + aq.lsum(aq.lsum(60, 65, 24) - 3 * log2(P), -127.9), 38 - 174.8, -146)
    print(f"static, {row}: terms with no query and no advantage, one key: {stat:.2f}")
    check(f"{row}: below the classical figure", stat < (-65.6 if snd == 130.7 else -65.4))

print("Part 3. The points of H, at s = 2^249 and Q_s = 2^60")
pair = 1 + 20 + 2 * log2(512 / q)
for name, pairs, want, good in (("plain pick (control)", 768, -5360, True), ("centred row", 640, -4465, True), ("plant: Centre reads all but 64 pairs", 64, None, False)):
    p = 13 + pairs * pair
    rep = aq.lsum((249 + 60 + p) / 2, 249 + 60 + p - 1, 4 + 120 + p)
    print(f"{name}: p {p:.1f}, reprogramming and earlier points {rep:.0f}")
    check(f"{name}: {'inside' if good else 'not inside'} the term 2^-254", (aq.lsum(rep, -325) < -254) == good and (want is None or want - 1 < p < want))
check("control: the printed 2^-2500 at s = 2^300", round((300 + 60 - 5360) / 2) == -2500)

print("Part 4. Lists that solvers read in superposition")
print(f"public signs of one block {18 * 468025} bytes; as a list at 2^52 coins {52 + log2(18 * 468025):.1f} bytes")
for name in ROWS:
    c, r = ROWS[name][0], ROWS[name]
    print(f"{name:22s} residues of the vectors A {log2(4 * c * N * (64 if name == 'row 3' else 1)):.2f}; of one write of trapdoors {log2(r[11]):.2f}; "
          f"table draws that a fall sets for a run {log2(r[6] + 21 * 2816 * r[2]):.2f}")
check("control: the printed 2^25.6 residues for a write and 2^27.6 table draws", round(log2(ROWS["row 0"][11]), 1) == 25.6 and
      ceil(10 * log2(ROWS["batch of 32 (control)"][6] + 21 * 2816 * 32)) == 276)
assert not bad, bad
