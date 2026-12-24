"""Numbers for proofs/atlas-estimates.md: what a verifier of its own changes for public tests, hidden tests and flooding.

Run:  python3 own-verifier.py              prints the figures and checks each of them
      python3 own-verifier.py --controls   lets the commitment see the wrap, keeps the digits of the rounding, allows hints
                                           of three values, takes the pass rates at 128 signers, has each party flood
                                           at variance 1, gives one signer another request, leaves w unrounded, swaps
                                           kept and dropped rules in the toys of 6 and 7 and halves the weight of a
                                           challenge; each check must then fail

1. A toy of a wrap that the commitment does not see. The map is F = p [A | I] modulo q = p W, so F sends W Z^n to zero.
   Five parties draw nonce pieces modulo W and answer with their parts of the key. The verifier accepts z in the window
   [beta, W - beta) if F z - c t = w. A party with no key solves the equation by linear algebra and reduces modulo W.
   In the control F is uniform modulo a prime, and the summed pieces no longer verify.
2. Products of one attempt of the Gyre circuit (gyre/circuit.py). A verifier that takes a second response needs no
   rounding: the comparison mask with its range tests, the digits and the carry go, and a second uniform residue with its
   bits comes for each of the 1,536 coefficients. If it is cut like the first, each coefficient misses the same arc. Masks
   that the signers draw alone save their products too. Both windows keep the exact margin of 196. The second response is
   under q/16 in size, also with 17 masks of size 4, and w is open, so the signature carries it as a hint from -2 to 2 on
   cells of width gamma2, three hints in seven bits. The room for the summed masks ends at the stock bound on the first
   response, and on the second where a hint of size 3 is first needed.
3. The share of attempts that room can save, from the chance that an attempt of unaided Moulin signs (ideas/test-hidden/moulin-unaided.md).
   Packed Moulin signs with chance 0.58, as the row for three signers does, and sends 363 kB (ideas/test-hidden/moulin-packed.md).
   Graupel signs with chance 0.50 (ideas/test-hidden/graupel.md), and the standard's tests pass with chance 0.195 (gyre/circuit.py).
4. Flooding. Each coalition must miss noise of variance 1. With T - 1 corrupt signers each signer adds 1. With an outsider
   that adds a and pools with nobody, and signers that add b each, we need a + b >= 1 and T b >= 1.
5. One round on a seed that all holders share and the outsider lacks: a toy with small matrices, and the bytes on the
   128-bit set of threshold Raccoon (ePrint 2024/184, Table 2: 4 and 5 polynomials of 512 coefficients, a modulus of 49
   bits, 40 bits of w dropped, challenges of weight 19). A reply carries a tag of 32 bytes.
6. The same form with a rule dropped. A corrupt outsider sends two commitments to two disjoint sets, on a nonce that reads
   the message alone. Corrupt holders and the network show the honest signer the commitment plus the image of a short
   vector, on 2^24 challenges: two lists serve, also if the outsider verifies the sum first. Or they replay an honest
   answer from one of 2^10 old sessions in a session on a message that the honest signer never saw. Tags are ideal: the
   toy refuses each changed request or answer by rule. So the three checks on tagged runs test no tag, and show only where
   a tag must stand.
7. A dealer of bits that deals 1/2 on 19 of the 20 bits of a coefficient, beside signers that flip each bit by a coin.
"""
import hashlib
import random
import sys
from bisect import bisect_left
from math import comb, log2

import numpy as np

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print("ok  " if holds else "FAIL", name)
    if not holds:
        failed.append(name)


def toy(trials=20000, rows=3, columns=3, width=64, beta=4, parties=5):
    """Pass rates of honest signers and of a party with no key, and the share of the cell that the window accepts."""
    rng = random.Random(1)
    modulus, scale = (257, 1) if CONTROLS else (4 * width, 4)
    inner = modulus // scale
    matrix = [[rng.randrange(inner) for _ in range(columns)] + [int(i == j) for j in range(rows)] for i in range(rows)]
    image = lambda x: [scale * sum(a * b for a, b in zip(row, x)) % modulus for row in matrix]
    key = [rng.choice((-1, 0, 1)) for _ in range(rows + columns)]
    public = image(key)
    accepts = lambda w, c, z: all(beta <= v < width - beta for v in z) and [(a - c * t) % modulus for a, t in zip(image(z), public)] == w
    honest = forged = 0
    for _ in range(trials):
        pieces = [[rng.randrange(width) for _ in key] for _ in range(parties)]
        w = [sum(part) % modulus for part in zip(*map(image, pieces))]
        c = rng.randint(-beta, beta)
        honest += accepts(w, c, [(sum(part) + c * s) % width for part, s in zip(zip(*pieces), key)])
        w = image([rng.randrange(modulus) for _ in key])
        c = rng.randint(-beta, beta)
        free = [rng.randrange(inner) for _ in range(columns)]
        target = [(a + c * t) % modulus // scale for a, t in zip(w, public)]
        solved = free + [(v - sum(a * b for a, b in zip(row, free))) % inner for v, row in zip(target, matrix)]
        forged += accepts(w, c, [v % width for v in solved])
    return honest / trials, forged / trials, (1 - 2 * beta / width) ** len(key)


honest, forged, share = toy()
print(f"toy: honest signers pass {honest:.3f}, a party with no key {forged:.3f}, share of the cell in the window {share:.3f}")
check("honest signers and a party with no key both pass with the share of the cell", abs(honest - share) < 0.01 and abs(forged - share) < 0.01)

Q, BETA, FIRST, SECOND = 8380417, 196, 1280, 1536
TOTAL, ACCEPT, MEGABYTES = 137077, 0.1853, 3.42  # gyre/circuit.py, and gyre/engine.py at 17 of 25
rounding = (23 + 3 + (0 if CONTROLS else 4) + 24) * SECOND
second_nonce = (23 + 3) * SECOND
left = TOTAL - rounding + second_nonce
passes = (1 - 16 * BETA / Q) ** (FIRST + SECOND)
print(f"Gyre: the rounding takes {rounding} of {TOTAL} products, a second nonce {second_nonce}; {left} are left, {1 - left / TOTAL:.1%} fewer")
print(f"   both responses cut alike pass {passes:.3f}; products a signature {left / passes:,.0f} against {TOTAL / ACCEPT:,.0f};"
      f" MB at 17 of 25: {MEGABYTES * left / TOTAL:.1f} at current rate, {MEGABYTES * left / passes * ACCEPT / TOTAL:.1f} at the new one")
local = left - (10 * FIRST + 5 * SECOND)
print(f"   with local masks {local} are left, {1 - local / TOTAL:.1%} fewer; {local / passes:,.0f} a signature,"
      f" {MEGABYTES * local / passes * ACCEPT / TOTAL:.1f} MB")
check("82,944 products go, 39,936 come, and 31% are saved", (rounding, second_nonce, round(100 * (1 - left / TOTAL))) == (82944, 39936, 31))
check("a signature takes about 270,000 products, or 1.2 MB", round(left / passes, -4) == 270000 and round(MEGABYTES * left / passes * ACCEPT / TOTAL, 1) == 1.2)
check("with local masks 46% are saved, and a signature takes about 210,000 products, or 1.0 MB",
      (round(100 * (1 - local / TOTAL)), round(local / passes, -4), round(MEGABYTES * local / passes * ACCEPT / TOTAL, 1)) == (46, 210000, 1.0))

CELL, REACH = (Q - 1) // 32, 1 if CONTROLS else 2
cell = lambda r: ((r + CELL // 2 - 1) // CELL) % 32
centred = lambda r, m: (r + m // 2) % m - m // 2
residues = np.arange(Q, dtype=np.int64)
hints = lambda masks: max(np.abs(centred(cell(residues) - cell((residues - z) % Q), 32)).max() for z in (BETA - masks - Q // 16, Q // 16 - BETA + masks))
needed = hints(68)
gap = max(np.abs(centred(CELL * ((cell(residues) + h) % 32) - residues, Q)).max() for h in range(-REACH, REACH + 1))
print(f"   hints of size up to {needed} are needed; an accepted gap is at most {gap}; hints take {SECOND * 7 // 3 // 8} bytes for 61,"
      f" and the key {13 * SECOND // 8} more")
check("hints from -2 to 2 reach every cell, and the gap stays under 724,481", needed <= REACH and gap < 724481)
rooms = 2**19 - BETA - 1 - (Q // 16 - BETA), bisect_left(range(1024), True, key=lambda masks: bool(hints(masks) > REACH)) - 1
print(f"   the summed masks may reach {rooms[0]} under the stock bound on z and {rooms[1]} under these hints, or {rooms[0] // 17} and {rooms[1] // 17} for each of 17 signers")
check("masks of size 30 and 11 at 17 signers", [room // 17 for room in rooms] == [30, 11])

rates = {3: 0.58, 17: 0.57, 67: 0.50, 128: 0.35}
print("Moulin, share of attempts that fail, by signers:", ", ".join(f"{t}: {1 - p:.0%}" for t, p in rates.items()))
print(f"   packed Moulin with no failed attempt: {363 * rates[3]:.0f} kB in place of 363")
check("at 17 signers room saves at most 43% of the attempts", round(1 - rates[128 if CONTROLS else 17], 2) == 0.43)
others = {"Graupel": rates[128] if CONTROLS else 0.50, "the standard's tests": rates[128] if CONTROLS else 0.195}
print("   other tests:", ", ".join(f"{name}: {1 - p:.0%}" for name, p in others.items()))
check("half for Graupel and four fifths for the standard's tests", [round(1 - p, 1) for p in others.values()] == [0.5, 0.8])
check("packed Moulin would send about 210 kB", round(363 * rates[128 if CONTROLS else 3], -1) == 210)

total = lambda t: t + 1 if CONTROLS else 2 - 1 / t
saved = {t: log2(t / total(t)) / 2 for t in (3, 17, 1024)}
print("flooding, bits of width that an outsider saves, by signers:", ", ".join(f"{t}: {b:.2f}" for t, b in saved.items()))
check("0.4, 1.6 and 4.5 bits at 3, 17 and 1,024 signers", [round(b, 1) for b in saved.values()] == [0.4, 1.6, 4.5])


def common_seed(runs=200, rows=10, columns=8, parties=8, signers=5, modulus=2**31 - 1, deviation=2**20):
    """Signatures that verify, and the deviation of z over that of one nonce, when the outsider commits first."""
    derive = lambda *label: random.Random(repr(label))
    normal = lambda rng, size: [round(rng.gauss(0, deviation)) for _ in range(size)]
    rng = random.Random(2)
    matrix = [[rng.randrange(modulus) for _ in range(columns)] for _ in range(rows)]
    image = lambda x, noise: [(sum(a * b for a, b in zip(row, x)) + v) % modulus for row, v in zip(matrix, noise)]
    key = [rng.randint(-8, 8) for _ in range(columns)]
    public = image(key, [rng.randint(-8, 8) for _ in range(rows)])
    polynomial = [key] + [[rng.randrange(modulus) for _ in key] for _ in range(signers - 1)]
    share = {i: [sum(p[k] * i**d for d, p in enumerate(polynomial)) % modulus for k in range(columns)] for i in range(1, parties + 1)}
    good, squares = 0, 0
    for run in range(runs):
        chosen = sorted(rng.sample(range(1, parties + 1), signers))
        own = normal(rng, columns)
        posted = image(own, normal(rng, rows))
        z = own[:]
        for i in chosen:
            request = (posted, run + (CONTROLS and i == chosen[-1]), chosen)
            seeded = derive("seed", request)
            nonce = normal(seeded, columns)
            w = [(a + b) % modulus for a, b in zip(posted, image(nonce, normal(seeded, rows)))]
            c = derive("challenge", [v >> 24 for v in w], run).randint(-4, 4)
            weight = 1
            for j in chosen:
                if j != i:
                    weight = weight * j * pow(j - i, -1, modulus) % modulus
                    pad = derive("pair", min(i, j), max(i, j), request)
                    z = [v + (1 if i < j else -1) * pad.randrange(modulus) for v in z]
            z = [v + c * weight * s + (y if i == chosen[0] else 0) for v, s, y in zip(z, share[i], nonce)]
        z = [centred(v, modulus) for v in z]
        rest = [centred(a - b + c * t, modulus) for a, b, t in zip(w, image(z, [0] * rows), public)]
        good += max(map(abs, z + rest)) < 8 * deviation
        squares += sum(v * v for v in z)
    return good / runs, (squares / runs / columns) ** 0.5 / deviation


verified, spread = common_seed()
response, rounded = 4 * 512 * 49 // 8, 5 * 512 * (49 if CONTROLS else 49 - 40) // 8
print(f"common seed: {verified:.0%} verify, deviation of z {spread:.2f} nonces; bytes at 17 signers {response + rounded / 17 + 32:.0f}")
check("all runs verify, at the root of two deviations", verified == 1 and abs(spread - 2**0.5) < 0.05)
check("a signer sends 12.7 kB", round((response + rounded / 17 + 32) / 1e3, 1) == 12.7)

MODULUS, BASE, KEY = 2**61 - 1, 3**30, 987654321
digest = lambda *x: int.from_bytes(hashlib.sha256(repr(x).encode()).digest(), "big")
mapped = lambda y: BASE * y % MODULUS  # the attackers below never invert this map


def outsider_reads_key(whole_request):
    """Two sessions on one message, with two commitments and two disjoint sets. Each shows the sum of nonce and c times the key."""
    sums = []
    for posted, chosen in ((111, (1, 2, 3)), (222, (4, 5, 6))):
        nonce = digest("seed", "message", (posted, chosen) if whole_request else None) % MODULUS
        c = digest("message", (posted + mapped(nonce)) % MODULUS) % 2**24
        sums.append((c, (nonce + c * KEY) % MODULUS))
    (c, z), (d, x) = sums
    return (z - x) * pow(c - d, -1, MODULUS) % MODULUS == KEY


def holders_forge(request_tag, answer_tag, verifies, seed, space=2**24, calls=2**14):
    """The holders know the common seed and see the outsider's commitment. They show the honest signer this commitment plus the
    image of a short vector, so the signer's challenge is the one under which the released sum verifies. The signer answers the
    request that reaches it, if its tag passes. The outsider adds its nonce once, to a reply on its own request if replies are tagged."""
    own = digest("outsider", seed) % MODULUS
    posted = mapped(own)
    common = lambda shown: digest("seed", seed, "message", shown) % MODULUS
    asked = lambda shown: digest("message", (shown + mapped(common(shown))) % MODULUS) % space
    targets = {digest("target", (posted + mapped(shift)) % MODULUS) % space: shift for shift in range(calls)}
    for short in range(1 if request_tag else calls):
        shown = (posted + mapped(short)) % MODULUS if short else posted
        c = asked(shown)
        if c in targets:
            if answer_tag and digest("pair key", shown) != digest("pair key", posted):
                return False
            z = (own + common(shown) + c * KEY + short) % MODULUS
            if verifies and digest("message", (mapped(z) - c * mapped(KEY)) % MODULUS) % space != c:
                return False
            z += targets[c] - common(shown) - short
            return digest("target", (mapped(z) - c * mapped(KEY)) % MODULUS) % space == c
    return False


def replay_forges(tagged, space=2**24, sessions=2**10, calls=2**17):
    """The outsider verifies the sum on the message of its new session, and takes answers with this session's tag alone, if tagged."""
    old = {digest("old", k) % space: k for k in range(sessions)}  # challenges that the honest signer has answered
    own = digest("outsider") % MODULUS
    for shift in range(calls):
        c = digest("target", (mapped(own) + mapped(shift)) % MODULUS) % space
        if c in old:
            answer, tag = c * KEY % MODULUS, digest("pair key", "old", old[c])  # the holders strip the common nonce and the masks
            if tagged and tag != digest("pair key", "new"):
                return False
            z = (own + answer + shift) % MODULUS
            return digest("target", (mapped(z) - c * mapped(KEY)) % MODULUS) % space == c
    return False


space = log2(comb(512, 9 if CONTROLS else 19)) + (9 if CONTROLS else 19)
two = space / 2 + 2
plays = {rules: sum(holders_forge(*rules, seed) for seed in range(10))
         for rules in ((False, False, False), (False, False, True), (True, False, True), (False, True, True))}
print(f"   a nonce on the message alone gives the outsider the key: {outsider_reads_key(False)}; on the whole request: {outsider_reads_key(True)}")
print(f"   holders forge, in ten runs, with no tag and no check: {plays[False, False, False]}; with the check alone: {plays[False, False, True]};"
      f" with tagged requests: {plays[True, False, True]}; with tagged answers: {plays[False, True, True]}")
print(f"   a replayed answer forges with no tag: {replay_forges(False)}; with a tag: {replay_forges(True)}")
print(f"   2^{space:.1f} challenges: two lists take 2^{two:.1f} calls, and one of 2^60 old ones 2^{space - 60:.1f}")
check("the outsider reads the key if the nonce reads the message alone", outsider_reads_key(CONTROLS))
check("it does not if the nonce reads the whole request", not outsider_reads_key(not CONTROLS))
check("holders forge if neither requests nor answers have a tag, whether or not the outsider verifies",
      plays[CONTROLS, False, True] == 10 and plays[False, False, False] == 10)
check("they do not on tagged requests (ideal tags)", plays[not CONTROLS, False, True] == 0)
check("nor on tagged answers (ideal tags)", plays[False, not CONTROLS, True] == 0)
check("a replayed answer forges if answers have no tag", replay_forges(CONTROLS))
check("it does not on tagged answers (ideal tags)", not replay_forges(not CONTROLS))
check("2^133 challenges, and searches of about 2^68 and 2^73 calls", (round(space), round(two), round(space - 60)) == (133, 68, 73))


def values_left(checked, dealt, draws=2000):
    """The values that a coefficient of the nonce takes in the dealer's view, or None if the signers refuse the dealing."""
    if checked and any(b * (b - 1) % Q for b in dealt):
        return None
    rng = random.Random(3)
    flipped = ([(b + r - 2 * b * r) % Q for b, r in zip(dealt, (rng.randrange(2) for _ in dealt))] for _ in range(draws))
    return len({sum(b << i for i, b in enumerate(bits)) % Q for bits in flipped})


halves, bits = [0] + [(Q + 1) // 2] * 19, [1, 0] * 10
print(f"dealt bits: 1/2 on 19 bits leaves {values_left(False, halves)} values in 2,000 draws, true bits {values_left(True, bits)};"
      f" under a check the halves give {values_left(True, halves)}")
check("flips leave two values on dealt halves", values_left(False, bits if CONTROLS else halves) == 2)
check("a check of the bits refuses them and passes true bits", values_left(not CONTROLS, halves) is None and values_left(True, bits) > 1990)
print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
