"""The forms of wider Rime that have no code, with parties that take messages: honest runs for a stock verifier, and the moves of Table 5 on the named tests of Tables A to C in proofs/rime-wider.md.

Run: python3 rime_wider_inputs.py     (about six minutes)
A play must fail under all rules and work with the rules of its line dropped. The list ADMITTED runs moves again on rows and sets that all tests admit, where they must fail on a certified key.
"The key" means a forgery, on a message that nobody approved, that a stock verifier took. The game hands out the estimates of honest parties, as in section 4.4.
Real: the sizes of ML-DSA-65, its verifier, the widths of keys, nonces and masks, the table for four honest signers, and Sample for pieces and noises.
Ideal or stood in for: ML-KEM, identity signatures and links; rounded normals for nonces and pads; numbers of Rime's test that are picked; the key check of the ramp, in floats, on all rows, and on one set at 3 of 67.
"""
import os
import re
import sys
os.environ.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
from _inputs_kit import controls
from _rime_wider_plays import *
checks = []


def say(text, ok):
    """A line with several plays passes only if all of them work."""
    count = re.search(r": (\d+) of (\d+), and", text)
    checks.append(bool(ok) and (not count or count[1] == count[2]))
    print("ok  " if checks[-1] else "FAIL", text, flush=True)


def honest(name, r, count, only=None):
    def run(net):
        K, sets = Key(net, r, only=only), only or every(r["N"], r["T"])
        for n in range(count * K.up):
            S, msg = sets[-1 - n * (len(sets) // count)], b"message %d" % n
            K.approve(msg, S if r["named"] else None)
            if not K.signs(S, msg, 60):
                return False
        print("     %s: Z = 2^%.1f, signatures on %d messages verify" % (name, np.log2(float(denominator(r))), count), flush=True)
        return K.up and not net.refused and not net.wrong and not (net.rate and off_rate(net))
    return run


def empty_groups(net):
    """At N = T + 1 a triple holds no piece. A cheater forms the noise of an honest triple, the hidden sum keeps its variance, and the key signs."""
    r = fitted(4, 5, 1, 0.5, [(every(5, 2), 2), (every(5, 3), 1)], 115_000_000, 8, own(60, 350))
    K = Key(net, r, (1,))
    j = next(j for j, (G, _, _) in enumerate(draws(r)) if G == (3, 4, 5))
    x = K.p[1].noise(r, K.p[1].held, K.g["salt"], j)
    same = listing(freeze(r))[0] == listing(freeze(r | dict(classes=r["classes"][:1])))[0]
    if not (any(G == (3, 4, 5) and (x == y).all() for G, _, y in K.bare()) and same and K.signs((2, 3, 4, 5))):
        return False
    print("     4 of 5 with triples: the noise of an honest triple is public, and the hidden sum keeps its variance without the triples in the count")
    return True


def family(entry): return fitted(3, 5, 1, 1, [], 155_000_000, 8, own(75, 400), (entry,) + every(5, 3)[1:])
def lacking(r): return lambda net: Key(net, r, (1,)).up and lack(r, r["T"] - r["f"]) > 2**-60
def off(bits): return R10 | dict(test=("matched", (207 << 50) + (4950 << 50 - bits), 5000 << 50) + MATCHED[3:])
def narrow(classes): return average(row("ramp", 3, 5, 1, units("ramp", 0.34), classes, 155_000_000, 6, own(200, 600)), (5,), 0, 1)


TWO, PART = R5 | dict(test=MATCHED), R10 | dict(classes=((tuple(G for G in every(10, 3) if G[2] > 7), R10["classes"][0][1]),))
EMPTY = fitted(7, 10, 3, 1, [], 66_500_000, 10, own(42, 250)) | dict(beta=R10["beta"])      # no groups, and pieces so narrow that a whole share passes the key check
DOUBLE = R10 | dict(test=("matched", 414) + MATCHED[2:])
BY_SIZE = G10 | dict(test=own(200, 900), classes=((((3, 4, 5, 6, 7),), units("groups", 1.25)), (every(10, 5) * 4, units("groups", 2100))))
OPEN_PAIR = fitted(3, 5, 1, 1, [], 155_000_000, 8, own(80, 400), tuple(u for u in every(5, 3) if u not in ((2, 3, 4), (2, 3, 5))))
COVERED = R10 | dict(beta=None, sets=tuple(u for u in every(10, 4) if u[0] <= 3))
PAIRS = row("groups", 2, 3, 1, units("groups", 2), [(every(3, 2) * 600, units("groups", 2))], 228_000_000, 6, own(60, 400))
G6 = spread(3, 6, 6, every(6, 2), 160_000_000, 8, own(80, 500))
WIDER, WIDE9, FAR = noisy(G10, 3) | dict(test=own(140, 900)), noisy(R9, 256) | dict(test=own(130, 900)), (65, 66, 67)
HONEST = [honest("3 of 5, ramp, own test", R5, 10), honest("the same, bare, PRF", R5 | dict(bare=True, prf=True), 10), honest("7 of 10, ramp, own test", OWN10, 10),
          honest("7 of 10, table, bare", R10 | dict(bare=True), 10), honest("7 of 10, table, PRF, approval of S", R10 | dict(prf=True, named=True), 10),
          honest("7 of 10, pairs and triples, table", BOTH, 10), honest("5 of 9, groups of five, own test", R9, 10), honest("7 of 13, family of 200, own test", WIDE, 10), honest("3 of 10, groups, bare, PRF", G10 | dict(bare=True, prf=True), 10),
          honest("3 of 10, two classes", TWICE, 10), honest("2 of 100", G100, 10), honest("3 of 67, one set", G67, 1, only=[FAR]), empty_groups]
TWO_ROWS, APART = [cancel(G10, WIDER), cancel(R9, WIDE9)], [cancel(G10, WIDER, True), cancel(R9, WIDE9, True)]
RELABEL = [relabelled(spread(7, 10, 6, every(10, 2), 160_000_000, 8, own(80, 500))), relabelled(WIDER)]
PLACES = ("description in the view", "description in the entries", "description in the hashes", "description in the identifier", "digest in the record")
STREAM = ("group in the noise key", "labels of a noise key", "second hash", "label of a piece key")
def but(rules, kept=None): return ", ".join(x for x in rules if x != kept)
TABLE = [
    ("N above T", "N above T: a signature across two sessions at 2 of 2", [split(row("groups", 2, 2, 1, units("groups", 1), [], 228_000_000, 6, own(50, 350)), (), (1, 2))]),
    ("all sets with groups", "all sets with group estimates: the key", [holds_all(G6 | dict(sets=every(6, 4)[:-1]), (1, 2))]),
    ("size of a holder set", "size of a holder set: one set cannot sign, and another can", [stalls(family((1, 2)), (3, 4, 5), other=(1, 3, 4))]),
    ("distinct holders", "distinct holders: the same", [stalls(family((1, 2, 2)), (3, 4, 5), other=(1, 3, 4))]),
    ("range of holders", "range of holders: the same", [stalls(family((1, 2, 6)), (3, 4, 5), other=(1, 3, 4))]),
    ("width in part 1", "Lemma 1(c) in the first part: the key", [average(noisy(G10, 1 / 6400, 1), (1, 2), 0)]),
    ("width in part 2", "Lemma 1(c) in the second part: the key", [average(noisy(G10, 1, 1 / 270), (1, 2), 1)]),
    ("repeats count", "draws count with repeats: the key", [average(PAIRS, (1,), 1)]),
    ("hidden sum in part 1", "hidden sum in the first part: the key", [average(noisy(R10, 1 / 8000, 1), (1, 2, 3), 0, 4)]),
    ("hidden sum in part 2", "hidden sum in the second part: the key", [average(noisy(R10, 1, 1 / 320), (1, 2, 3), 1, 4)]),
    ("hidden piece of each pair", "a hidden piece for each pair: a signature across two sessions", [split(OPEN_PAIR, (1,), (1, 2, 3))]),
    ("hidden sum in part 1, hidden sum in part 2, hidden piece of each pair", "the listing, on a family that the cheaters cover: the key", [holds_all(COVERED, (1, 2, 3))]),
    ("count of honest signers", "count of honest signers: a certified key with a lack above 2^-60", [lacking(TWO), lacking(TWO | dict(test=MATCHED[:4] + (1, 10)))]),
    ("mean of the table", "mean of the table, at twice its B and at a B off by 2^-30: the same", [lacking(DOUBLE), lacking(off(30))]),
    ("each holder set once", "one set decides only if each holder set stands once: the key",
     [repeated(6, 7, (3, 4), [(every(7, 2), 60)], 77_000_000, MATCHED), repeated(3, 5, (2,), [(every(5, 3), 60)], 155_000_000, own(75, 400))]),
    ("range of groups", "range of groups: the key", [outsider]),
    ("groups on a ramp", "groups on a ramp, under a test at one set: the key", [narrow([(every(4, 3), (64, 64))]), narrow([(every(4, 3), (64, 64)), (tuple(G for G in every(5, 3) if 5 in G), units("ramp", 100))])]),
    ("groups on a ramp, draw by draw", "the same with the classes of ShareAndRest on 85 of 120 triples: the key, from the subtracted sums", [subtracted(PART)]),
    ("draw by draw", "the rest draw by draw, on an empty list of groups: the same", [subtracted(EMPTY)]),
    ("variance of the class", "variance of the class: the key", [average(BY_SIZE, (1, 2), 1)]),
    ("counts in the digest", "counts in the digest: the key", [border()]),
    ("lengths in the digest", "lengths in the digest: the key", [joined()]),
    ("key in use", "the key in use at a verifier: another certified key", [other_key]),
    ("one list of places", "one list of places: the key", [cancel(TWICE)]),
    ("one list of places, group in the noise key", "the same with other groups and equal seeds: the key", [cancel(TURNED, cheat=equal_seeds)]),
    ("digest of the row, digest in the record", "digest of the row, at the start and in the record: the key, at 3 of 10 and on a ramp at 5 of 9", TWO_ROWS),
    ("lists in the digest", "lists in the digest: the hidden piece is narrowed", [more_noises]),
    ("F in the digest", "form of F in the digest: a certified key that cannot sign", [stalls(R5, (1, 2, 3), rows={4: R5 | dict(prf=True), 5: R5 | dict(prf=True)})]),
    (but(PLACES), "description in view, entries, hashes and identifier, and the digest in the record: the same, on two descriptions", APART),
    (but(PLACES[3:]), "description and digest in the string of step 8, at a verifier of a second description: a certificate passes for another row", RELABEL),
    ("all certify", "N signatures at a verifier: a record on the key in use with another t0", [planted_record]),
    ("coins open", "coins open their digests: 12 chosen bits of rho", [chosen_rho]),
    ("pair in the key of masks", "pair in the key of masks: the first part of the hidden piece modulo 3", [middle(G10, (3, 4, 5))]),
    ("width of names", "width of names in keys: the same at 3 of 67", [middle(G67, FAR, [FAR])]),
    (but(STREAM), "name, labels and second hash of a noise key, and the label of a piece key, with a PRF: the key", [same_stream]),
    ("bare: test", "bare: the test of the digest: the key", [plant("image"), plant("fraction")]),
    ("bare: image", "bare: the image in the digest: the key", [plant("image")]),
    ("bare: fraction", "bare: the fraction in the digest: the key", [plant("fraction")]),
    ("bare: place", "bare: the place in the digest: a key certified on a copy of an honest digest", [copied]),
    ("width of sets", "width of sets: two honest parties of 100 cannot sign", [stalls(G100, (70, 90))]),
    ("range of S", "range of S: the first part of the hidden piece modulo 2", [stranger((1, 4, 11))]),
    ("range of S", "range of S on a ramp: c times the hidden pieces of a lone honest signer, modulo 1 within 1/32", [alone((1, 2, 3, 4, 11, 12, 13))]),
    ("set of the approval", "the set of the approval: approvals for four sets pool", [pooled(True)]),
    ("approval holds a set", "the approval holds a set: approvals with none serve", [pooled(False)]),
    ("heads of replies", "heads of replies: an honest party is named", [late]),
    ("links of replies", "links of replies: the same", [posed]),
    ("D in e", "D in e: the shift stays in accepted nonces", [shifted]),
    ("a coin for each bit", "a coin for each bit of e: a refused attempt is released", [refused_release]),
]
IDLE = [
    ("commitment in the digest", "the form of the commitment in the digest", [lambda net: Key(net, R5, rows={4: R5 | dict(bare=True), 5: R5 | dict(bare=True)}).up]),
    ("digest of the row", "the digest of the row at the start alone", TWO_ROWS),
    ("digest in the record", "the digest in the record alone", TWO_ROWS + RELABEL),
    ("description in the identifier", "the description in the string of step 8 alone", RELABEL),
    *((but(PLACES, x), "four places of description and digest, with this one kept: " + x, APART) for x in PLACES),
    ("group in the noise key", "the group in the noise key alone", [cancel(TURNED, cheat=equal_seeds)]),
    ("one list of places", "one list of places alone, on other groups", [cancel(TURNED, cheat=equal_seeds)]),
    *((but(STREAM, x), "three rules on keys of F, with this one kept: " + x, [same_stream]) for x in STREAM),
    ("groups on a ramp", "the test on groups alone, for the subtracted sums", [subtracted(PART | dict(test=own(80, 250), K=10))]),
    ("place in the own key", "the place in the own key", [one_nonce]),
    ("bare: fresh bytes", "bare: the fresh bytes", [guessed]),
    ("bare: range", "bare: the range", [stalls(R10 | dict(bare=True), S7, (1, 2), cheat=above_q)]),
    ("places of coins", "places of coins", [skewed]),
    ("top of e", "the refusal at the top of e", [skewed]),
]
ADMITTED = [
    ("a signature across two sessions", [split(spread(2, 3, 2, every(3, 2), 228_000_000, 6, own(60, 400)), (), (1, 2)), split(R5, (1,), (1, 2, 3))]),
    ("the key from the pieces of the cheaters", [holds_all(G6, (1, 2)), holds_all(R10, (1, 2, 3))]),
    ("a set that cannot sign", [stalls(family((1, 2, 3)), (3, 4, 5)), stalls(R5, (1, 2, 3))]),
    ("the key from the mean of the estimates", [average(G10, (1, 2), 0), average(G10, (1, 2), 1), average(R10, (1, 2, 3), 0, 4), average(R10, (1, 2, 3), 1, 4), average(R5, (5,), 0, 1)]),
    ("a lack above 2^-60", [lambda net: Key(net, R10, (1, 2, 3)).up and lack(R10, 4) > 2**-60]),
    ("the key from the subtracted sums", [subtracted(R10)]),
    ("a residue or a fraction from one response", [stranger((1, 4, 5)), alone(S7)]),
]
controls(say, TABLE, IDLE, HONEST, World)
for text, plays in ADMITTED:
    nets = [World(i) for i in range(len(plays))]
    worked = sum(bool(p(n)) for p, n in zip(plays, nets))
    say("on rows and sets that all tests admit, %s: %d of %d" % (text, worked, len(plays)), not worked and all(n.keys[0].up and not n.refused for n in nets))
say("under all rules the row with an empty list of groups certifies a key that signs", Key(World(), EMPTY, (8, 9, 10)).signs(S7))
say("lack of the table of four at 1 and 2 honest signers: 2^%.1f and 2^%.1f; at 4, 2^%.1f at twice its B, 2^%.1f at a B off by 2^-30, and under 2^-70 at a B off by 2^-45" % (
    np.log2(lack(TWO, 1)), np.log2(lack(TWO, 2)), np.log2(lack(DOUBLE, 4)), np.log2(lack(off(30), 4))), max(lack(TWO, 4), lack(off(45), 4), lack(off(45), 7)) < 2**-70)
Z = 2**251 + 1
chance = [np.prod([x / 2**64 for m, x in enumerate(thresholds(Z, 258, more)) if Z // 2 >> m & 1]) for more in (0, 218)]
say("the chance at e = Z/2 for Z = 2^251: %.3f with 256 bits, %.3f with 474" % tuple(chance), abs(chance[1] - np.exp(-0.5)) < 1e-9 < abs(chance[0] - chance[1]))
left = [2**88 // (568_700_000 * (lcm(*range(1, m + 1)) * 1024 // 6)**2) for m in (16, 17)]
say("2^88 // nom on a ramp, scaled from 3 of 10: %d at min(g, T) = 16 and %d at 17" % tuple(left), left[0] > left[1] == 0)
D, g = lcm(*range(1, 18)) * 1024, np.random.default_rng(0)
usual, long = np.rint(g.normal(size=2816) * np.repeat([57.5, 47.1], [1280, 1536])).astype(np.int64), g.integers(-512, 512, 2816)
passed = [rime_check(x, D, more) for more in (0, 2 * (D - 1).bit_length()) for x in (usual, long)]
say("Rime's key check at 17, on a rest of the usual length and on one that fills the range: %s and %s with no n_D, %s and %s with it" % tuple("passes" if x else "refuses" for x in passed), passed == [True, True, True, False])
print("%d of %d checks passed" % (sum(checks), len(checks)))
sys.exit(not all(checks))
