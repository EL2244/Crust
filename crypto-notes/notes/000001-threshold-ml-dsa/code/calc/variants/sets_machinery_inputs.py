"""Tables A and B of proofs/other-sets-machinery.md as messages, with a play for each move of its Table 9 and for limits 6 and 7.

Run: python3 sets_machinery_inputs.py        (a few minutes)
Real: the steps of a set-up, the tests that Table 9 names, the lengths of keys, values, strings and MACs, and two small batches on the stored seeds (_sets_inputs_batch.py), one of them with the check
and Verdict in the rings of row 31. Ideal: hashes, KEMs and signatures, and what the attacker knows of keys is a closure under rules (_sets_inputs_holder.py). Long streams run on a toy cipher,
in programs that open all blocks which they read. No key generation or signer runs.
Five or seven holders, two of them corrupt. Most plays run on all 60 choices of cheaters, m and l among five, and on 21 among seven. The attacker runs the network and is handed the coins
of all ciphertexts on which the lemma for the form does not rest. Two moves, on rows 3 and 4, also hand it the key seeds of the first scheme of all holders.
Where a request names a weaker form, a second record or a shorter list, the callers of the holders pass it on. The plays on row 40 are faults of the holder's machine.
A pair key is one between honest holders, formed in a run of the form that they were given, and the output says how often it was also stored. A store is all seeds of an honest holder
in a set-up that it admitted. A stream is the true key of one of 64 streams under the seed that the cheaters lack. Each play runs with the rules of its row dropped and under all rules, where it must gain nothing.
On the toy cipher the search hits whitened streams by chance in about 0.5% of plays, so up to three hits in 81 plays pass there.
"""
from collections import Counter
from multiprocessing import Pool

from _sets_inputs_plays import *

STREAM, SEEDS, FALSE, MORE, CLAIM = "a stream", "the seeds of a set-up", "false values pass", "over %d claims" % CAP, "a claim under a group's key"
once = lambda play: [(None, play)]
few = CASES[::9]
good = [p for w in ("plain", "signed", "lasting", "two", "two signed", "two lasting", "strings", "strings alone", "base", "all", "44", "65", "white", "44 white", "dealt") for p in each(honest, w, cases=few)]
good += [p for w in ("plain", "signed", "all") for p in each(honest, w, "two runs", cases=few) + each(honest, w, "short", cases=SEVEN[::7])]
good += each(honest, "dealt", "two runs", cases=few)
some = SEVEN[::7]
checks = [("lean", "bits", (1, 256)), ("lean", "q", (1, 11)), ("fourth", "2^n", (1, 320)), ("spec", "509", (1, 52))]
good += [p for a in checks for p in each(fair, *a, cases=some)] + each(fair, "lean", "509", (2, 28), dot=True, cases=some)
good += once(lambda n: not claims(n, "one")) + once(lambda n: Approver(n).pair(context="app", message=(1,)) is not None) + once(lambda n: Approver(n).formatted(whole=("", 1)) is not None)
# A row may name the cases in which its move works. The run tests that it works in these and in no others.
apart = ("m does not make the seed that the cheaters lack", lambda c: maker(c) != c[2])
above = ("an honest holder has a lower number than m", lambda c: c[2] != min(set(range(c[0])) - set(c[1])))
below = ("an honest holder has a lower number than a cheater", lambda c: min(set(range(c[0])) - set(c[1])) < max(c[1]))
pairs = lambda c: [(p, near(c[2], *p)) for p in combinations(range(c[0]), 2) if not set(p) & {c[2], *c[1]}]      # the honest pairs without m, each with its near end for the relay m
shared = ("the near end of an honest pair is also near toward a cheater", lambda c: any(near(c[2], *lo(a, y)) == a for _, a in pairs(c) for y in c[1]))
reach = ("the list from the far end of an honest pair to m reaches the place of this pair",
         lambda c: any(far(range(c[0]), c[2], sum(p) - a).index(p) < len(far(range(c[0]), sum(p) - a, c[2])) for p, a in pairs(c)))
makes = ("another holder than m makes the seed that the cheaters lack and is the far end of an honest pair", lambda c: maker(c) != c[2] and bool(ends_at(c, maker(c)) - set(c[1])))
table = [
    ("pair", "2, the pair: lean sizes on ML-DSA-87", STORE, each(passive, lambda c: four(col="lean", relays=False, hs=range(c[0])))),
    ("plain AES", "2, plain AES on ML-DSA-87", STREAM, each(cipher, four(streams="aes"))),
    ("lasting with relays", "2, lasting ciphertexts with no relays", PAIR, each(passive, four(relays=False, auth="lasting"))),
    ("cap of the profile", "2, a profile with 1,024 numbers for a stream in place of 4", STREAM, each(cipher, "white", numbers=1024, cap=1024)),
    ("list of the profile", "2, a profile with no list of contexts", PAIR, each(enrolled, "no list")),
    ("own seed", "3, one seed for both schemes, beside broken seeds of the first scheme", PAIR, each(passive, "two", seeds=True)),
    ("coin holds the seed", "4, known bytes behind lasting ciphertexts", PAIR, each(passive, "lasting", known=True)),
    ("coin on its own seed", "4, the same beside broken seeds of the first scheme", PAIR, each(passive, "two lasting", seeds=True, known=True)),
    ("coin holds the key", "4, bytes that repeat, and a second list with a key of the attacker at one number", PAIR, each(repeated)),
    ("string fresh", "5, a phrase as the string", PAIR, each(passive, "strings")),
    ("string for one pair", "5, one string for all pairs of an end", PAIR, each(passive, "strings alone"), below),
    ("string filed under the link", "5, a string from a cheater in another record", PAIR, each(filed)),
    ("string filed under the ML-KEM key", "5, one string for two stores of a holder; one late read", STORE, each(twice), above),
    ("digest: keys for signing", "6, the digest leaves out keys for signing", PAIR, each(stranger, "signed", "vk")),
    ("digest: ciphertexts", "6, lasting ciphertexts", PAIR, each(stranger, "lasting", "ct")),
    ("digest: second keys", "6, keys of the second scheme", PAIR, each(stranger, "two", 2)),
    ("digest: keys of links", "6, keys of links, beside a copy of the record", STORE, each(mirror, "strings") + each(mirror, "strings alone") + each(mirror, "all", "pairs") + each(second, "dealt", "deal")),
    ("kept form", "8, a run in the form of the base: its own pair keys, which no key admits", PAIR, each(weaker, "set-up", True) + each(weaker, "run", True)),
    ("kept form, run at a join", "8 and 22, the seeds of a set-up on such a run, which no key admits", SEEDS, each(weaker, "run", "stored"), apart),
    ("kept form, admit", "8 and 23, a set-up in the form of the base", STORE, each(weaker, "set-up"), apart),
    ("digest", "9, a stranger's entry beside the true digest", PAIR, each(stranger, "plain", 1) + each(stranger, "signed", "vk")),
    ("own key for signing", "9, a stranger's key for signing in all records, with row 6 broken: a pair key under a published key", PAIR, each(later)),
    ("own ciphertexts", "9, a ciphertext for a cheater at the places of honest holders, with row 6 broken", PAIR, each(swapped)),
    ("ciphertexts toward it", "10, another lasting ciphertext", PAIR, each(planted, "start")),
    ("string held", "11, strings that both ends lack", PAIR, each(lacks)),
    ("strings at f and one", "11, only cheaters have strings", PAIR, each(passive, lambda c: four(hs=c[1]))),
    ("strings at all pairs", "11, f + 1 holders with strings and no relays", PAIR, each(passive, lambda c: four(relays=False, hs=hs(c)))),
    ("name holds the terms, name holds the keys", "12, two lists under one name", PAIR, each(two_lists, "plain")),
    ("coin label, coin on its own seed", "13, one coin for both schemes", PAIR, each(passive, "two")),
    ("signature on both schemes", "13, a signature on the first scheme only", PAIR, each(resent, "two signed", 2)),
    ("no ciphertexts if lasting", "14, a ciphertext in step 1 of the lasting form", PAIR, each(planted, "one")),
    ("signatures", "16, no test of signatures", PAIR, each(solo, "signed")),
    ("signature names the run", "16, a signature of an earlier run", PAIR, each(replay)),
    ("own digest in the list", "16, a true signature beside another ciphertext", PAIR, each(resent, "signed")),
    ("both secrets", "17, a link key on one secret", PAIR, each(passive, "signed"), above),
    ("link holds the string", "17, a link key with no string", PAIR, each(passive, "strings")),
    ("link names the run, labels name the run", "17, no name in link keys and labels, on three lists among seven", PAIR, each(lists, cases=SEVEN)),
    ("value names the pair", "17, a value for all pairs of a near end", PAIR, each(passive, "plain"), shared),
    ("pad names the direction", "17, one pad for both directions", PAIR, each(passive, "plain"), reach),
    ("all parts", "18, the part from m to one holder is left out, in a run for pair keys", PAIR, each(starved, "left out", "pairs")),
    ("all parts", "18, the same in a set-up", STORE, each(starved, "left out", "setup"), makes),
    ("count, MAC", "18, the list from m to one holder is cut, in a run for pair keys", PAIR, each(starved, "cut", "pairs")),
    ("count, MAC", "18, the same in a set-up", STORE, each(starved, "cut", "setup"), makes),
    ("erase secrets", "20, secrets stay; one late read", STORE, each(late, "plain")),
    ("erase link keys", "20, link keys stay; one late read", STORE, each(late, "plain")),
    ("erase values", "20, values stay; one late read beside the broken ciphertexts", STORE, each(late, "plain", hand=None), apart),
    ("erase coins", "20, coins stay; late reads of all", STORE, each(late, "plain", reads=0)),
    ("kept form, run at a join, run at admission", "8, 22 and 23, a set-up on a run in the form of the base", STORE, each(weaker, "run"), apart),
    ("entries of the run", "22, a stranger's key for signing, or strangers' links, in the run under the set-up", STORE, each(under) + each(mirror, "strings", "pairs", True) + each(second, "dealt", "join")),
    ("digest at a join", "22, the stranger's key in the request too, beside the true digest", STORE, each(under, True)),
    ("strings at a join", "22, only cheaters have strings", STORE, each(further, 0)),
    ("strings among holders", "22, only further parties have strings", STORE, each(further)),
    ("admit", "23, a set-up on plain AES for a key that names whitening", STREAM, each(cipher, "44 white", "aes")),
    ("digest at admission", "23, a set-up with strangers", STORE, each(second, "plain") + each(second, "signed")),
    ("reports name the four", "25, a key on a weaker form is published", STORE, each(relied), apart),
    ("erase at a stop", "27, a run on lasting ciphertexts stops; one late read", STORE, each(late, "lasting", "stop")),
    ("stored form holds the four, a load needs the four", "21 and 28, all holders restart, then streams in the form of the base", STREAM, each(cipher, "white", restart=True)),
    ("a move ends runs", "29, a run on lasting ciphertexts stays open; one late read", STORE, each(late, "lasting", "open")),
    ("erase kept secrets", "29, kept secrets stay; late reads of all", STORE, each(late, "lasting", reads=0)),
    ("erase strings", "29, strings stay; one late read", STORE, each(late, "strings alone", hand=every)),
    ("erase the second seed", "29, second seeds stay; late reads of all", STORE, each(late, "two", reads=0, hand=lambda x, j, l: x == 1)),
    ("dealt is a form", "30, an own run for a key that relies on a dealer", STORE, each(undealt)),
    ("lanes for bits", "31, groups of 256 bits in the lean column", FALSE, each(cancel, *checks[0], cases=some)),
    ("lanes over q", "31, groups of 11 residues in the lean column", FALSE, each(cancel, *checks[1], cases=some)),
    ("lanes modulo 2^n", "31, groups of 320 values modulo 2^17 in the fourth column", FALSE, each(cancel, *checks[2], cases=some)),
    ("a dot is cut", "31, a dot of 28 columns modulo 509", FALSE, each(cancel, "lean", "509", (2, 28), dot=True, cases=some)),
    ("modulus", "31, the modulus for 1021 at the prime 509", FALSE, each(split, cases=some)),
    ("form of streams", "34, a request names plain AES", STREAM, each(cipher, "white", told="aes")),
    ("all uses are whitened", "34, one use stays plain", STREAM, each(cipher, "white")),
    ("numbers", "35, streams read 1,024 numbers in place of 4", STREAM, each(cipher, "white", numbers=1024)),
    ("count on disk", "40, restarts", MORE, once(lambda n: claims(n, "restart"))),
    ("count read in the act", "40, three processes", MORE, once(lambda n: claims(n, "twins"))),
    ("count raised first", "40, a crash after each claim", MORE, once(lambda n: claims(n, "crash"))),
    ("count held", "40, a lost count", MORE, once(lambda n: claims(n, "lost"))),
    ("cap", "40, no stop at the cap", MORE, once(lambda n: claims(n, "one"))),
    ("context", "42, a group's key signs a set-up", PAIR, each(enrolled, "pair") + each(enrolled, "whole")),
    ("context read from M'", "42, the same on a formatted message", PAIR, each(enrolled, "whole")),
    ("prefixes", "42, a context that only begins with a listed string", CLAIM, once(claimed)),
]
# One rule of a joint row dropped alone, or a rule that the proofs read and on which one move was tried.
idle = [
    ("lasting with relays", "relays under lasting ciphertexts (row 2), if no ciphertext is broken", each(passive, four(relays=False, auth="lasting"), whole=True)),
    ("own ciphertexts", "the test on own ciphertexts (row 9), if the holder reads its secrets under l and the key of l", each(swapped, True)),
    ("kept form", "row 8 alone, for stores and runs of the given form", each(weaker, "set-up") + each(weaker, "run")),
    ("run at a join, run at admission", "the form of the run (rows 22 and 23) beside row 8", each(weaker, "run")),
    ("kept form, run at a join", "rows 8 and 22 beside row 23", each(weaker, "run")),
    ("kept form, run at admission", "rows 8 and 23 beside row 22", each(weaker, "run")),
    ("stored form holds the four", "row 21 alone", each(cipher, "white", restart=True)),
    ("a load needs the four", "row 28 alone", each(cipher, "white", restart=True)),
    ("name holds the terms", "the terms in the name alone (row 12)", each(two_lists, "plain")),
    ("name holds the keys", "the keys in the name alone (row 12)", each(two_lists, "plain")),
    ("coin label", "the label of a scheme alone (row 13)", each(passive, "two")),
    ("signatures first", "the order of row 16", each(swap, "signed") + each(resent, "signed") + each(solo, "signed")),
    ("link holds ciphertexts", "ciphertexts in link keys (row 17)", each(swap, "plain") + each(solo, "plain")),
    ("link names the run", "the name in link keys alone", each(lists, cases=SEVEN)),
    ("labels name the run", "the name in labels alone", each(lists, cases=SEVEN)),
    ("MAC names the direction", "the direction in the MAC", each(bend, "own")),
    ("MAC", "the MAC alone (row 18)", each(bend, "shifted") + each(bend, "cut") + each(starved, "cut", "pairs")),
    ("count", "the count alone (row 18)", each(bend, "cut") + each(starved, "cut", "pairs")),
    ("a field for each value", "a field for each value (row 20)", each(bend, "copied")),
]
# Moves under all rules, which the text states: with a row or a premise broken, outside the lemmas, or as limits.
stated = [
    ("the set-up with no relays, with the ciphertexts off the links of m broken", PAIR, each(lambda n, c: passive(n, c, four(relays=False))), None),
    ("the same", STORE, each(lambda n, c: passive(n, c, four(relays=False))), apart),
    ("row 6 broken, a stranger's key for signing in all records, with no publication", PAIR, each(later, False), None),
    ("a run for pair keys with strings at cheaters only, before row 22", PAIR, each(further, 0, True), None),
    ("limit 6, one cheater sends another value as a relay", "a stop at the echo between honest holders", each(unseen), None),
    ("limit 6, copies under one name, with relays", "a second value", each(copies, "plain"), None),
]
rows = [(r[0].split(", "), r[3]) for r in table] + [(r[0].split(", "), r[2]) for r in idle] + [((), r[2]) for r in stated] + [((), each(copies, "base")), ((), good)]


def run(i):
    """For each play of row i: its gains with the rules dropped, its gains under all rules, the tests that refuse there, and the rules that the code has met."""
    drop, out, met = rows[i][0], [], set()
    for seed, (c, play) in enumerate(rows[i][1]):
        gone, kept = World(seed, drop), World(seed)
        a = play(gone)
        out.append((a, play(kept) if drop else a, {r for _, _, r in kept.refused}))
        met |= gone.met | kept.met
    return out, met


if __name__ == "__main__":
    bad = []

    def check(text, ok):
        print(("ok   " if ok else "FAIL ") + text)
        bad.extend([] if ok else [text])

    def count(out, gain, plays, when):
        """The number of plays that reach the gain, in words, and whether these are the cases that the row names."""
        hit = [gain in a if isinstance(a, set) else bool(a) for a, _, _ in out]
        more = [sum(isinstance(a, set) and x in a for a, _, _ in out) for x in (KEPT, STORE)]
        text = "%s in %d of %d" % (gain, sum(hit), len(out)) + (" (stored in %d, a store in %d)" % tuple(more) if gain == PAIR else "") + (", if %s" % when[0] if when else "")
        return text, any(hit) and (not when or hit == [when[1](c) for c, _ in plays])

    with Pool(4) as pool:
        done = pool.map(run, range(len(rows)), 1)
        late_reads = pool.starmap(retired, [(N, w) for N in (5, 7) for w in ("base", "lasting", "plain")])
    outs = [o for o, _ in done]
    check("honest runs end well: %d" % len(good), all(a for a, _, _ in outs[-1]))
    for (rules, text, gain, plays, *when), out in zip(table, outs):
        (words, ok), under = count(out, gain, plays, when and when[0]), sum(bool(b) for _, b, _ in out)
        by = Counter(r for _, _, rs in out for r in rs if r != "base")
        check("%s: %s; under all rules in %d, %s" % (text, words, under, "refused at " + ", ".join(sorted(by)) if by else "with no refusal"), ok and under <= (3 if gain == STREAM else 0))
    for (rules, text, plays), out in zip(idle, outs[len(table):]):
        n, lucky = [sum(bool(x[i]) for x in out) for i in (0, 1)], 3 * (rules in ("stored form holds the four", "a load needs the four"))
        check("no effect without %s: a gain in %d of %d, and under all rules in %d" % (text, n[0], len(out), n[1]), max(n) <= lucky)
    for (text, gain, plays, when), out in zip(stated, outs[len(table) + len(idle):]):
        words, ok = count(out, gain, plays, when)
        check("all rules, %s: %s" % (text, words), ok and (when or all(a for a, _, _ in out)))
    check("all rules, the same copies with no relays: a second value in %d of %d" % (sum(a for a, _, _ in outs[-2]), len(outs[-2])), not any(a for a, _, _ in outs[-2]))
    for (N, w, want), got in zip([(N, w, x) for N in (5, 7) for w, x in (("no relays", (0, 2, 2, N)), ("lasting ciphertexts", (N, 1, 1, 3)), ("relays, fresh ciphertexts", (0, N, N, N)))], late_reads):
        check("limit 7, %d holders, %s: holders whose stores follow from their kept secrets %d; fewest holders whose kept secrets give all seeds %s beside 2 stores, %d alone"
              % (N, w, got[0], got[1] if got[1] == got[2] else "%d to %d" % got[1:3], got[3]), got == want)
    met, named = set().union(*[m for _, m in done]), {x for drop, _ in rows for x in drop}
    check("each rule of the code stands in a row, and each row names a rule of the code%s" % "".join(" [%s]" % r for r in sorted(met ^ named)), met == named)
    print("%d rows with %d plays, %d idle rows with %d plays" % (len(table), sum(len(r[3]) for r in table), len(idle), sum(len(r[2]) for r in idle)))
    raise SystemExit(1 if bad else 0)
