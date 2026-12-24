"""A toy of Rime's renewal for committees fixed at key generation. Its parties take messages and make the tests of Tables A and B of proofs/rime-variants.md, but for those that _rime_fixed.py names.

Run: python3 rime_fixed_inputs.py   (about three minutes)
Honest chains sign for a stock verifier in each generation. Each play must fail under all rules and work with the rule of its row dropped. Each row has three seeds.
Plays run on one coefficient, and the key means that the view fixes it. The rows on the key also run once at full size, where the adversary forms s_1 from bytes.
"""
import sys

from _inputs_kit import controls
from _rime_fixed_plays import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def life(n, messages=0, **key):
    """A chain with exactly T helpers, restarts before and inside each resharing, a repair in each generation and old parties that retire. Gives the groups and counts of signatures."""
    c, count = [born(n, **key)], np.zeros(3, int)
    pk = n.full and pk_encode(c[0].data["public"]["rho"], power2round(c[0].desk.whole(c[0].data["public"])[0])[0])
    while True:
        g = c[-1]
        T, N = g.d.T, g.d.N
        if not (g.ok and true(g) and repair(n, g, N - 1, range(T))):
            return
        for m in range(messages):
            msg = b"message %d" % m
            sig = signs(n, g, tuple(sorted((m + 2 * k) % N for k in range(T))), msg)
            count += stock_verify(PS, pk, b"c", msg, sig), stock_verify(PS, pk, b"c", msg + b"!", sig), g.d.gen > 0 and m == 0 and bool(signs(n, g, tuple(range(T)), msg, False))
        for x in good(g):
            x.proc[g.gid].expose()
        if g.d.last:
            return c, count
        for x in g.dev:
            x.restart(), x.recover(data=g.data)
        c.append(renew(n, g, who=range(N - T, N), cut=("pass", "entries", "certify")[len(c) % 3]))
        if not retired(g, c[-1]) or lost(g, c[-1]):
            return


for T, N, ngen, messages in ((3, 5, 2, 12), (3, 5, 4, 6), (4, 7, 2, 4)):
    n, m = Scene(ngen, full=True), Scene(ngen)
    (_, (ok, changed, bare)), w = life(n, messages, T=T, N=N, ngen=ngen), m.width(life(m, T=T, N=N, ngen=ngen)[0][0].s1[0])
    check("%d of %d, %d generations: %d of %d verify, %d on a changed message, %d from Combine with no dif; width left %.2f" % (T, N, ngen, ok, messages * ngen, changed, bare, w),
          ok == messages * ngen and not changed + bare and not n.refused + m.refused and w > 7.169)

three = lambda play, *a, **k: [lambda n: play(n, *a, **k)] * 3
K, W, F, L, B = "the key", "a narrow piece", "a false value is certified", "the key is lost", "b leaves beside a failed check"
TABLE = (
    ("majority", "N of 2T - 1 or more, at 4 of 5: " + W, three(forked, 4, 3, (2, 3, 4))), ("sized row", "a row for this N_gen: " + W, three(long_chain, ngen=3)),
    ("sized row, estimates", "the same and estimates, on stock pieces: " + W, three(long_chain, ngen=2, suite=11)), ("keygen at 0, layout", "key generation at 0 and the layout in Check: " + L, three(ended, "born")),
    ("summary at keygen", "summaries in key generation: " + F, three(listed, "keygen")), ("identifiers", "identifiers in Load, in key generation with one cheater: T honest helpers fail to repair", three(unlisted)),
    ("identifiers, identifier at certify", "identifiers in Load and at Certification, then a repair: " + W, three(false_identifier)),
    ("stored first", "data are stored before an acknowledgement, and devices give up: " + L, three(ended, "unstored")), ("kind at repair", "a repair takes no word for a renewal: " + K, three(renewal_word)),
    ("loaded gid, published gid", "Help reads the share of its gid, and this gid is the published one: " + K, three(asks, "loaded")), ("parent at Help, gid confirmed", "the parent, and gid in the word: " + K, three(asks, "parent")),
    ("gid confirmed", "gid in the word, which joins the gid of a second key to a description under the first: " + K, three(asks, "mixed gid")),
    ("parent at Help", "the parent, on a word that joins the gid of the first key to a description under a second: " + K, three(asks, "mixed parent")),
    ("next at Help", "the next generation: " + K, three(asks, "next")), ("last at Help, last at Publish", "no Help and no Publish in the last generation: " + K, three(past_last)),
    ("T at Help", "the own T: " + K, three(asks, "T")), ("N at Help", "the own N, against a smaller one: " + K, three(asks, "N")), ("ngen at Help, ngen at Pass", "N_gen at both ends: " + W, three(second, "ngen")),
    ("suite at Help, suite at Pass, estimates, sized row", "the suite at both ends, and (V1): " + W, three(second, "suite")), ("pid formed", "pid' is formed: " + K, three(asks, "pid")),
    ("place at Help", "p is a place: " + K, three(asks, "place")), ("confirmed", "the word of the application: " + K, three(asks, "none")), ("p confirmed", "p in the word: " + K, three(asks, "p")),
    ("ek confirmed", "ek in the word: " + K, three(asks, "ek")), ("pid confirmed", "pid' in the word: " + K, three(asks, "other pid")), ("kind at Help", "Help takes no word for a repair: " + K, three(asks, "kind")),
    ("prefix, pid in coins, pid in wrap", "prefixes apart from those of repair, and pid' in coins and wrap: " + K, three(pads, "repair")), ("p in coins, p in wrap", "p in coins and wrap: " + K, three(pads, "place")),
    ("p in coins, ek in coins", "p and ek in coins: " + K, three(pads, "none")), ("gid in coins, pid in coins, gid in wrap, pid in wrap", "gid and pid' in coins and wrap: " + K, three(pads, "keys")),
    ("V in link", "U' in a link: " + K, three(pads, "none")), ("gid of data", "the parent's data have the stored gid: " + W, three(second, "parent")), ("names formed", "own names in the wrap: " + W, three(second, "names")),
    ("gid in wrap, pid in wrap", "gid and pid' in the wrap: " + W, three(second, "labels")), ("pid in wrap, ngen at Pass", "pid' in the wrap, and N_gen at Pass: " + W, three(second, "wrap")),
    ("parent at Pass", "the description names the stored gid, at devices under a made-up parent: " + L, three(ended, "misnamed")),
    ("parent at Pass, gid of data, names formed", "the stored gid in description, data and wrap, on keys of an earlier Request, with a second key: " + L, three(two_keys, True, True)),
    ("parent at Pass, gid of data, names formed", "the same, after the new devices have stored their data: " + L, three(two_keys, True, True, True)),
    ("gid of data", "the parent's data have the stored gid, on such keys, where the seeds of the second key leak: " + L, three(two_keys, True, True, False, True)),
    ("new keys, empty store", "no key of the parent's list, and an empty store at Request, with machines that keep their seeds: " + L, three(ended, "stay")),
    ("new keys", "no key of the parent's list, where these machines ran Request before their first Recover: " + L, three(early)),
    ("empty store", "an empty store, with a second key: " + L, three(two_keys, False)), ("one request", "one Request, with a second key: " + L, three(two_keys, True)),
    ("renewal at Request, renewal at Restore", "no Request of a resharing, at Request and Restore of a repair: " + L, three(crossed, "own group")),
    ("renewal at Restore", "the same at Restore, after an earlier Request of a repair: the resharing stalls", three(first_repair)),
    ("data at Restore", "no data of another description at Restore: " + L, three(crossed, "second key")),
    ("summary at Pass", "the summary, on check values: " + W, three(second, "checks")), ("summary at Pass", "the same, on a: " + F, three(listed, "a")),
    ("checks in summary", "check values in the summary: " + W, three(second, "checks")), ("a in summary", "a in the summary: " + F, three(listed, "a")), ("at most N", "N messages: a party unwraps 40", three(many)),
    ("check value", "the check value of a link: " + W, three(second, "link")), ("all links", "a link for every pair: " + W, three(second, "missing")), ("sid formed", "sid' is formed: " + W, three(second, "sid")),
    ("sid from sid only", "sid' reads no pid': " + W, three(second, "sibling")), ("estimates on sid", "estimates read no pid': " + W, three(second, "sibling")),
    ("key check at Pass", "(V9) before the pass: " + B, three(failed, "none")), ("all passes", "N passes: " + B, three(failed, "none")), ("signed passes", "valid passes: " + B, three(failed, "junk")),
    ("pid in pass", "pid' in a pass, beside a made-up parent: " + B, three(passed_apart)),
    ("b at certify", "own b: " + F, three(listed, "b")), ("summary at certify", "own summaries, four generations: " + W, three(forked, 3, 4, U0)), ("view", "the view in gid': " + F, three(listed, "view")),
    ("rho formed", "rho from the parent: " + K, three(second, "rho")), ("t formed", "t from the parent: " + F, three(listed, "t")), ("dif formed", "dif from the parent: " + F, three(listed, "dif")),
    ("a kept", "a from the run: " + F, three(listed, "kept")), ("Desk tests published", "a coordinator tests published values: a stall", three(spoiled)),
    ("pid at retire", "retire, pid': " + L, three(ended, "made up")), ("acks at retire, acks at group", "retire, acknowledgements at the device and at the group, where new devices then give up: " + L, three(ended, "unstored")),
    ("acks at retire, acks at group, group stores first", "the same and the store of the group, where none gives up: " + L, three(ended, "no acks")), ("parent at retire", "retire, the parent: " + L, three(ended, "other key")),
    ("own public", "retire, own public data, at new devices: " + L, three(ended, "new too")), ("own public", "the same, under a made-up parent: " + L, three(ended, "false root")),
    ("own public", "the same, under a second key: " + L, three(ended, "other parent")), ("group stores first", "the group stores before its word: no confirmed data are left", three(withheld)),
    ("acks at group", "the group tests acknowledgements before its word: the same", three(withheld, False)),
    ("store after tests", "data are stored after their tests: a device cannot give up", three(barred)),
    ("nothing stored", "give up: " + L, three(ended, "give up")))
on_pads = [lambda n, h=h: pads(n, h) for h in ("repair", "place", "keys", "twice", "none")]
again = [lambda n, h=h: second(n, h) for h in ("labels", "wrap", "sibling", "link")]
earlier = three(two_keys, True, True) + three(two_keys, True, True, True)
repairs = [lambda n, h=h: crossed(n, h) for h in ("own group", "parent", "second key", "stored")] + [unasked, first_repair]
IDLE = (("under ngen", "e under N_gen", three(beyond)), ("estimates", "estimates alone", three(long_chain, ngen=2, suite=11)), ("keygen at 0", "key generation at 0 alone", three(ended, "born")),
        ("layout", "the layout alone", three(ended, "born")), ("parent at Help", "the parent alone, on a word whose description names its gid", three(asks, "parent")),
        ("gid confirmed", "gid in the word alone, on such a word", three(asks, "parent") + three(asks, "gid")),
        ("identifier at certify", "identifiers at Certification alone", three(false_identifier)), ("all published", "values of every U", three(second, "unpublished")), ("last at Help", "no Help in the last generation alone", three(past_last)), ("last at Publish", "no Publish there alone", three(past_last)),
        ("suite at Help, ngen at Help", "suite and N_gen at Help alone", three(second, "suite") + three(second, "ngen")),
        ("next at Pass, last at Pass, suite at Pass, T at Pass, N at Pass, ngen at Pass", "the helper's test at Pass alone", three(second, "suite") + three(second, "ngen") + three(second, "wrap")),
        ("certified parent", "certifications of the parent", three(second, "unsigned")), ("sender range", "the range of a sender", three(second, "outside")),
        ("place in pass", "the place in a pass", three(failed, "place") + three(passed_apart)), ("next", "a new sid", again), ("prefix", "the prefixes alone", on_pads + again),
        ("acks at retire, acks at group", "acknowledgements at the device and at the group, on data with no acknowledgements, where no device gives up", three(ended, "no acks")),
        *((x, t + ", on data with no acknowledgements", three(ended, "no acks") + three(ended, "unstored")) for x, t in (
          ("acks at retire", "acknowledgements at the device alone"), ("acks at group", "acknowledgements at the group alone"),
          ("acks at retire, group stores first", "acknowledgements at the device and the store of the group"), ("acks at group, group stores first", "acknowledgements at the group and its store"))),
        *((x, t + " of a repair alone", repairs) for x, t in (("renewal at Request", "no Request of a resharing at Request"), ("data at Request", "no data of another description at Request"))),
        ("parent at Pass, gid of data", "the stored gid in description and data, on keys of an earlier Request, with honest helpers of the second key", earlier),
        ("parent at Pass, names formed", "the same in description and wrap, on keys of an earlier Request, also where the seeds leak", earlier + three(two_keys, True, True, False, True)),
        ("gid of data, names formed", "the same in data and wrap, on such keys, with honest helpers of the second key", earlier), ("gid in dk, p in dk", "gid and p in the new key", on_pads + again),
        ("sid in link, U in link, sid in grow, U in grow, V in grow", "the other names in link and grow", on_pads + again),
        *(("%s in %s" % x, "%s in %s alone" % x, on_pads + again) for x in [(a, "coins") for a in ("gid", "pid", "i", "p", "ek")] + [(a, "wrap") for a in ("gid", "pid", "i", "p")]),
        ("majority", "N of 2T - 1 or more, on a true branch", three(forked, 4, 3, None)), ("loaded gid", "the share of its gid alone", three(asks, "loaded")),
        ("published gid", "the published gid alone", three(asks, "loaded")))
controls(check, TABLE, IDLE, [lambda n, k=k: life(n, ngen=k) for k in (2, 4)] + [lambda n: dropped(Scene())], make=Scene)
left = [looks(Scene(k, drop), k) for drop in ((), ("check value",)) for k in (1, 10, 40)]
check("width left after 1, 10 and 40 resharings beside false links: %.2f, %.2f, %.2f, and with no test of check values %.2f, %.2f, %.2f" % tuple(left), min(left[:3]) > 7.169 and left[5] < 2)
won = np.array([[bool(plays[0](Scene(0, drop, full=True))) for drop in (rules.split(", "), ())] for rules, text, plays in TABLE if text.endswith(K) and rules != "rho formed"])
check("at full size an adversary that works on bytes forms s_1 in the %d rows on the key apart from that on rho: %d with the rules dropped, and %d under all rules" % (len(won), *won.sum(axis=0)), won[:, 0].all() and not won[:, 1].any())
late = [read_late(Scene(0, full=True), x) for x in (False, True)]
check("under all rules, after a resharing the old committee signs and a third old machine that is read gives s_1: %s; once the old machines have retired: %s" % tuple(late), late == [(True, True), (False, False)])
print("rows with plays: %d, idle rows: %d; tests of the base with no play:" % (len(TABLE), len(IDLE)), ", ".join(sorted(BASE)))
sys.exit(1 if bad else 0)
