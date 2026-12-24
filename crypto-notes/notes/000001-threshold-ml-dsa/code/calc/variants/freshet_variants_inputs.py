"""The variants of Freshet as messages between parties, with the tests of Tables A to G in proofs/freshet.md, section 7.

Run: python3 freshet_variants_inputs.py
Links, KEM and identity signatures are ideal. Locks, degree tests (two repeats) and pads of columns are run in a prime field. Tags, roots and complaints are left out, draws are rounded normals, and 64 of the 8,192 shifts are tried.
"The key" says that the view fixes one sum on the key or more, on linear forms where scores are hashes. freshet_variants_keys.py runs the same moves on the vectors of ML-DSA-65, to a forgery.
"""
from _freshet_variants_chain import CHAIN_HONEST, CHAIN_IDLE, CHAIN_TABLE, limits
from _freshet_variants_pairs import *
from _freshet_variants_plays import *
from _freshet_variants_values import OnForms, OnRing
from _inputs_kit import controls


def check(text, ok): print(("ok   " if ok else "FAILED ") + text)


def on(world, f, *a):
    def run(net):
        inner = world(int(net.rng.integers(1 << 30)), net.drop)
        out = f(inner, *a)
        net.met |= inner.met
        net.refused += inner.refused
        return out
    return run


def forms(f, *a): return [on(OnForms, f, *a)] * 2
def ring(f, *a): return [on(OnRing, f, *a)] * 2
def both(f, *a): return [on(OnForms, f, v, *a) for v in ("shift", "four")]


def signs(net, N, variant, form, lie):
    """Honest runs for the stock verifier. With clean nullification the first view is silent, and its nonce signs a later one."""
    f, clean = (N - 1) // 3, variant == "clean"
    r = Lead(net, values(N, variant, form=form, ny=-(-4 * (f + 1) * (1 + (variant == "pairs")) // N), ell=f + 1), range(2, 2 * f + 2, 2), terms(6, block=4) if clean else terms(4)).prepare()
    o, views, more = r.outsider(), (2, 3, 4, max(5, f + 3)) if clean else range(1, 5), dict(records=[(2, 1, marks(r, 1, r.good))]) if clean else {}
    [r.p[l].restart() for l in r.good]
    if lie:
        r.twist["finalize"] = lambda l, v: v | dict(ct=net.rng.integers(0, net.m, v["ct"].shape))
    got = sum(bool((x := r.sign(message(v), **more)) and o.accept(M=message(v), **x)) for v in views)
    print("     N = %d, %s, salt %s, %s: the stock verifier accepts %d of 4, named %s" % (N, variant, "none" if variant == "shift" else form, "f false shares" if lie else "calm", got, sorted(r.named)))
    return got == 4 and r.named == (set(r.C) if lie and variant == "one" else set()) and not net.refused


def hides(net, variant):
    r = Run(net, values(7, variant, ny=4), C, terms(4)).prepare()
    return all(len(r.vote(message(v))[1]) == 7 for v in (1, 2, 3, 4)) and r.falls() == 0 and not net.refused


def caught(net, how):
    r = judged(net, how)
    fine = not spoiled(r)
    print("     sacrifice, lie %s: named %s, views with a nonce %d" % (how, sorted(r.named), sum(map(bool, r.entries))))
    return fine and r.named <= set(r.C)


def openings(net, how):
    r = opening(net, how)
    print("     one, false openings, lie %s: named %s" % (how, sorted(r.named)))
    return bool(r.outsider()) and r.named == ({2} if how == "dealer" else set(r.C)) and not net.refused


ALL = ("one", "shift", "four", "six", "clean", "pairs", "mixed")
HONEST = [on(OnRing, signs, N, v, "ctx" if N == 10 and v != "shift" else "front", lie) for N in (4, 7, 10) for v in ALL for lie in (0, 1)] + [on(OnForms, hides, v) for v in ALL]
HONEST += [on(OnRing, caught, how) for how in ("long", "body", "moved", "named", "halves")] + list(CHAIN_HONEST) + [on(OnRing, openings, how) for how in ("dealer", "shares")]
TABLE = (
    ("prefix, context", "A: labels and contexts name the form: two places of the salt give the key", forms(builds, "form")),
    ("prefix, context, values", "A: without these and the values, a signature of the shift passes a verifier of the base on another message", ring(cards)),
    ("values", "A: the digest of the list names the values: two radii give the key", both(builds)),
    ("check names list", "A: the check of a holding names the list and the values: a restart under another radius gives the key", both(changed)),
    ("at most L", "A: a key has at most L nonces: it answers more than L challenges", [on(OnForms, long_span, v) for v in ("four", "pairs")]),
    ("check covers", "A: the check of a holding covers w and t0: a torn value gives the key", both(torn)),
    ("lots tested", "B: the degree test covers the lots: a true voter is named", ring(framed, "lots")),
    ("two f and one", "B: 2f + 1 senders fit in P5: a true party is named", ring(framed, "spares")), ("fits T", "B: T points fit in V4: a true voter is named", ring(framed, "votes")),
    ("sums at the slot", "B: sums are read at the slot: true dealers are named", ring(framed, "slot")),
    ("spare openings", "B: openings of spare key lots are decoded and compared: a dealer with false openings passes, and the attempt ends with no card", ring(unopened)),
    ("w in tab", "C: tab hashes w: the key", both(told, "table")), ("own w", "C: the own w: the key", both(told, "w")), ("own t0", "C: the own t0: the key", forms(told, "four", "t0")),
    ("own shift", "C: the short vector is formed: the key", forms(told, "shift", "delta")), ("wide shift", "C: it fills all coefficients: the challenge lies in a list of nine", ring(listed)),
    ("own steering", "C: steering is formed: the key", forms(told, "shift", "ab")), ("own rank", "C: the rank is formed: the key", forms(told, "four", "k")),
    ("first tie", "C: ties go to the first: the key", both(told, "tie")),
    ("all twelve", "D: the degree test covers all twelve: a second polynomial is answered", forms(six, "rows")),
    ("new pad", "D: new pads for each view: a share opens at one honest vote", forms(six, "pads")),
    ("five first", "D: five multipliers on the first lock: a salt opens at one honest vote", forms(six, "first")),
    ("five second", "D: five on the second: a share opens at one honest vote", forms(six, "second")),
    ("own point", "D: the own point: a challenge that was named before any vote is answered", forms(six, "named")),
    ("bound second", "D: the second lock is bound: the key", forms(six, "split")), ("one vote", "D: one finalize vote: the key", forms(six, "again")),
    ("record names phi", "D: the record names the polynomial: the key", forms(six, "again")), ("stored vote", "D: it outlasts a restart: the key", forms(six, "restart")),
    ("block of L", "E: a block has L nonces: a key answers more than L challenges", forms(clean, "block")), ("same key", "E: a nonce stays with its key: the same", forms(clean, "key")),
    ("mark kind", "E: a mark has its own kind: the key, where keys sign plain votes at will", forms(clean, "kind")),
    ("mark names chain", "E: it names the chain: the key", forms(clean, "chain")), ("mark names epoch", "E: the epoch: the key", forms(clean, "epoch")), ("mark names view", "E: the view: the key", forms(clean, "view")),
    ("no vote before", "E: no mark after a notarize vote: the key", forms(clean, "before")), ("no vote after", "E: no notarize vote after a mark: the key", forms(clean, "after")),
    ("stored mark", "E: the mark outlasts a restart: the key", forms(clean, "forgot")), ("above floor", "E: no mark under the floor of the record: the key", forms(clean, "floor")),
    ("open epoch", "E: no mark in an epoch whose record is dropped: the key", forms(clean, "closed")),
    ("vote in open epoch", "E: no V1 in such an epoch: the key", forms(clean, "anew")),
    ("share in open epoch", "E: no V3 in such an epoch: a signature and a nullification on one view", ring(ended)), ("none apart", "E: none has its own bytes: the key", forms(clean, "none")),
    ("record holds digest", "E: a second vote gives the recorded digest: a salt opens before any vote on it", forms(clean, "sources")),
    ("floors never fall", "E: neither floor falls: the key", [on(OnForms, clean, how) for how in ("lower", "older")]), ("floor first", "E: a floor is stored before a record goes: the key, after a stop between the two writes", [on(OnForms, clean, how) for how in ("bare", "left")]),
    ("marks count", "E: T marks: the key", forms(clean, "few")), ("marks distinct", "E: distinct: the key", forms(clean, "twice")), ("marks signed", "E: each passes: the key", forms(clean, "false")),
    ("in table", "E: the view has a nonce: the key", forms(clean, "empty")), ("once", "E: one return: the key", forms(clean, "again")),
    ("stored return", "E: it outlasts a restart: the key", forms(clean, "lost")), ("digest names u", "E: the digest names the source of the nonce: the key", forms(clean, "crossed")),
    ("record as named", "E: the record is read under the epoch that the mark names: the key", forms(clean, "named")),
    ("return names tab", "E: a stored return names tab: a true return of the next epoch gets no notarization", forms(carried, "barred")),
    ("source from records, return names tab", "E: without this, and with the source read from the store: the key", forms(carried, "epoch")),
    ("hold plan", "F: the hold of the plan: the key", forms(plans, "pair")), ("g formed", "F: g is formed: the key", forms(pairs, "g")),
    ("pairs formed", "F: pairs are formed: a shared second nonce, or a nonce paired with itself, gives the key", forms(pairs, "shared") + forms(pairs, "twin")),
    ("order", "F: one list: the key", forms(pairs, "again")), ("memory", "F: no state returns: the key", forms(pairs, "restart")), ("hold list", "F: the hold of the list: the key", forms(pairs, "one")),
    ("opened lots", "F: seeds of listed lots only: the key", forms(pairs, "seeds")), ("shown lots", "F: points of listed lots only: the key", forms(pairs, "shown")),
    ("show on hold", "F: a showing follows its round: the key", forms(pairs, "points")), ("numbers", "F: numbers name pairs of the plan: the key", forms(pairs, "far")),
    ("rise", "F: they rise: the key", forms(pairs, "twice")), ("off list", "F: they lie off the list: the key", forms(pairs, "table")), ("first only", "F: only the first nonce serves: the key", forms(pairs, "both")),
    ("erase", "F: points and seeds go: one late read gives the whole key", forms(pairs, "late")),
    ("spares kept", "F: spare lots stay: false bodies spoil a view and name nobody", ring(spoils, "halves")), ("first test", "F: the bounds of the first test: a spoiled view", ring(spoils, "long")),
    ("one polynomial", "F: exactly one polynomial fits: the same", ring(spoils, "moved")), ("second test", "F: the second test: the same", ring(spoils, "body")),
    ("named out", "F: pairs of an identified dealer are left out: the same", ring(spoils, "named")),
    ("a pair is left", "F: the attempt ends if no pair is left: a card with no nonce", ring(emptied)),
    ("locked only", "G: a share only on a notarization that passes V2: the key", forms(unlocked))) + tuple(CHAIN_TABLE) + (
    ("vote in open epoch, holding first", "E: no V1 in a dropped epoch, and the holding goes before its record: the key, also under the rules of Simplex", forms(twice)),)
IDLE = (("prefix", "the prefix alone", forms(builds, "form") + ring(cards)), ("context", "contexts alone", forms(builds, "form") + ring(cards)), ("length", "the length of w", both(short)),
        ("salt index", "the index in the four salts", forms(told, "four", "tie")), ("own target", "the own choice of the later view", forms(clean, "apart") + forms(clean, "taken")),
        ("source from records", "the source from the records alone", forms(carried, "epoch")), ("list", "the form of the list", forms(pairs, "beyond")), ("salt", "the length of the salt", forms(salted)),
        ("list names plan", "the plan in the digest of the list", forms(plans, "list")), ("masters late", "masters after the list", forms(pairs, "calm") + forms(pairs, "one")),
        ("table names list", "the list in tab", forms(pairs, "one") + forms(pairs, "points")), ("block", "the block of pairs", forms(pairs, "block")),
        ("holding first", "the erasure of a holding before its record alone", forms(twice))) + tuple(CHAIN_IDLE)

controls(check, TABLE, IDLE, HONEST)
limits(check)
out = [(lambda r: spoiled(r) and not r.named)(judged(OnRing(seed), "cancel")) for seed in range(3)]
check("a limit, F: two false bodies in one pair spoil its view and name nobody in %d of %d" % (sum(out), len(out)), all(out))
for spared, text in ((0, "list all pairs, and the attempt ends with no card"), (1, "list all pairs but one, which leaves a card with one nonce")):
    out = [(lambda r: (bool(r.outsider()), sum(map(bool, r.entries))) == (bool(spared), spared) and len(r.void) == 3 - spared)(rivals(OnRing(seed), spared)) for seed in range(3)]
    check("a limit, F: T - e senders on a second polynomial %s in %d of %d" % (text, sum(out), len(out)), all(out))
out = [pairs(OnForms(seed), "early") for seed in range(3)]
check("a limit, F: one read between rounds 10 and 11 gives the whole key in %d of %d" % (sum(out), len(out)), all(out))
for variant, drop in (("clean", ()), ("clean", ("once",)), ("clean", ("no vote after",)), ("six", ()), ("six", ("one vote",)), ("six", ("bound second",))):
    out = [walk(OnForms(seed, drop), variant) for seed in range(20 if drop else 40)]
    falls = sum(x for x, _ in out)
    check("random walks, %s, %s: the key shows in %d of %d, and %d second locks open (for clean, on a returned nonce)" % (variant, "without the rule " + drop[0] if drop else "under all rules", falls, len(out), sum(v for _, v in out)), bool(falls) == bool(drop))
print("sacrifice with 48 spares, views that false bodies spoil in a session and until all cheaters are caught:", [(N, *(round(x, 2) for x in cancel(N))) for N in (10, 25, 37, 100)])
