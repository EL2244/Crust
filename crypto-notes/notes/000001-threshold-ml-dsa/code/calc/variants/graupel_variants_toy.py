"""Variants of Graupel on messages between parties, with the tests of Tables A to C of proofs/graupel-variants.md, the plays of proofs/outside-evaluator.md section 2 and further rule tests.

Run:  python3 graupel_variants_toy.py   (about a minute)

Values are linear forms over a field of 15 bits, and encryption, products by lock secrets, hashes and signatures are ideal. One value stands for each vector, one term for the four digits of the lock, and four cells for 32.
Each play must fail under all rules and work with the rule of its row dropped. Rows whose drop shows nothing are listed apart, with the tests that refused there. Two known limits must work under all rules. The counts are no evidence of security.
Many judges ask for a sum on any secret, so the last lines name what the view fixes in all plays of a row, where it fixes anything. Two moves rest on the small sizes, and the last lines count them at true sizes.
"""
import math
import sys

from _graupel_variants_plays import *

EVIL = (0, ((b"a coefficient of the opening key", 1),))
CUT = (half(EVIL[0]), half(EVIL[1]))


def serving(w, shape, **kw):
    k = Key(w, "served", **shape, **kw)
    r = k.made and Run(k)
    return r if r and r.batch(**(dict(blocks=lambda r: [b | dict(tags=b["tags"] + [(1, b["tags"][0][1])]) for b in r.evaluated()]) if "keys" in kw else {})) and r.open(ALL, b"m") else None


def forged(shape, how, w):
    """A chosen ciphertext in place of that of v, with no tag, under a key of the request, from too few evaluators, under a key that is listed twice, shared, read late at the dealer or read from the group key, or under a true tag."""
    r = serving(w, shape, **{"count": dict(servers=2, f=1, bad={0}), "twice": dict(servers=2, f=1, bad={0}), "shared": dict(tags=True), "kept": dict(tags=True), "entry": dict(tags=True), "listed": dict(f=1, bad={0}, keys=[0, 0])}.get(how, {}))
    if not r:
        return False
    mine, cts = Server(w, 0, True), {}
    for j in ALL:
        text = string(w, "value", 0, 0, r.bid, j, r.c[j], 0, CUT)
        tags = {"none": lambda: [], "keys": lambda: [mine.tag(r.k.group, text)], "count": lambda: [r.k.servers[0].tag(r.k.group, text)], "twice": lambda: [r.k.servers[0].tag(r.k.group, text)] * 2, "listed": lambda: [(n, r.k.servers[0].tag(r.k.group, text)[1]) for n in (0, 1)],
                "shared": lambda: [(0, {i: H("tag", tag_key(r.k.p[max(w.C)].rec["tags"][0], 0, i), text) for i in r.S})],
                "entry": lambda: [(0, {i: H("tag", r.k.group["tags"][0, i], text) for i in r.S})],
                "kept": lambda: [(0, {i: H("tag", tag_key(x, 0, i), text) for i, x in zip(r.S, r.k.dealer.kept)})]}
        cts[j] = r.served(j, r.c[j], None) | dict(ct=EVIL) if how == "half" else dict(ct=EVIL, digests=CUT, tags=tags[how]())
    r.value(cts=cts, **(dict(keys=[mine.vk]) if how == "keys" else {}))
    return "key" in w.harm()


def blocks(shape, how, w):
    """True blocks with halves at other places, other first halves, or block 0 at each place."""
    def change(r):
        got = r.evaluated()
        return {"place": [b | dict(x=[b["x"][0]] * 2) for b in got], "first": [b | dict(x=[[(c0 + 1, c1) for c0, c1 in at] for at in b["x"]]) for b in got], "number": got[:1] * 4}[how]
    r = Run(Key(w, "served", **shape))
    r.batch(blocks=change) and r.sign(ALL, b"m")
    return bool(w.harm())


def replayed(shape, how, w):
    """Ciphertexts of an earlier batch serve in a new one."""
    old = Run(Key(w, "served", **shape))
    old.batch() and old.sign(ALL, b"a")
    r = Run(old.k)
    sid = lambda r: H("session", H("task", r.task), r.S, r.cms, r.toss, None)
    msg = {"sid": dict(blocks=lambda r: old.evaluated(sid=sid(r))), "blocks": dict(blocks=lambda r: old.evaluated())}.get(how, {})
    if r.batch(**msg) and r.open(ALL, b"b"):
        more = {"sid": dict(sid=sid(r)), "bid": dict(bid=r.bid)}.get(how, {})
        r.value(cts={j: old.served(j, r.c[j], None, **more) for j in ALL}) and r.last(cts={j: old.served(j, r.c[j], r.v[j], **more) for j in ALL})
    return bool(w.harm())


def stranger(shape, how, w):
    """The evaluator serves a second key too. It runs on the table of this key, which the request names or which was written over that of the first."""
    r = Run(Key(w, "served", **shape))
    other = Key(w, "served", **shape, same=r.k.servers)
    e, more = r.k.servers[0], dict(group=other.group) if how == "group" else {}
    if how == "disk":
        e.rec[H("key", r.k.group)]["table"] = other.table
    if r.batch(blocks=lambda r: r.evaluated(**more) or []) and r.open(ALL, b"m"):
        r.value(cts={j: r.served(j, r.c[j], None, **more) for j in ALL})
    return "key" in w.harm()


def widened(shape, how, w):
    """A stranger gives the evaluator a record for the true key with a wider window, before the dealer's or after it."""
    wide = dict(window=(0, 1, 2, 3))
    r = Run(Key(w, "served", **shape, first=wide if how == "before" else None))
    how == "before" or r.k.servers[0].take(**r.k.given[0] | wide)
    r.batch() and r.sign(ALL, b"m")
    return "rejected" in w.harm()


def swapped(shape, how, harm, w):
    """True ciphertexts of this batch for another attempt, challenge, value or step, or a new ciphertext of v in the last round."""
    r = serving(w, shape)
    first = {"attempt": lambda j: r.served(0, r.c[j], None), "c": lambda j: r.served(j, r.c[j] + 1, None), "step": lambda j: r.served(j, r.c[j], 0)}.get(how, lambda j: r.served(j, r.c[j], None))
    if r.value(cts={j: first(j) for j in ALL}):
        far = moved(r.v)
        r.last(cts={j: r.served(j, r.c[j], far[j]) for j in ALL}) if how == "v" else r.last(far, ctv={j: const(far[j]) for j in ALL}) if how == "kept" else r.last()
    return harm in w.harm()


def written(shape, how, harm, w):
    """The kept pieces of the table are changed on disk."""
    k = Key(w, "served", **shape)
    for p in k.p.values():
        t = p.disk["table"]
        t[:] = t[:2] + [t[1] if how == "place" else b"rows of zero"] * 2
        if how == "list":
            p.disk["digests"][:4] = [H("piece", x) for x in t]
    r = Run(k)
    r.batch() and r.sign(ALL, b"m")
    return harm in w.harm()


def honest(form, C, kw, w):
    """Two sessions open, and the attempts that sign are those that the true test accepts."""
    k, done = Key(w, form, C=C, **kw), []
    r = Run(k)

    def signs(J, msg):
        got = r.sign(J, msg)
        at = [a for n in range(4) for a in w.eval(k.group["th"], H("block", form, r.toss, n))]
        done.extend(got)
        return r.mu == H("mu", msg) and got == [j for j in J for t in [w.truth[next(x for x in w.phase(k.K, at[j]["x"][0]).c if x)]] if passes(w.true_v(t, r.c[j]), t["cell"])]
    if form == "spare":
        ran = r.coin() and r.ask("p3", ops=r.ops) and r.name([1, 2, 3, 4], 1, ALL) and signs(ALL[:4], b"a") and r.name([2, 3, 4, 5], 2, ALL[4:]) and signs(ALL[4:], b"b")
    else:
        ran = (form != "trial" or r.trial()) and r.batch() and signs(ALL[:4], b"a") and signs(ALL[4:], b"b")
    return ran and bool(done) and not w.harm()


FORMS = (("main", {}), ("trial", {}), ("paired", {}), ("checked", {}), ("spare", dict(N=5)), ("shared", {}), ("served", {}), ("served", dict(servers=2, f=1, tags=True)),
         ("served", dict(servers=3, f=1, tags=True, bad={0}, spoil=True)))
R, K, V, one, three = "rejected", "key", "verdict", lambda f, *a: [functools.partial(f, *a)], (ONE, TWO, NONE)
FOUR = ("no session", "erase name", "end due", "name of r1")
TABLE = (
    ("trial matrices", "A matrices from the coin: a lock secret shows", on(tried, "unit", shapes=(ONE, NONE))),
    ("trial sums", "A the test of the sums: an empty secret passes", on(tried, "honest", shapes=(NONE,))),
    ("trial entry", "A the own entry: the same", on(tried, "entry", shapes=(NONE,))),
    ("trial view", "A the list enters each later batch: the same", on(tried, "views", shapes=(NONE,))),
    ("trial passed, trial view", "A no P1 before the trial, with the hash in sid: the same", on(tried, "none", shapes=(NONE,))),
    ("trial coin, trial view", "A the coin of a trial serves no batch, with the hash in sid: the same", on(tried, "coin", shapes=(NONE,))),
    ("trial once, trial again", "A both tests of the mark, after a restart: a second trial sends its values", on(tried, "twice", shapes=(ONE, NONE))),
    ("trial again", "A the second test of the mark, on trials side by side: the same", on(tried, "beside", shapes=(ONE, NONE))),
    ("paired zero", "B the report is not 0: an empty ciphertext of v opens", on(reported, "paired", "whole", 0, {R}, shapes=three)),
    ("paired constant", "B the report is not the constant: the same", on(reported, "paired", "products", E1, {R}, shapes=three)),
    ("own keys", "C keys of this attempt only: a false value passes", on(early, "keys", shapes=three)),
    ("own openers", "C an opener for each round: the same", on(early, "opener", shapes=three)),
    ("field names", "C noise and pad for each field: an error shows", on(plain_run, "checked", None, K)),
    ("rounds once", "C each round once: a false value passes", on(early, "twice", shapes=three)),
    ("above zero", "C the report is not 0: an empty product passes", on(reported, "checked", "whole", 0, {R}, shapes=three)),
    ("not constant", "C the report is not the constant: the same", on(reported, "checked", "products", E1, {R}, shapes=three)),
    ("below modulus", "C the report lies below the modulus: the same", on(reported, "checked", "products", E1 + PRIME, {R}, shapes=three)),
    ("own commitment, own opener", "C both tests of the own entry: a false value passes", on(foreign, shapes=three)),
    ("openers open", "C openers open their commitments: the same", on(late)),
    ("value check", "C the check of round 4: verdicts and rejected responses show", on(reported, "checked", None, "moved", {R, V}, shapes=three)),
    ("first list, second list", "C both checks of round 5: rejected responses show", on(plain_run, "checked", None, R, shapes=three)),
    ("first list", "C the first check, on lists one too high: the same", on(plain_run, "checked", "high", R, shapes=three)),
    ("second list", "C the second check, on lists one too low: the same", on(plain_run, "checked", "low", R, shapes=three)),
    ("erase failed, least passed", "C the erasure in round 5, with a word that names an attempt: the same", on(further, shapes=three)),
    ("set size", "V members: one attempt opens twice", one(sets, "size")),
    ("set inside", "inside the m parties: the same", one(sets, "outside")),
    ("set rises", "no repeat in the set: the same", one(sets, "repeat")),
    ("marks last", "marks outlast names: the same", on(again, "names", shapes=three)),
    ("memory only", "no batch after a restart: the same", on(again, "restart", shapes=three)),
    (", ".join(FOUR), "no new name in an open session, with the erasure, the order of steps after each name and R3 on the name of R1: the nonce cancels in a response", one(astray, "session")),
    ("end first", "End before R1: the challenge is chosen", on(after, shapes=three)),
    ("tag key for each", "a tag key for each evaluator and signer: a chosen ciphertext opens", on(forged, "shared")),
    ("distinct keys", "no key is listed twice: the same", on(forged, "listed", shapes=three)),
    ("tags", "tags stand: the same", on(forged, "none", shapes=three)),
    ("evaluator keys", "keys from the group key: the same", on(forged, "keys", shapes=three)),
    ("count of tags", "f + 1 tags: the same", on(forged, "count", shapes=three)),
    ("distinct evaluators", "distinct evaluators: the same", on(forged, "twice", shapes=three)),
    ("halves", "halves meet their digests: the same", on(forged, "half", shapes=three)),
    ("server table", "the evaluator's table is that of the task: the same", on(stranger, "group", shapes=three)),
    ("server C0", "C0 at the evaluator: the same", on(stranger, "disk", shapes=three)),
    ("erase tag keys", "the dealer erases the keys for tags: the same", on(forged, "kept", shapes=three)),
    ("entry hides key", "two labels for the key for tags and its entry in the group key: the same", on(forged, "entry", shapes=three)),
    ("form in key", "the form meets its hash at the evaluator: rejected responses show", on(widened, "before", shapes=three)),
    ("half place", "each half at its place: one nonce serves two attempts", on(blocks, "place", shapes=three)),
    ("tagged bounds", "the bounds pass: an error shows", on(plain_run, "served", "noisy", K, shapes=three)),
    ("server forms sid", "the evaluator forms sid: an old batch serves again", on(replayed, "sid", shapes=three)),
    ("server forms bid", "the evaluator forms bid: the same", on(replayed, "bid", shapes=three)),
    ("tag bid", "bid under the tag: the same", on(replayed, "values", shapes=three)),
    ("tag attempt", "the attempt under the tag: one mask serves twice", on(swapped, "attempt", K, shapes=three)),
    ("tag c", "the challenge under the tag: rejected responses show", on(swapped, "c", R, shapes=three)),
    ("tag v", "the value under the tag: the same", on(swapped, "v", R, shapes=three)),
    ("kept value", "the last round reads the kept ciphertext of v: the same", on(swapped, "kept", R, shapes=three)),
    ("tag step", "the step under the tag, on a layout that fills unused places with 0: a verdict at a false value shows", on(swapped, "step", K, shapes=three)),
    ("digest list", "the digests hash to the table's hash: false lock rows open", on(written, "list", R, shapes=three)),
    ("pieces", "pieces meet their digests: the same", on(written, "rows", R, shapes=three)),
    ("piece place", "each piece at its place: zero rows serve as lock rows", on(written, "place", R, shapes=three)),
)
IDLE = (
    ("trial once", "A the first test of the mark alone", on(tried, "twice", shapes=(ONE, NONE)) + on(tried, "beside", shapes=(ONE, NONE))),
    ("trial passed", "A the test at P1 alone", on(tried, "none", shapes=(NONE,))),
    ("trial coin", "A the rule on the coin of a trial alone", on(tried, "coin", shapes=(NONE,))),
    ("paired digit", "B the digit in the matrices", on(reported, "paired", None, "moved", {R}, shapes=three)),
    ("own commitment", "C the own commitment alone", on(foreign, shapes=three)),
    ("own opener", "C the own opener alone", on(foreign, shapes=three)),
    ("first list", "C the first check of round 5 alone, with no fault", on(plain_run, "checked", None, R, shapes=three)),
    ("second list", "C the second check alone, with no fault", on(plain_run, "checked", None, R, shapes=three)),
    ("erase failed", "C the erasure in round 5 alone", on(further, shapes=three)),
    ("least passed", "C the formed attempt of a further response alone", on(further, shapes=three)),
    ("round views", "C views in the pads of rounds 2, 3 and 5", on(split, shapes=(TWO, NONE))),
    ("no session", "the test that no session is open alone", one(astray, "session")),
    *((", ".join(y for y in FOUR if y != x), "three of the four rules on a new name, with this one kept: " + x, one(astray, "session")) for x in FOUR),
    ("set holds", "the set holds the party", one(astray, "without")),
    ("name holds set", "the set in the name", one(astray, "sets")),
    ("name holds bid", "bid in the name", on(again, "batch", shapes=three)),
    ("number rises", "the rising number", on(again, "number", shapes=three)),
    ("list unused", "the list names unused attempts", on(again, "listed", shapes=three)),
    ("one record", "one record for a key at the evaluator", on(widened, "after", shapes=three)),
    ("first halves", "the test of first halves of nonces", on(blocks, "first", shapes=three)),
    ("tag sid", "sid under the tag of a block alone", on(replayed, "blocks", shapes=three)),
    ("tag block", "the number of the block alone", on(blocks, "number", shapes=three)),
)


def kinds(w):
    """The kinds of secret on which the view fixes sums, and the other harms."""
    harm, known = w.harm(), w.close()
    hidden, key, piv, seen = {v for (k, _, _), v in w.var.items() if k not in known}, set(w.keyvars) - w.public, {}, set()
    for form in w.forms:
        r = {k: v for k, v in form.c.items() if k in hidden or k in key}
        while r and (lead := max(r, key=lambda k: (k in hidden, k))) in piv:
            r = {k: x for k in r.keys() | piv[lead].keys() for x in [(r.get(k, 0) - r[lead] * piv[lead].get(k, 0)) % PRIME] if x}
        if r:
            piv[lead] = {k: v * pow(r[lead], -1, PRIME) % PRIME for k, v in r.items()}
            seen |= r.keys() if lead in key else set()
    name, errors = dict.fromkeys(w.keyvars, "other keys"), {H("error", e) for _, e in w.map}
    for (_, e), f in w.map.items():
        name |= dict.fromkeys(f.c, "errors" if e in errors else "the opening key on the chosen ciphertext" if e == EVIL[1][0][0] else "the opening key on ciphertexts of another table")
    for (th, _, _), block in w.memo.items():
        for at in block:
            for part, text in (("u", "u and Gamma"), ("au", "products"), ("aG", "products"), ("hot", "the one-hot vector")):
                for ct in [at[part]] if part != "hot" and part in at else at.get(part, []):
                    name |= dict.fromkeys(w.phase(w.tables[th], ct).c, text)
    for T in w.tables.values():
        name |= dict.fromkeys(T["s"].c, "s1") | dict.fromkeys(T["gamma"].c, "u and Gamma")
    return {name[k] for k in seen} | {dict(rejected="rejected responses", verdict="verdicts at false values", chosen="a chosen challenge")[x] for x in harm - {"key"}}


def searches():
    """Two moves at true sizes, by counts: a trial on chosen matrices, and a search among openers by Wagner's algorithm on the openers of T - 1 cheaters."""
    print("true sizes: one trial opens 24 values of 11 bits on a lock secret, %d bits, and the secret has 960 values of 1.5 bits, %d bits" % (24 * 11, 960 * 1.5))
    four, five = 84 * math.log2(769), 42 * math.log2(769)
    print("true sizes: an opener of 384 bits passes round 4 with chance 2^-%.1f and round 5 with chance 2^-%.1f" % (four, five))
    for T in (3, 17, 128):
        cost = lambda n: "none is expected" if 384 * (T - 1) < n else "about 2^%.0f steps" % (n / (T - 1).bit_length())
        print("true sizes: a list of openers that passes at T = %d: round 4, %s; round 5, %s" % (T, cost(four), cost(five)))


if __name__ == "__main__":
    bad, gains = [], {}

    def watched(text, play):
        def run(w):
            out = play(w)
            if w.drop:
                gains[text] = gains[text] & kinds(w) if text in gains else kinds(w)
            return out
        return run

    def check(name, holds):
        print(("ok   " if holds else "FAIL ") + name, flush=True)
        bad.extend([] if holds else [name])
    controls(check, [(rules, text, [watched(text, p) for p in plays]) for rules, text, plays in TABLE], IDLE, [functools.partial(honest, f, C, kw) for f, kw in FORMS for C in ((), (2,), (2, 3))], World)
    for rules, text, plays in IDLE:
        by = {x[2] for i, p in enumerate(plays) for w in [World(i, rules.split(", "))] for _ in [p(w)] for x in w.refused if x[0] not in w.C and x[1:] != ("more", "order")}
        print("     without %s, honest parties refused (further requests after the close aside) at: %s" % (rules, ", ".join(sorted(by)) or "none"))
    check("control: with one set for all, the judge of the set in the name sees the openers", astray("one set", World(0)))
    check("limit: with N above T an empty secret passes the trial under all rules", tried(dict(N=4, T=3, C=()), "left out", World(1)))
    check("limit: keys that the evaluation left empty open the checked form under all rules", emptied(NONE, World(1)))
    for rules, text, _ in TABLE:
        gains[text] and print("     without %s, each play shows: %s" % (rules, ", ".join(sorted(gains[text]))))
    searches()
    print("rows %d, plays %d; rows with no play found %d" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE)))
    sys.exit(1 if bad else 0)
