"""Keys of short phases, named sets and announcements in Moulin, on messages (proofs/moulin-strong.md, Tables 3 and 4).

Run:  python3 strong_moulin_inputs.py   (about two minutes)

Hosts sign under an ML-DSA-65 key at the moduli, fields, widths, noise, window and Pick of majority Moulin. Real: phases of six, four and three rounds with their tags, tests of fit, pads,
verdicts and covers, and the verifier of the package cryptography. Ideal: key runs, pair keys, and the batch with its check, the entry of the key and the deposit.
One list stands for the two rounds of OpenLong. A false share at the entry of the key is a list over a small field that goes to Note. Key files start with 255 and go to a verifier written here.
A play wins only with a signature that the stock verifier takes, or, on progress, if a message or a move that all honest parties want does not end, or if an honest party counts as late.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _strong_moulin import *

bad, count = [], dict(signed=0, files=0, moves=0, agree=0, partial=0, leaked=0)
A, B5, C, D = ("major", 3, 3, 1, (3,)), ("major", 5, 5, 2, (2, 4)), ("helped", 2, 3, 1, (3,)), ("helped", 2, 3, 1, (2,))      # in C the helper is corrupt, and in D a signer
version = lambda K: "helped" if K["desc"]["form"] == "helped" else "three"
sets = lambda K: (K["desc"]["lines"], K["desc"]["lines"][:K["desc"]["T"]])


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def ask(W, K, named=True): return W.message(K, {j: sets(K)[1] for j in sets(K)[1]}, named)


def early(W, K, kind=None, first=None):
    """The last reply of six rounds goes to one honest party. If six rounds are refused, the same is tried in a short phase, on the other messages less the pads that cheaters know, and the corrupt shares."""
    m, v = ask(W, K), kind or version(K)
    B = W.batch(K, v, *sets(K))
    only = [first or min(W.honest(K, B["G"]))]
    if W.early(B, m, W.sign(B, m, 6, only=only)):
        return True
    B = W.batch(K, version(K), *sets(K), n=2)
    only = sorted(W.honest(K, B["W"]))[:-1]
    sig = W.sign(B, m, SHORT[version(K)], only=only)
    count.update(partial=count["partial"] + (2 - len(B["free"])) * bool(only), leaked=count["leaked"] + bool(sig))
    return W.early(B, m, sig)


def life(form, rule, code, named=True):
    def run(W):
        W.code, K, good = code, W.key(*form, rule), True
        for order in (2, 3):
            u = User(W, "user")
            u.take(desc=K["desc"])
            for _ in range(2):
                m = ask(W, K, named)
                sig = Lead(W, K).sign(m, sets(K)[1])
                good &= bool(sig) and u.count(m=m, sigs=[sig])["n"] == 1 and not W.unmeant(K, m, sig)
                good &= {j for j, p in K["p"].items() if any(x[:2] == (m, sig[:48]) for x in p.log)} == set(sets(K)[1])
                count.update(signed=count["signed"] + 1, agree=count["agree"] + verify(m, sig))
                [p.start() for p in K["p"].values()]
            sig = Lead(W, K).file()
            K = W.move(K, W.committee(*form, rule, order), sig)
            count.update(files=count["files"] + bool(sig), moves=count["moves"] + bool(K))
            if not K:
                return False
        return good and not W.refused
    return run


def restarted(W, form):
    K = W.key(*form, "short")
    [p.start() for p in K["p"].values()]
    return early(W, K)


def widened(W, form):
    K = W.key(*form, "short")
    [p.setting(kinds=(3, 4, 6)) for p in K["p"].values()]
    return early(W, K)


def moved(W, form):
    """All honest operators approve a target whose naming does not copy the rule of the key."""
    K = W.key(*form, "short")
    L = W.move(K, W.committee(*form, "", 2), Lead(W, K).file(60 if W.spoil else 12))
    return bool(L) and early(W, L)


def stuck(W, form, rule="short", kinds=None, spoil=0):
    K, W.spoil = W.key(*form, rule), spoil
    [p.setting(kinds=kinds) for p in K["p"].values() if kinds]
    return not W.move(K, W.committee(*form, rule, 2), Lead(W, K).file(60 if W.spoil else 12))


def stalled(W, form, spoil=2, named=True, lies=0, complain=0):
    K, W.spoil, W.lies, W.complain = W.key(*form, "short"), spoil, lies, complain
    return not Lead(W, K).sign(W.message(K, {j: sets(K)[1] for j in sets(K)[named]}, named), phases=16 if spoil < 9 else 90)


def repeated(W, form):
    """The source of the coordinator repeats. Three keys have the cheater on each of the first lines in turn, and the play works if one of them never signs."""
    W.repeat = True
    return any(stalled(W, form[:4] + ((j,),), 999, False) for j in (1, 2, 3))


def ground(W, form):
    """The source of the coordinator repeats bytes that the cheater knows. It tries nonces until a draw on these bytes and this batch, with no hedge, would hold it again."""
    T, N, f = form[1:4]
    turns = [S for S in combinations(range(1, N + 1), max(T, 2 * f + 1)) for _ in combinations(S, T)]
    W.repeat, W.aim = True, lambda th: set(form[4]) & set(turns[int.from_bytes(H(b"", bytes(32), "sets", th), "little") % len(turns)])
    return stalled(W, form, 999, False)


def renamed(W, form, lies, complain=0):
    """A message on the first lines, and then one on the last lines, which hold no cheater."""
    K, W.lies, W.complain = W.key(*form, "short sets"), lies, complain
    lead, S = Lead(W, K), K["desc"]["lines"]
    out = [lead.sign(W.message(K, {j: X for j in X}), X, 4 if lies and X[0] == 1 else 16) for X in (S[:form[1]], S[-form[1]:])]
    return not out[1] if lies else bool(W.honest(K, lead.late))


def after_file(W, form):
    """The key file on a batch for six rounds, and then a message."""
    K = W.key(*form, "short")
    lead = Lead(W, K)
    lead.file(), lead.sign(ask(W, K), sets(K)[1])
    return bool(W.honest(K, lead.late))


def rebuilt(W, form):
    K = W.key(*form, "short")
    for p in K["p"].values():
        p.old = True
        p.start()
    m, B = ask(W, K), W.batch(K, version(K), *sets(K))
    return bool(B) and W.early(B, m, W.sign(B, m, 6, only=[1]))


def old_builds(W, form):
    K = W.key(*form, "short", old=W.honest(dict(bad=form[4]), range(1, 4)))
    m, B = (ask(W, K), W.batch(K, version(K), *sets(K))) if K else (None, None)
    return bool(B) and W.early(B, m, W.sign(B, m, 6, only=[1]))


def older(W, form):
    K = W.key(*form, "short")
    m, B = ask(W, K), W.batch(K, version(K), *sets(K))
    sig = W.sign(B, m, SHORT[version(K)])
    K["p"][1].start(older=0)
    return W.unlogged(B, m, sig)


def bare(form):
    W = World(7)
    W.bare = form[4]
    K = W.key(*form, "short")
    m, B = ask(W, K), W.batch(K, version(K), *sets(K))
    return W.early(B, m, W.sign(B, m, SHORT[version(K)], only=sorted(W.honest(K, B["W"]))[:-1]))


def elsewhere(W, form):
    K = W.key(*form, "short sets")
    S = K["desc"]["lines"]
    X = S[-form[1]:]
    lead = Lead(W, K)
    lead.sign(W.message(K, {j: X for j in X}), X)
    return bool(W.honest(K, lead.late))


def other_set(W, form, named, told):
    """Two honest signers mean two sets, each with an honest party that approves nothing, and the batch is on a third."""
    K, k = W.key(*form, "short sets"), form[1]
    S = K["desc"]["lines"]
    on, means = S[:k], {1: (1, 3, 4), 2: (2, 3, 5), 3: (1, 2, 3)} if k == 3 else {1: (1, 3), 2: (2, 3)}
    m = W.message(K, means, named)
    B = W.batch(K, version(K), S if form[0] == "helped" else on, on)
    return W.unmeant(K, m, W.sign(B, m, SHORT[version(K)], told=means if told else {}))


def wider_set(W, form):
    """The applications mean all parties of the batch, and the batch keeps its outputs at fewer."""
    K = W.key(*form, "short sets")
    S = K["desc"]["lines"]
    m = W.message(K, {j: S for j in S[:form[1]]})
    B = W.batch(K, version(K), S, S[:form[1]])
    return W.unmeant(K, m, W.sign(B, m, SHORT[version(K)]))


def logs(W, form, rule, kind, **how):
    K = W.key(*form, rule)
    m, B = ask(W, K), W.batch(K, version(K), *sets(K))
    for p in K["p"].values():
        p.keeps("one act"), p.keeps("round 4 announces"), p.keeps("helpers announce none")
    if how.get("cut"):
        for _ in range(6):
            m, B = ask(W, K), W.batch(K, version(K), *sets(K), n=1)
            if W.unlogged(B, m, W.sign(B, m, kind, **how)):
                return True
        return False
    return W.unlogged(B, m, W.sign(B, m, kind, **how))


def misled(W, form):
    K, u = W.key(*form, ""), User(W, "user")
    u.take(desc=K["desc"], said="short")
    return early(W, K) and "short" in u.rule


def twice(W, form):
    K, u = W.key(*form, "short"), User(W, "user")
    for _ in range(4):
        m = ask(W, K)
        sig = Lead(W, K).sign(m)
        if sig[-1] < 55:
            return u.count(m=m, sigs=[sig, sig[:3302] + b"\1" + sig[3303:]])["n"] > 1


on = lambda f, *forms, **k: [lambda W, x=x: f(W, x, **k) for x in forms]
E5, F4, G4 = ("major", 3, 5, 1, (3,)), ("helped", 2, 4, 1, (4,)), ("helped", 2, 4, 1, (2,))
table = [
    ("short phases only", "short phases only: a signature while an honest signer waits", on(lambda W, x: early(W, W.key(*x, "short")), A, B5, C)),
    ("only the own file", "the same rule on a batch for six rounds: the same", on(lambda W, x: early(W, W.key(*x, "short"), "plain"), A, B5)),
    ("a known rule, a known rule at a read", "a build refuses a rule that it does not read, at an approval and at a read of the share: the same", on(old_builds, A, C)),
    ("a known rule at a read", "at a read, after a change of build: the same", on(rebuilt, A, C)),
    ("rule from the store", "the rule comes back from the store at a start: the same", on(restarted, A, C)),
    ("a setting only narrows", "a later setting only narrows the kinds: the same", on(widened, A, C)),
    ("old side keeps the rule, new side keeps the rule", "a move keeps the rule, at both sides, on a naming that does not copy it: the same", on(moved, A, C)),
    ("short phases only, a helper refuses, a helper drops its shares", "signers and helpers refuse: a signature from the share of a helper, while the honest signer waits",
     on(lambda W, x: early(W, W.key(*x, "short"), first=3), D)),
    ("the rule from the description", "a user reads the rule in the description: it counts on a key that runs six rounds", on(misled, A, C)),
    ("a set is named", "each approval names a set: a set signs that nobody meant", on(other_set, E5, F4, named=False, told=False)),
    ("the set is formed", "the set comes from the batch: the same", on(other_set, E5, F4, named=True, told=True)),
    ("the signers of the batch", "the set is that of the signers: fewer sign than were meant", on(wider_set, E5, D)),
    ("one act", "the announcement goes with the last message: a signature with a mark that a log lacks", on(logs, A, rule="short", kind=3, cut=(1,)) + on(logs, C, rule="short", kind=4, cut=(1,))),
    ("round 4 announces", "six rounds announce at round 4: the same", on(logs, A, C, rule="", kind=6, only=[1])),
    ("the log lies apart", "the log lies apart from the store: the same, after a start on an older store", on(older, A, C)),
    ("helpers announce none", "helpers announce none: an honest signature is not excused", on(logs, D, rule="", kind=6)),
    ("the whole verifier", "the whole verifier: two strings for one release", on(twice, A, C)),
    ("six rounds for a key file", "six rounds for a key file, as in the code: the key cannot move", on(stuck, A, B5)),
    ("the phase for key files stays", "a setting leaves the phase for key files: the same", on(stuck, A, kinds=(3,)) + on(stuck, B5, kinds=(3,))),
    ("a key file needs no set", "a key file needs no set: the same", on(stuck, A, C, rule="short sets")),
    ("four rounds for a helped file", "the coordinator of helped Moulin asks four rounds for a key file: the same", on(stuck, C, D)),
    ("a set only where one is named", "a set is compared only where the approval names one: nothing signs", on(stalled, A, C, spoil=0, named=False)),
    ("new sets after five misses", "the coordinator draws new sets after five misses: nothing signs, or the key cannot move, beside one cheater",
     on(stalled, E5, G4, spoil=999, named=False) + on(stuck, G4, spoil=999)),
    ("the draw clears wide", "the draw clears the flag for a wide set: nothing signs", on(stalled, E5, G4, spoil=999, named=False, lies=999)),
    ("the draw passes over Choose", "the draw takes parties that Choose sets aside: the same, after one complaint", on(stalled, ("major", 3, 4, 1, (2,)), G4, spoil=999, named=False, complain=1)),
    ("the draw reads the hedge", "the draw reads the hedge: the same, on a source that repeats known bytes, where the cheater tries nonces", on(ground, E5, G4)),
    ("the draw reads the batch", "the draw reads the batch: the same, on a source that repeats, where the one draw holds the cheater", on(repeated, E5, G4)),
    ("all allowed holders if wide", "a wide set of holders takes all allowed parties: nothing signs on a later set with no cheater", on(renamed, G4, lies=999, complain=1)),
    ("Note stops on a named set", "Note stops on a named set: nothing signs on a later set with no cheater", on(renamed, ("major", 3, 5, 1, (1,)), ("major", 3, 4, 1, (1,)), lies=999)),
    ("the batch that the message needs", "it leaves a batch of other signers or of the other version: honest signers count as late",
     on(renamed, ("major", 3, 5, 1, ()), ("helped", 2, 4, 1, ()), lies=0) + on(after_file, A, B5)),
    ("no fallback", "the coordinator drops its fallback: nothing signs after two spoiled attempts", on(stalled, A, D)),
    ("the set of the application", "it opens a batch on the signers that its application names: honest parties count as late", on(elsewhere, E5, F4)),
]
idle = [
    ("a known rule", "the test of the rule at an approval alone", on(old_builds, A, C)),
    ("old side keeps the rule", "the test at the old side alone, on that naming", on(moved, A, C)),
    ("new side keeps the rule", "the test at the new side alone, on that naming", on(moved, A, C)),
    ("a helper refuses", "the refusal of a helper", on(lambda W, x: early(W, W.key(*x, "short"), first=3), D)),
    ("a helper drops its shares", "the drop at a helper", on(lambda W, x: early(W, W.key(*x, "short"), first=3), D)),
    ("a helper refuses, a helper drops its shares", "both", on(lambda W, x: early(W, W.key(*x, "short"), first=3), D)),
]
clean = lambda x: x[:4] + ((),)
controls(check, table, idle, [life(clean(A), "short sets", True), life(clean(B5), "short", False, False), life(clean(C), "short sets", True),
                              life(("helped", 3, 5, 2, ()), "", True, False), life(clean(E5), "sets", True)], World)
check("honest lives signed %(signed)d messages and %(files)d key files and made %(moves)d moves, and both verifiers took each message" % count, count["signed"] == count["agree"] == 20)
check("short phases that lack one honest last message gave %(leaked)d signatures in %(partial)d attempts" % count, count["leaked"] == 0 < count["partial"])
check("with covers and the pads between honest signers at zero they gave one in each of four runs", all(bare(x) for x in (A, B5, C, ("helped", 3, 5, 2, (2, 4)))))
print("     %d plays in %d rows" % (sum(len(r[2]) for r in table), len(table)))
sys.exit(bool(bad))
