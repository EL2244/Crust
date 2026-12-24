"""Key generation, resharing and erasure with certificates: parties that take messages and make their tests.

Run:  python3 certificates_keys_inputs.py   (about ten minutes)

Values are linear forms over a field of 257 elements, and the rank of the view decides whether the key shows. The KEM, signatures, the engine with its products and the coins of tests of degree are ideal.
An honest coordinator tests pieces, shares under K0 and the slots of rows. It leaves the other tests on lists and opened values to the places.
Part 1 runs honest coordinators, with and without liars, and one false sum. Part 2 plays a lying coordinator beside f cheaters: each move must fail under all rules and work with the rule of its row dropped.
Part 3 plays limits of the design, which work under all rules.
"""
import sys
from math import comb, log2

from _cert_keys_later import *
from _inputs_kit import controls

bad = []


def check(text_, ok):
    print(("ok   " if ok else "FAIL ") + text_, flush=True)
    bad.extend([] if ok else [text_])


def both(play, *a): return [lambda net, s=s: play(net, s, *a) for s in (WIDE, FLAT)]
def wide(play, *a): return [lambda net: play(net, WIDE, *a)]
def flat_(play, *a): return [lambda net: play(net, FLAT, *a)]
def one(play, *a, times=1): return [lambda net: play(net, *a)] * times


def life(net, shapes):
    """A key is made, moved along the shapes and erased behind. The view, with all erased machines, fixes nothing."""
    K, Ls = born(net, *shapes[0], honest=True)
    nm, s, past, pk = K.name, K.key, [], taken(K.run, K, None)
    for i, shape in enumerate(shapes[1:]):
        B = Com(net, "c%d" % i, *shape)
        ok = true(K, nm, s)
        r = start(B, Ls, K, nm)
        if not (ok and moved(B, r) and true(B, name(r), s) and all(wipe(K, r.proof())) and not other(taken(r, B, nm), K.run.files[0][1] if i == 0 else F) and all(("lead", name(r)) in x.store for x in Ls)):
            return False
        past, K, nm, F = past + [K], B, name(r), r.files[0][1]
    [x.read(x.good) for x in past]
    return pk and not shows(K, *past) and not net.refused


def plus(x, to): return lambda s, told: told | {to: told[to] | {x: told[to][x] + 1}}
def bump(x, j=None): return lambda s, b: b | {x: b[x] + 1 if j is None else b[x] | {j: b[x][j] + 1}}


LIES = [("make", new(2), x) for x in (dict(cts=lambda s, b: {q: bytes(32) for q in b}), {"deal values": plus("row", new(4))}, {"rows values": plus("R", new(1))}, {"rows values": plus("point", new(5))},
                                      dict(pairs=lambda s, b: b | {new(1): (bytes(32),) + b[new(1)][1:]}), dict(pairs=lambda s, b: b | {new(3): b[new(3)][:2] + (bytes(32),)}),
                                      dict(degree=lambda s, b: {x: v + 1 for x, v in b.items()}), dict(piece=lambda s, b: bytes(32)), dict(opened=bump("shift")), dict(opened=bump("hand")),
                                      dict(share=bump("R")), dict(share=bump("tau", new(5))), dict(share=bump("tag")))]
LIES += [("move", old(2), x) for x in ({"deal values": plus("rho", new(4))}, {"deal values": plus("rho", old(4))}, {"deal values": plus("mu", old(1))}, {"deal values": plus("masks", new(1))},
                                       dict(piece=lambda s, b: bytes(32)), dict(opened=bump("tie", 1)), dict(delta=lambda s, b: b + 1), dict(accuse={1}), dict(accuse={2}), "unlike", "bend")]
LIES += [("move", new(2), x) for x in (dict(opened=bump("gamma")), dict(opened=bump("tie", 2)), {"rows values": plus("point", new(5))})]
LIES += [("make", new(2), x) for x in (less("row"), less("R"), {"rows values": lambda s, told: {q: v | (dict(R=v["R"] + 1) if "R" in v else {}) for q, v in told.items()}}, dict(pairs=lambda s, b: b | {("pieces", 0): dict(rho=s.mark(s.me, "rho", bytes(32)))}, piece=lambda s, b: bytes(32)))]
LIES += [("make", new(2), {"rows values": plus("R", new(2)), "pairs": lambda s, b: s.got[s.me].update(R=s.got[s.me]["R"] - 1) or b, "share": lambda s, b: b | dict(R=b["R"] + lag(range(1, s.t["com"]["f"] + 2), 0)[2])})]


def liar(seed, shape, kind, p, lie):
    """Beside an honest coordinator the run fails, and its certificates name the liar and nobody else."""
    net = World(seed)
    if kind == "make":
        r = make(net, shape, True, lies={p: lie})[1]
    else:
        A, B, r = move(net, shape, honest=True)
        r.p[p].lie = unlike(net, 2)[p] if lie == "unlike" else bend(net, A, 2, [])[p] if lie == "bend" else lie
    locked = r.to("go")
    done = locked and (r.sums() if kind == "make" else r.load())
    return (not done or "accuse" in r.p[p].lie) and ({judge(net, rec(r), r.cert)} if r.cert else set() if locked else r.blame(rec(r))) == {p}


def outside(seed, x):
    """A liar outside the base deals no row or no mask, and the replay names it."""
    r = make(World(seed), (5, 1, 2, (5,)), True, lies={new(5): less(x)}, **{"dealers" if x == "row" else "openers": (1, 5)})[1]
    return not r.to("go") and r.blame(rec(r)) == {new(5)}


def early(seed, last):
    """An ask in an honest run names nobody."""
    r = make(World(seed), WIDE[:3] + ((),), True)[1]
    return r.to(last) and all(r.ask().values()) and r.blame(rec(r)) == set()


def covered(seed):
    """Place 2 deals a false point of its mask to place 1, which falls after it took the point and covers it. Place 2 then sends the share that this point gives."""
    lie = {"rows values": plus("R", new(1)), "share": lambda s, b: b | dict(R=b["R"] + lag((1, 3, 4), 0)[1])}
    K, r = make(World(seed), (5, 2, 1, (2,)), True, lies={new(2): lie})
    assert r.to("rows")
    K.read([1])
    got = r.p[new(1)].got[new(2)]
    got["R"] = got["R"] - 1
    return r.to("go") and not r.sums() and r.cert and judge(r.net, rec(r), r.cert) == new(2)


def without(net):
    """A certificate from a failed run lets four watchers serve among five, toward another committee."""
    A, B, r = move(net, (5, 2, 1, (2,)), honest=True, lies={old(2): dict(delta=lambda s, b: b + 1)})
    D = Com(net, "d", *FLAT)
    r2 = r.to("go") and not r.load() and start(D, [r.p["lead", c].box for c in (0, 1)], A, A.name, H=(1, 3, 4, 5), S=(1, 3, 4), certs=(r.cert,))
    return r2 and moved(D, r2) and true(D, name(r2), A.key)


K_, F_, N_, L_ = "the key shows", "a false key is stored", "an honest party is named", "the key is lost"
TABLE = [(a, a + ": " + b, c) for a, b, c in (
    ("approval", K_, both(strangers)), ("task hash", "an honest run fails with no holder corrupt", both(ghost, "new") + both(ghost, "old") + both(rival)), ("pieces with keys", "rho stands before an honest piece opens", one(hidden, "found") + one(hidden, "pairs")),
    ("approval once", "two keys on one approval", both(reroll)),
    ("told signed", "an honest place opens its seed with nobody corrupt or named", both(swapped, "wire")), ("judge run keys, judge key fit", N_, both(run_key, "nonces")), ("judge key fit", N_, both(run_key, "cts")), ("judge run keys", "a liar is not named", one(unnamed)),
    ("reply step", "an honest coordinator is named", both(reply)), ("refusal restores", "an honest run fails with nobody corrupt or named", both(wedge)), ("piece names author", "rho stands before an honest piece opens", both(copied_hash)),
    ("erase waiting make", K_, wide(withheld)), ("make without old", K_, wide(withheld, True)),
    ("judge forms use", N_, both(other_use, "helper") + both(other_use, "lead")),
    ("keep later", L_, both(onto_itself)),
    ("store role", L_, both(both_roles, False)), ("lead signs nothing", L_, both(both_roles, True)),
    ("approval ends", L_, both(retired)), ("approval ends across lines", L_, both(retired_beside)), ("approval ends earlier", L_, both(retired_far)), ("approval ends elsewhere", L_, both(retired, True)), ("join note", K_, both(late_word)), ("no opening at go", K_, both(short_list)),
    ("old bytes", "a user takes a false key", both(bytes_)), ("keys distinct", K_, both(twice)), ("sizes", F_, wide(patched, (4, 1, 2, (2,)), "new")),
    ("dealers", K_, both(sets, "dealers", "short") + both(sets, "dealers", "repeat")), ("each dealer", K_, both(rows_from, "missing")), ("dealers only", "false rows are stored outside the base", wide(rows_from, "extra")),
    ("each opener", "t shows before the lock, in a run that cannot lock", one(unseen, 1) + one(unseen, 2)), ("openers only", "an honest coordinator is named", both(masks_from)), ("base", F_, wide(small_base)), ("openers", "t shows before the lock", both(sets, "openers", "short")),
    ("signers", F_, both(sets, "S", "short") + both(sets, "S", "repeat")), ("watchers", F_, wide(few, "count") + one(few, (4, 1, 1, (2,)), "count")),
    ("certs verify", F_, wide(few, "false") + both(few, "alias")), ("certs outside", F_, wide(few, "inside")), ("certs distinct", F_, flat_(few, "again")),
    ("points", K_, [lambda net: born_leaks(net, WIDE, base=(3, 4, 5))]), ("ct list", N_, both(swapped, "ct")), ("coins pair", K_, one(born_leaks, (5, 1, 2, (1,))) + one(born_leaks, (5, 2, 1, (1, 2)))),
    ("stream direction", "sums on the key show", wide(born_leaks, 1)), ("key names pair", "a lasting key of an honest pair shows", one(copied)), ("told hash", N_, wide(swapped, "told")),
    ("row fit", "a false row is stored", wide(off_row)), ("pairs equal", N_, both(accuse, True)), ("degree", F_, one(falls, times=2)), ("mask degree", F_, one(falls, times=2)), ("blind degree", "sums on the key show", wide(leaks)),
    ("own point", F_, both(shifted, "lists")), ("own value", F_, both(shifted, "dg")), ("lock parties", K_, both(left_out, new(5))), ("lock leads", "a stored key of an honest pair shows", both(left_out, ("lead", 1))),
    ("role", K_, both(roles)), ("no ask after lock", K_, both(late_ask, "after")), ("drop at ask", K_, both(left_out, new(5), True)), ("locked", K_, both(late_ask, "before")), ("drop erases", K_, both(dropped)),
    ("piece hash", "the cheaters fix rho", both(seed_of_a, "last")), ("all pieces", "the cheaters fix rho", both(seed_of_a, "alone")), ("lead tests pieces", "an honest coordinator is named", both(relayed, "piece")),
    ("fit shift", F_, both(point, "shift")), ("fit hand", "an honest coordinator is named", both(point, "hand", True)), ("K0 test", "an honest coordinator is named", both(relayed, "share")),
    ("own key test", "a user takes a false key", both(false_t, "make")), ("mask law", "sums on the key show", wide(leaks)), ("wait echoes", F_, one(falls, times=2)),
    ("tie piece hash", F_, one(foreseen, "chosen") + one(foreseen, "grind")), ("all tie pieces", F_, one(foreseen, "alone")), ("fit old tie", F_, flat_(patched, None, "old")), ("fit new tie", F_, both(patched, None, "new")),
    ("fit gamma", F_, both(point, "gamma")), ("tie equal", F_, both(patched, None, None)), ("spare carried", "an honest run fails with nobody named", wide(stalls)),
    ("piece use", F_, one(foreseen, "use")), ("open once", F_, one(foreseen, "twice")), ("row test", F_, both(loads, "match")), ("weighted slots", F_, both(loads, "true row")), ("all watchers", F_, both(loads, "match")),
    ("form t", "a user takes a false key", both(false_t, "move")), ("replace nothing", L_, one(retry)), ("lead store", "an honest coordinator stores a false key", both(false_t, "lead")),
    ("serve file", "a lasting key of an honest pair shows", one(wrong_file)), ("erase vouched", L_, both(false_proof, "alone") + both(false_proof, "role")), ("erase names old", L_, flat_(false_proof, "origin")), ("erase same committee", L_, wide(false_proof, "other")),
    ("erase count", L_, both(false_proof, "few") + flat_(false_proof, "alias")), ("erase distinct", L_, both(false_proof, "again")), ("note first", K_, both(after, "crash")), ("erase column", K_, both(after, "column")), ("erase runs", K_, both(after, "runs")), ("refused task", K_, both(after, "refused")),
    ("erase siblings", K_, both(sibling, "stored")), ("erase runs beside", K_, both(sibling, "joined")), ("erase waiting", K_, both(sibling, "waiting")),
    ("erase across lines", K_, both(across, "stored") + both(across, "waiting") + both(across, "later")), ("erase earlier", K_, both(epochs, "later") + both(from_first)), ("erase other places", K_, both(elsewhere)),
    ("judge keys", N_, both(named, "old") + both(named, "new")), ("judge shift", N_, both(accuse, False)),
    ("judge roles", N_, both(from_new, "named")), ("judge roles", F_, both(from_new, "stored")),
    ("user committee", "a user takes a key of the cheaters", both(fooled, "committee")), ("user count", "the same", both(fooled, "count")), ("user bytes", "the same", both(fooled, "bytes")))]
IDLE = [("judge run keys", "judge run keys, for a false name", both(run_key, "nonces") + both(run_key, "cts") + one(short_keys))]
IDLE += [(a, a, c) for a, c in (("all load pieces", flat_(loads, "alone")), ("load piece hash", flat_(loads, "false")), ("user origin", both(fooled, "origin")))]


def fixed(play, *a): return (play(n := World(9), *a), n.fixes())[1]      # the values of the key that the view fixes after a play under all rules


if __name__ == "__main__":
    only = sys.argv[1:]
    if only:
        controls(check, [x for x in TABLE if x[0] in only], [x for x in IDLE if x[0] in only], make=World)
        sys.exit()
    print("Part 1. Honest coordinators")
    for shapes in ((WIDE, (7, 2, 2, (1, 6)), FLAT), (FLAT, (9, 2, 3, (3, 4)), WIDE), ((3, 1, 1, (3,)), WIDE, (3, 1, 1, ()))):
        check("made, moved and erased: " + ", ".join("%d of %d (k = %d)" % (f + 1, N, k) for N, f, k, _ in shapes), life(World(7), shapes))
    got = [liar(i, shape, *x) for i, x in enumerate(LIES) for shape in (WIDE, (5, 2, 1, (2,)))]
    check("%d kinds of lie, %d runs: the liar alone is named in %d" % (len(LIES), len(got), sum(got)), all(got))
    check("a liar outside the base is named, with no row and with no mask", outside(1, "row") and outside(2, "R"))
    check("an ask in an honest run names nobody, after each step from the keys to the echo", all(early(i, x) for i, x in enumerate(ORDER[3:-2])))
    check("a false point of a mask that a place covers after its fall: the dealer is named", covered(3))
    check("a certificate takes its holder out of the count of watchers", without(World(8)))
    check("a false sum names the coordinator that signed it, at each honest place", all(false_sum(World(4), s) for s in (WIDE, FLAT)))
    print("nine or more of 5,640 draws modulo q open zero with chance 2^%.1f" % log2(sum(comb(5640, i) / 8380417 ** i for i in range(9, 20))))
    print("Part 2. Plays")
    controls(check, TABLE, IDLE, [lambda net: life(net, (WIDE, FLAT))], World)
    print("sets of late falls times q^-6, which bounds the move on tests of degree at six rows modulo q: " + ", ".join("2^%.1f at %d of %d" % (log2(comb(N, f)) - 6 * log2(8380417), f + 1, N) for N, f in ((9, 4), (25, 12), (127, 63))))
    print("Part 3. Limits")
    got = [fixed(epochs, s, "earlier", x) for s in (WIDE, FLAT) for x in (1, 0)]
    check("a file of a later epoch on another line stays: values fixed under all rules, with one late read and with none, at both shapes: %s" % got, got == [NV, 0, NV, 0])
    for play, text_ in ((second_run, "the later file comes from the other by a second run"), (afterwards, "the later file comes afterwards, on a new approval"), (lambda *a: afterwards(*a, True), "the same on an old approval")):
        got = [fixed(play, s, x) for s in (WIDE, FLAT) for x in (1, 0)]
        check("%s: %s" % (text_, got), got == [NV, 0, NV, 0])
    got = [fixed(beside_only, x) for x in (1, 0)]
    check("a holder stored only the file beside the one that moved on, at 3 of 7: %s" % got, got == [NV, 0])
    check("keys of a committee that has erased, toward new places that have joined a retry: a false file is stored, and its move erases the true one", all(retired(World(9), s, joined=True) for s in (WIDE, FLAT)))
    print("all checks hold" if not bad else "FAILED: %d" % len(bad))
    sys.exit(bool(bad))
