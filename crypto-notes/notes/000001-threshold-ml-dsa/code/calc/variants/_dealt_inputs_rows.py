"""Rows for the plays on Tables B and C, and the honest runs."""
from _dealt_inputs_lead import Scene
from _dealt_inputs_moves import *
from _dealt_inputs_plays import simple, stalls
from _dealt_inputs_rings import pieces

OLD = [carry("old"), carry("old first"), carry("old in the lock")]
ROWS = [("forms", "A, no check without levels, the same list if no cheater deals a factor: the key, within 30 batches", [squares]),
        ("own salt", "B, the own salt: the key", [again("new salts")]),
        ("salt spent", "B, the salt is forgotten: the key", [again("old")]),
        ("distinct", "B, no party twice: the key", [simple(ask=dict(preps=[0, 3, 3]), C=(3,))]),
        ("carried held", "B, a carried wire is held: the key", [carry("unknown")]),
        ("carried here", "B, it stays with its preparers: the key", [carry("halves")]),
        ("address", "B, its address: the key", [carry("address")]),
        ("unspent, final", "B, it is not spent, with spent as a final state: the key", [carry("spent")]),
        ("unspent, mark, this attempt", "B, it is not spent, with the mark and the binding at the opening: the key", [carry("spent")]),
        ("carried twice, mark, this attempt", "B, it is named once, with the mark and the binding at the opening: the key", [carry("twice")]),
        ("unlocked, still locked, final", "B, the lock, with its test at the pass and spent as a final state, on batches side by side: the key", [side_by_side]),
        ("unlocked, mark, this attempt", "B, the lock, with the mark and the binding at the opening, on batches side by side: the key", [side_by_side]),
        ("number of outputs", "B, M - f outputs: a sum of hidden values", [plain("all", 3)]),
        ("number of outputs", "B, the same, beside a dealer that cheats: the key", [simple(C=(1,))]),
        ("rid in deal", "B, the name in the label of a deal: the key", [again("")]),
        ("dealer in deal", "B, the dealer in it: a sum of hidden values", [plain("all", 3)]),
        ("dealer in deal", "B, the same, with an opening: the key", [simple(C=(3,))]),
        ("ring in deal", "B, the ring in it: a sum of hidden values", [two_rings]),
        ("ring in deal", "B, the same on the moduli q and 2^20 - 3, if each deal starts at a position of its own: honest pieces of s1 modulo 4", [pieces(True)]),
        ("ring in deal", "B, the same, if the values of a ring follow in order: whole pieces", [pieces(False)]),
        ("number in deal", "B, the number of the deal in it: the key", [simple(C=(3,))] * 2),
        ("fresh seed, rid in set", "B, a fresh seed, with the name in the label of a set: the key", [again("", SET, C=(1,))]),
        ("slices once", "B, slices once: a carried wire", [steal("late")]),
        ("one reply", "B, one reply to a round: a carried wire", [replay]),
        ("words on slices", "B, the words on slices: a false number passes", [moved]),
        ("words on seeds", "B, seeds in the words: last lists leave on two seeds, and do not fit", [seeds(True)]),
        ("words on seeds, words on padded seeds", "B, both words on seeds: the same, beside an honest maker", [seeds(False)]),
        ("fresh note", "B, fresh notes: a carried wire", [steal("ahead")]),
        ("note shown late", "B, not shown before the slices: a carried wire", [steal("ahead")]),
        ("own lists", "B, the own lists stand: a carried wire", [steal("ahead")]),
        ("own lists, fresh count", "B, the same, with notes left out", [steal("no notes")]),
        ("first echo", "B, the first echo, on two coins: a sum of hidden values, with masks of the check in it", [split(2)]),
        ("first echo", "B, the same in key generation, or on eleven coins among twelve: a sum on pieces of the failed run, or a carried wire", [notes(4, True), notes(12, False)]),
        ("first echo", "B, the same, as the words go with it: a false number passes, or last lists leave on two seeds", [moved, seeds(True), seeds(False)]),
        ("digest in echo", "B, the digest in the first echo: a sum of hidden values, with masks of the check in it", [split(2)]),
        ("digest in echo", "B, the same in key generation, or on eleven coins among twelve: a sum on pieces of the failed run, or a carried wire", [notes(4, True), notes(12, False)]),
        ("digest in echo", "B, the digest in the second echo: a carried wire", [split(3)]),
        ("ends in macs", "B, both ends in MACs: a carried wire", [split(3, True)]),
        ("coins of round two", "B, coins from the second digest: a carried wire", [steal("one")]),
        ("blind of the form", "B, the blind of the test: a sum of all sources", [plain("all", 3)]),
        ("blind of the form", "B, the same, with no spares in the profile and beside a dealer that cheats: the key", [no_spares]),
        ("test of form", "B, the test of form: a carried wire", [steal("")]),
        ("form degree", "B, its degree: a carried wire", [steal("")]),
        ("form degree, a stop drops items", "B, the same, if a stop keeps the item: the key", [steal("", then=True)]),
        ("form macs, form own", "B, its MACs, with the own list: a carried wire", [steal("mended")]),
        ("form count, form own, form senders", "B, M lists, with the own list and a MAC of each other party: a carried wire", [steal("short")]),
        ("drawn in the form", "B, drawn sources in it: a carried wire", [steal("")]),
        ("last masks in the form", "B, x0 and y0 in it: a hidden factor", [steal("", x, prog=dict(MIX, **{"two levels": 1, "square": 1})) for x in ("x0", "y0")]),
        ("owned in the form", "B, owned sources in it: a number of an honest dealer", [owner_lies(dict(ITEM, square=0), "unit.1.0", 1, "b.0.0"), owner_lies(dict(ITEM, square=0), "unit.0.0", 0, "b.1.0")]),
        ("second ring in the form", "B, masks of the second ring in it: a key is stored on points that do not fit", [owner_lies(None, "pm.q2.3", 3, "s3")]),
        ("wide panel", "B, panels of 2f + 1: honest runs fail", [stalls()]),
        ("panel of a level", "B, the same at levels: honest runs fail", [stalls()]),
        ("rows of kept places", "B, rows of kept places: a false product passes", [false("top.0")]),
        ("rows of open places", "B, rows of open places: a false value passes", [false("g")]),
        ("x0", "B, the mask x0: a left factor", [plain("w.0")]),
        ("y0", "B, the mask y0: a carried wire", [plain("car.0")]),
        ("no node", "B, the stop at a node (the coin is set to a node): a left factor", [plain("w.0", zeta={0: 0})]),
        ("second echo", "B, the second echo: a carried wire", [split(3)]),
        ("last macs", "B, MACs on the last lists: a false product passes", [false("top.0", "macs")]),
        ("last own", "B, the own last list: the same", [false("top.0", "own")]),
        ("last count, last senders", "B, M last lists, with a MAC of each other preparer: the same", [false("top.0", "count")]),
        ("last degree", "B, their degree: the same", [false("top.0", "degree", C=(0,))]),
        ("product", "B, the product: the same", [false("top.0")]),
        ("outsider in the form", "B, an outsider lists its point (sketch): it passes on a point off the polynomial", [misled("slice")]),
        ("second echo, digest in list", "B, it tests echo and lists on its own digest (sketch): the same", [misled("reply")]),
        ("digest in list", "B, the digest in the last lists (sketch): it passes on a false output, with the lists of an earlier batch", [old_lists]),
        ("senders", "C, f + 1 dealers of a line, on notes: the key", [simple(NOTE, C=(0,))]),
        ("one mask for a sum", "C, one mask for each exact sum: the key", [both(TWO)]),
        ("one mask for a note", "C, one mask for each note: the key", [both(dict(NOTE, n=2))]),
        ("one mask for a tag", "C, one mask for each tag: the key", [both(dict(TAGS, n=2))]),
        ("tie of a sum", "C, the tie of a sum: a false output passes", [false("d.0")]),
        ("tie of a note", "C, the tie of a note: the same", [false("note.1.0", prog=NOTE, C=(1,))]),
        ("open once, mark", "C, one opening, with the mark: the key", [after("again")]),
        ("mark, this attempt, join closes", "C, the mark and the binding at the opening, with the close of the older attempt at a join: the key", OLD),
        ("view macs", "C, MACs before bare points, on an item of one place: the key", [after("views")]),
        ("point macs", "C, MACs on these points: a false opening passes", [after("macs")]),
        ("own point", "C, the own point: the same", [after("own", N=3, C=(2,))]),
        ("zero", "C, degree and value: the same", [after("false")]),
        ("told once", "C, each later step once: the same", [zero_points]),
        ("tag test", "C, the tag: the same", [after("false", TAGS)])]
IDLE = [("no outsider", "the refusal of an outsider that follows section 7", [outsider]), ("g in rid", "g in the name of a batch", [two_sizes]),
        ("last digest", "the last digest of a carried wire", [carry("digest")]), ("unlocked", "the lock", [carry("locked"), side_by_side]), ("still locked", "its test at the pass", [side_by_side]),
        ("unlocked, still locked", "the lock and its test at the pass", [side_by_side]), ("unspent", "the test that a carried wire is not spent", [carry("spent")]),
        ("final", "spent and dropped as final states", [carry("spent"), side_by_side] + OLD), ("carried twice", "a carried wire named once", [carry("twice")]),
        ("join", "Join", [odd("join")]), ("slice count", "the count of slices", [odd("slices")]), ("skip note", "the form of a note on skipped units", [odd("skip")]),
        ("reply names", "the length of a reply", [odd("names")]), ("list length", "the length of a list (the points that are there must fit)", [steal("empty")]), ("reply range", "the range of a residue", [odd("range")]), ("fresh count", "the count of fresh notes", [steal("no notes")]),
        ("private held", "all private replies", [odd("private")]), ("private once", "one private reply", [odd("second")]),
        ("a stop drops items", "the drop of carried items", [steal("", then=True)]), ("public test", "the test on a square", [no_root]),
        ("rid in seed pad", "the name in the pad of a seed", [again("", SET, C=(1,))]), ("fresh seed", "a fresh seed", [again("", SET, C=(1,))]), ("rid in set", "the name in the label of a set", [again("", SET, C=(1,))]),
        ("first echo", "the first echo, on two coins in a ring with rows, for a sum with no mask of the check", [split(2, use=True)]), ("digest in echo", "the digest in it, for such a sum", [split(2, use=True)]),
        ("blind of the form", "the blind of the test, for the key, beside unread spares of an honest dealer", [simple(dict(ITEM, square=0), C=(1,))]),
        ("words on padded seeds", "padded seeds in the words", [seeds(False)]), ("sets from round four", "the wait of values of sets", [seeds(True)]),
        ("form macs", "MACs on the test of form", [steal("mended"), steal("each")]), ("form own", "the own list there", [steal("mended")]), ("form count", "M lists there", [steal("short")]),
        ("form count, form own", "M lists and the own list there", [steal("short")]), ("form count, form senders", "M lists and a MAC of each other party there", [steal("short")]),
        ("last count", "M last lists alone", [false("top.0", "count")]), ("last senders", "a MAC of each other preparer alone", [false("top.0", "count")]),
        ("waits", "the wait of open places and sums", [steal(""), made]),
        ("i in labels", "the number of an echo or list", [split(2), split(3)]), ("digest in list", "the digest in lists at a preparer", [split(3), steal("each")]), ("digest in pads", "the digest in pads", [split(2), split(3)]),
        ("two blocks", "two blocks at a level", [plain("car.0")]),
        ("senders", "f + 1 dealers of a line, on an exact sum (the tie refuses)", [simple(ITEM, C=(0,))]),
        ("open once", "one opening", [after("again"), rewind(True)]), ("mark", "the mark at the opening", [after("again"), carry("twice"), carry("spent"), side_by_side] + OLD),
        ("this attempt", "the binding at the opening", [carry("twice"), carry("spent"), side_by_side] + OLD),
        ("join closes", "the close of the older attempt", OLD), ("weight from digest", "the weight from the digest, on one place", [rewind(False), rewind(True)])]


def honest(N, f, g, C, mode, tags, dealt=False, outs=(), **k):
    """Set-up, key, a batch, an opening, a batch on a carried item, a restart and a new batch. The view fixes nothing of the key."""
    def play(n):
        s = Scene(n, N, f, g, C, **k)
        name = s.supply()
        kid = s.dealt(name) if dealt else s.keygen(name)
        name, prog = s.run() if k.get("two") else name, dict(kind="item", n=2, mode=mode, tags=tags)
        s.admit(kid, name)
        ask = dict(preps=[j for j in range(N) if j not in outs], outs=outs, g=2 if k.get("two") else g)
        true = lambda a, out: len(out) == N and len(t := s.sign(a, "m")) == N - len(outs) and set(t.values()) == {s.psi}
        out = s.batch(kid, name, prog, **ask)
        first, ok = s.rid[0], true(0, out) and fits({j: x.n for j, x in s.item(s.rid[0], (1, "x")).items()}, f)
        ok = ok and true(1, s.batch(kid, name, dict(prog, n=1), carried=[(first, (1, "x"), out[0])], **ask))
        for p in s.P:
            p.restart()
        return ok and true(0, s.batch(kid, name, prog, **ask)) and not n.refused and n.reads(s.lasting(kid)) == 0
    return play


HONEST = [honest(3, 1, 2, (), "sum", 0), honest(3, 1, 2, (1,), "set", 1), honest(4, 1, 2, (1,), "note", 1), honest(4, 1, 3, (2,), "set", 0), honest(4, 1, 3, (0,), "sum", 0, True),
          honest(5, 2, 2, (1, 2), "set", 0), honest(5, 2, 3, (0, 3), "sum", 1), honest(5, 1, 3, (0,), "set", 1, True), honest(5, 1, 4, (2,), "note", 0),
          honest(4, 1, 3, (3,), "sum", 0, two=True), honest(5, 1, 2, (2,), "set", 0, outs=[4], outsiders=True), honest(5, 1, 3, (1,), "note", 1, True, outs=[4], outsiders=True)]
