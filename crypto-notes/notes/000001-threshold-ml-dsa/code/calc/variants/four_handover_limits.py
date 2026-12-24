"""The hand-over of dealt keys among four (proofs/stateless-four.md, section 9): moves against holders and a dealer that keep all their rules of Tables D and E. They are the limits and costs of the section.

Run:  python3 four_handover_limits.py   (under a minute)

The parties, the network and the tests of a gain are those of four_handover_inputs.py, with its ideal parts. Some moves need a caller that says too little or does not repeat its word, or a store that the tables rule out.
Each play runs with its move, where it must work, and in controls without the move or with the remedy that the section names, where it must fail.
One holder cheats, at number 0, 1 or 3, unless a line says that none does. In the last seven lines nobody is corrupt. The dealer writes the list before the void, unless a play says otherwise.
"""
import sys

from four_handover_inputs import *

WRITES = ("put", "write", "old", "wipe", "unmark")      # each call is one write of the dealer


def stops(O, after, act, void_first=False):
    """The process stops inside this act, once this many writes have landed, and the dealer starts again. void_first: the write of the list comes last, so it does not land."""
    left, inside = [after], []

    def guard(f):
        def run(*a, **k):
            if inside:
                return f(*a, **k)
            if void_first and k == dict(list=None):
                return None
            if not left[0]:
                raise Refused("the process stops")
            left[0] -= 1
            inside.append(f)
            try:
                return f(*a, **k)
            finally:
                inside.pop()
        return run
    [setattr(O, w, guard(getattr(O, w))) for w in WRITES]
    act()
    [delattr(O, w) for w in WRITES]
    O.restart()


def jam(O):
    """The field of the note takes no write, so a step that writes it stops the process."""
    def old(write=True): raise Refused("the process stops")
    O.old = old


def starts(O):
    try:
        O.restart()
    except Refused:
        return False
    return True


def robbed(A, h):
    """The list with a thief of the key of this holder's link in its place."""
    S = thief(A, h)
    S.name = h.name
    return S, Four(A.n, [S if x is h else x for x in A.h], A.O)


def takes(A, m):
    """True if an outsider with the list of A takes this string, on a key that the adversary knows."""
    T = Taker(A.n, A.O.vk, A.h)
    m and T.take(**m)
    return bool(T.got and A.shows(T.got[0]))


def drained(n, c, kind, move):
    """The cheater sends a false digest in each dealing."""
    A = born(n, c, kind)
    out = A.run(lambda kd: move and (A.hand(A.good), A.tell(A.bad[0], "report", kd, bytes(32))))
    A.clear()
    return not out and A.O.started == CAP and not A.signs() and A.O.whole()


def exposed(n, c, kind, when, spares=False):
    """A fault takes key and part on the disk, and the copy unless it spares it: before the void, after the words to erase, after the start of the next dealing, or once the honest holders have stored it."""
    A = born(n, c, kind)
    kd = A.deal(who=A.good)
    fault = lambda at: at == when and (A.O.disk.update(key=Lin(0), parts={k: dict(map=p["map"], sums=p["sums"], end=p["end"]) for k, p in A.O.disk["parts"].items()}), spares or A.O.copies.clear())
    A.O.backup(), fault("before"), A.refuse(kd), A.clear(), fault("words"), A.O.start(), fault("start"), A.hand(A.good), fault("stored")
    return A.lost()


def leaked(n, c, kind, remedy):
    """The key of a link leaks after the report of its holder, and the cheater refuses. In the controls the caller names a new machine, or the mark comes first."""
    A = born(n, c, kind)
    h, kd = A.good[0], A.deal(who=A.good)
    S, B = robbed(A, h)
    if remedy == "mark":
        A.hand(A.bad), A.mark()
    A.string(S, h.key), A.refuse(kd)
    if remedy == "machine":
        A.drop(kd, h.key), A.clear()
        B = A.moved(h)
    out = B.run() or B.O.publish()
    A.string(S, h.key)
    assert out
    return takes(B, out)


def cut_short(n, c, kind, move, wrong, void_first):
    """The process stops after one write of a word to drop that names a leaked key, or the key of a wrong link. After a void the next dealing starts. In the control the word comes again."""
    A = born(n, c, kind)
    S, B = (S := Holder(n, "stranger", True), A.moved(A.good[0], S)) if wrong else robbed(A, A.good[0])
    kd = A.O.start()
    stops(A.O, 1, lambda: A.drop(kd, S.key), void_first), move or A.drop(kd, S.key)
    void_first and (B.clear(), A.O.start())
    return [m["kd"] == kd for m in B.string(S)] == [not void_first]


def unsaid(n, c, kind, move, crash, four):
    """A thief takes bytes on a leaked link and is silent, after a crash in the word to drop or before a first word. The word that follows does not say that the key has shown. In the control it does.
    four: all four holders report before this word. Else the word voids the dealing, and a new machine takes the place of the holder."""
    A = born(n, c, kind)
    h, kd = A.good[0], A.O.start()
    S, _ = robbed(A, h)
    crash and stops(A.O, 1, lambda: A.drop(kd, h.key))
    A.string(S, h.key), A.hand(None if four else A.bad, tell=four), A.drop(kd, h.key, not move), A.clear()
    if four:
        return takes(A, A.end())
    B = A.moved(h)
    return takes(B, B.run())


def wasted(n, c, kind, move):
    """No bytes left on the leaked link, and the word says that the key has shown. In the control it does not."""
    A = born(n, c, kind)
    h, kd = A.good[0], A.deal(who=A.good[1:] + A.bad)
    A.drop(kd, h.key, move), A.clear()
    return not A.moved(h).run() and not A.shows() and A.O.whole()


def early_string(n, c, kind, move):
    """The network asks for the string before the word that the key has shown, and hands it to an outsider after it. In the control it asks after the word."""
    A = born(n, c, kind)
    h, kd = A.good[0], A.O.start()
    _, B = robbed(A, h)
    B.hand(), A.mark()
    m = move and A.O.publish()
    A.drop(kd, h.key, True)
    return takes(A, m or B.end() or A.O.publish())


def unwritten(n, c, kind, move, state, after):
    """The process stops inside the word that the key has shown, before the write that gives up. No note stands. In the control the word comes again."""
    A = born(n, c, kind)
    h, kd = A.good[0], A.O.start()
    _, B = robbed(A, h)
    B.hand(tell=state != "open"), state == "mark" and A.mark()
    stops(A.O, after, lambda: A.drop(kd, h.key, True)), move or A.drop(kd, h.key, True), B.hand()
    return takes(A, B.end() or A.O.publish())


def untested(n, c, kind, move):
    """On four matches with no mark a copy holds the whole key, the key on the disk tears, and the word that the key has shown comes. In the control the key is whole."""
    A = born(n, c, kind)
    h, kd = A.good[0], A.O.start()
    robbed(A, h)[1].hand(), A.O.backup(), move and A.O.disk.update(key=Lin(0)), A.drop(kd, h.key, True)
    return A.lost()


def missplit(n, c, kind, move):
    """One piece is false in all bytes that hold it, before the dealer forms the digests that it expects."""
    A = born(n, None, kind)
    kd = A.O.start()
    if move:
        p = A.O.disk["parts"][kd]
        xs = [closed(dict(x, pieces={j: v + (j == c) for j, v in x["pieces"].items()})) for x in p["bytes"]]
        A.O.disk["parts"][kd] = closed(dict(p, bytes=xs, sums=[digest(A.O.vk, k, x) for k, x in zip(p["map"], xs)]))
    A.hand()
    return A.end() and A.stuck()


def unvouched(n, c, kind, move):
    """No honest host can vouch for an erasure, since the adversary may hold copies, and the cheater refuses."""
    A = born(n, c, kind)
    for h in A.good:
        h.unsure = move
    A.refused()
    lists = [A] + [Four(n, [Holder(n, "new " + h.name) for h in A.h], A.O)]
    return not any(A.clear() or B.give() and B.run() for B in lists) and A.O.started == 1 and A.O.whole()


def two_silent(n, c, kind, who):
    """After a void one honest holder cannot report and the cheater is silent. All 16 lists of present and new machines are tried. In the controls one of the two reports."""
    A = born(n, c, kind)
    kd, h = A.refused(), A.good[0]
    h.unsure = who != "holder"
    A.clear(None if who == "cheater" else A.good)
    for k in range(5):
        for out in combinations(A.h, k):
            Four(n, [Holder(n, "%s for %s" % (len(n.sks), x.name)) if x in out else x for x in A.h], A.O).give()
            if A.O.start():
                return False
    return True


def worn(n, c, kind, by):
    """The store fails at one read of the record, the first after those that an honest course makes up to its mark. The network adds one message before the mark:
    a request for the string, an opening of a handing that was answered before a start of the dealer, a report that comes again, or a forged report on an open link."""
    def course(n, fails, by):
        A = born(n, None, kind)
        sound, count = A.O.sound, [0]

        def read():
            count[0] += 1
            count[0] == fails and hole(A.O)
            out = sound()
            count[0] == fails and refill(A.O)
            return out
        A.O.start()
        A.O.sound = read
        hello = A.h[c].hello(dealer=A.O.vk, key=A.h[c].key)
        A.O.send(number=c, **hello), A.O.restart()
        said = A.hand(tell=False)
        by == "opening" and A.O.send(number=c, **hello), by == "forged" and A.O.hear(**said[c] | dict(sig=bytes(32)))
        [A.O.hear(**a) for a in said]
        by == "request" and A.O.publish(), by == "report" and A.O.hear(**said[c]), A.mark()
        return A, count[0]
    A, _ = course(n, course(Land(), 0, None)[1] + 1, by)
    return not (A.O.publish() or A.run())


def unnoted(n, c, kind, move, tear, heal):
    """Record or note reads false in the word that the key has shown, and the process stops before the note is written. In the control the word comes again."""
    A = born(n, c, kind)
    h, kd = A.good[0], A.O.start()
    _, B = robbed(A, h)
    B.hand(), stops(A.O, 0, lambda: (tear(A.O), A.drop(kd, h.key, True), heal(A.O))), move or A.drop(kd, h.key, True)
    return takes(A, B.end())


def jammed(n, c, kind, move, tear, marked):
    """Record or note fails at each read, and the field takes no write. True if no string leaves and a key with no mark stays. In the control the field takes the write."""
    A = born(n, None, kind)
    A.deal(), marked and A.mark(), tear(A.O), move and jam(A.O)
    return not (A.O.publish() or A.end() or starts(A.O) and A.O.publish()) and (marked or A.O.whole())


def jammed_later(n, c, kind, move):
    """The note stands beside a whole mark, record and note read true, and the field takes no write. True if three starts stop."""
    A = born(n, None, kind)
    A.deal(), A.mark(), A.O.load(A.O.backup()), move and jam(A.O)
    return not any(starts(A.O) and A.O.publish() for _ in range(3))


def unmarked(n, c, kind, how):
    """The mark tears for good after the erasure, before a string has left, and no note stands. In the controls it tears before the erasure, or a copy with the whole mark is loaded."""
    A = born(n, None, kind)
    A.deal(), A.mark(), how == "before" or A.O.restart(), how == "copy" and A.O.backup(), A.O.disk.update(mark=dict(A.O.disk["mark"], sig=bytes(32)))
    how == "copy" and A.O.load(A.O.copies[0])
    return not (A.O.publish() or A.run() or A.O.restart() or A.run()) and A.O.disk["key"] is None and A.O.disk["note"] == CLEAN and A.signs()


def forgets(n, c, kind, move, what):
    """The store gives its older form again, with no note: from before a void whose words have left, or from before the word that the key has shown. In the control it keeps what was written."""
    A = born(n, c, kind)
    h, kd = A.good[0], A.O.start()
    if what == "word":
        robbed(A, h)[1].hand(), A.mark()
    last = A.hand(A.good) and A.hand(A.bad, tell=False) if what == "void" else None
    old = copy.deepcopy(A.O.disk)
    A.refuse(kd) if what == "void" else A.drop(kd, h.key, True)
    w = A.words(kd, hold=True)
    move and A.O.disk.update(old), A.O.restart()
    if what == "word":
        return takes(A, A.O.publish())
    A.tell(A.bad[0], "report", kd, last[0]["body"])
    out = A.end()
    A.deliver(w, tell=False)
    return out and A.stuck()


BOTH, I, D = ("import", "drawn"), ("import",), ("drawn",)
def turn(*cases): return [(True, *a) for a in cases or [()]], [(False, *a) for a in cases or [()]]      # the move, and the control for each case


PLAYS = (("false reports of the cheater use up the cap of an import, nobody signs, and the key stays at the dealer", drained, I, *turn()),
         ("a fault that takes key, part and copy between the words to erase and the store of the next dealing loses an imported key", exposed, I, [("words",), ("start",)], [("before",), ("stored",), ("words", True), ("start", True)]),
         ("a key of a link leaks before the mark, the cheater refuses once, and an outsider takes a key that has shown", leaked, BOTH, [(None,)], [("machine",), ("mark",)]),
         ("after a crash in a word to drop the live dealing holds the leaked or wrong key, and bytes leave on it", cut_short, BOTH, *turn((False, False), (True, False))),
         ("the same for the stored list, on the next dealing, where the void is written first", cut_short, BOTH, *turn((False, True), (True, True))),
         ("after this crash a silent thief takes bytes, the repeated word does not say that the key has shown, and an outsider takes the imported key from the next dealing", unsaid, I, *turn((True, False))),
         ("the same on this dealing, imported or drawn, if all four report before the word", unsaid, BOTH, *turn((True, True))),
         ("both moves before a first word", unsaid, I, *turn((False, False), (False, True))),
         ("the second for a draw", unsaid, D, *turn((False, True))),
         ("no bytes went astray, and a word that the key has shown gives up a sound imported key", wasted, I, *turn()),
         ("a string that left before the word passes at an outsider after it", early_string, BOTH, *turn()),
         ("a crash before the first write of the word: an outsider takes a key that has shown", unwritten, BOTH, *turn(("mark", 0), ("four", 0), ("open", 0))),
         ("the same below four matches after the write of the list, where it comes before the void", unwritten, BOTH, *turn(("open", 1))),
         ("with no mark the erasure takes part and copies beside a torn imported key, and the dealer has no whole key", untested, I, *turn()),
         ("a fault in the split passes all reports, with nobody corrupt: the string leaves, no three sign, and the dealer has erased", missplit, BOTH, *turn()),
         ("no honest host can vouch for an erasure: an import ends at its first void, with the key at the dealer", unvouched, I, *turn()),
         ("one honest holder cannot report beside a silent cheater: no dealing of an import starts on any list", two_silent, I, [(None,)], [("holder",), ("cheater",)]),
         ("the process stops before the note is written: the job goes on, the word is lost, and an outsider takes a key that has shown", unnoted, BOTH, *turn((blur, clear_up), (hole, refill))),
         ("a store that loses a void unseen: the string leaves, no three sign, and the dealer has erased", forgets, BOTH, *turn(("void",))),
         ("a store that gives an erased form again: an outsider takes a key that has shown", forgets, BOTH, *turn(("word",))))
CALM = (("where a request reads record and note first, one more request moves a failed read before the mark, and the job ends with no string", worn, BOTH, [("request",)], [(None,)]),
        ("the same by an opening that comes again after a start; a repeated or forged report fails a test in memory before any read, and stands among the controls", worn, BOTH, [("opening",)], [(None,), ("report",), ("forged",)]),
        ("the record fails beside a field that takes no write: no string leaves under a mark", jammed, BOTH, *turn((hole, True))),
        ("the same if the note fails, where a request reads it", jammed, BOTH, *turn((blur, True))),
        ("the same with no mark: a drawn key stays", jammed, D, *turn((blur, False), (hole, False))),
        ("under the note such a field stops each start, while record and note read true", jammed_later, BOTH, *turn()),
        ("the mark tears after the erasure, with no note and no copy: no string leaves, and the holders keep the key", unmarked, BOTH, [("after",)], [("before",), ("copy",)]))      # nobody is corrupt

if __name__ == "__main__":
    for rows, at in ((PLAYS, (0, 1, 3)), (CALM, (0,))):
        for text, play, kinds, *cases in rows:
            runs = [[(c, k, *a) for a in x for k in kinds for c in at] for x in cases]
            got = [sum(bool(play(Land(i), *a)) for i, a in enumerate(x)) for x in runs]
            check("%s: %d of %d, and %d of %d in the controls" % (text, got[0], len(runs[0]), got[1], len(runs[1])), got == [len(runs[0]), 0])
    sys.exit(0 if all(good) else 1)
