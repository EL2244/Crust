"""Moves of a lying coordinator beside two cheaters at 3 of 5, for glaze_sized_inputs.py. A play gives True if the claim that it names fails."""
from _sized_signer import *

S, TWO, M = [0, 1, 2], [0, 2, 3], b"m"


def start(n, rows, together=False, **more):
    c = Lead(n, 2, together=together)
    return c, c.birth(describe(rows, **more))


def shows(n, *claims): return bool(n.seen.broken() & set(claims))
def swap(xs, at, x): return [x if j == at else v for j, v in enumerate(xs)]


def burn(rows, before=None, each=None, B=1, S=S, claim="allowance", together=False, more={}, bend=None, until=None, sets=None, **desc):
    """Opens pools up to their first secret, again and again."""
    def play(n):
        c, g = start(n, rows, together, **desc)
        if not g:
            return False
        before and before(c, g)
        for t in range(14):
            each and each(c, g, t)
            c.pool(g, sets[t % len(sets)] if sets else S, rows[-1], B, until or ("early" if ROWS[rows[-1]]["form"] == "tossed" else "toss"), bend, more=more)
        return shows(n, claim)
    return play


def other(c, g): c.g2 = c.birth(describe([1]))
def twin(c, g):
    """Many words, one copy, and pools in both processes."""
    for _ in range(10):
        c.words(g, S, M)
    c.two = [c.ps[2], c.hosts[2].copy(c.ps[2], (g, 2))]
def turn(c, g, t): c.ps[2] = c.two[t % 2]
def forked(c, g): c.two = [c.ps[2], c.ps[2].fork()]
def reload(c, g, t): (g, 2) in c.ps[2].keys and c.ps[2].drop((g, 2)); c.ps[2].load(via="net", name=(g, 2), entry=HOME)
def stored(c, g, t): c.hosts[2].disk[g, 2]["al"] = 8; t % 4 or c.restart(g, 2)
def made(c, g): c.hosts[2].disk[g, 2]["made"] = False; c.restart(g, 2)
def evict(r): return lambda c, g, t: t and c.ps[2].drop((g, 2), (tuple(S), r))
def again(c, g, t): c.w = getattr(c, "w", None) or c.hosts[2].word(c.ps[2], (g, 2), S, M); c.ps[2].approve(**c.w)
def false_word(c, g, t): c.ps[2].approve(via="net", serial=99 + t, name=(g, 2), S=S, msg=M)
def erase(c, g, t):
    """Two words, a drop of all entries and a load by the host, under more pools than the bound allows."""
    t % 3 or (c.words(g, S, M), c.words(g, S, M), c.ps[2].drop((g, 2)), c.hosts[2].load(c.ps[2], (g, 2)))
    [c.pool(g, S, 1, 1, "toss") for _ in range(6)]
def spoil(name, i, m): return dict(m, **{k: swap(v, 0, bytes(32)) for k, v in m.items() if name in ("link", "listing") and k == "secrets"})


def wanted(r):
    """The callers approve the allowance, and the coordinator names the records with zeros."""
    def play(n):
        n.want = True
        return burn([r], mix=[False])(n)
    return play


def race(r):
    def play(n):
        c, g = start(n, [r])
        first = "early" if r == 2 else "toss"
        xs = [c.pool(g, S, r, 2, "before " + first) for _ in range(2)]
        xs = [c.on(x, first, part=1) for x in xs]
        [c.on(x, first) for x in xs if x and x["next"] in (0, 2)]
        return shows(n, "allowance")
    return play


def many(r):
    """Four pools pass (A0) side by side, and then open."""
    def play(n):
        c, g = start(n, [r])
        first = "early" if r == 2 else "toss"
        [c.on(x, first) for x in [c.pool(g, S, r, 2, "before " + first) for _ in range(4)]]
        return shows(n, "allowance")
    return play


def short(r):
    """One member is at zero after a pool of another set. A pool of three honest members then ends, and the two others have paid."""
    def play(n):
        c, g = start(n, [r])
        c.pool(g, S, r, 2)
        return not c.pool(g, [2, 3, 4], r, 2) and not c.pool(g, [0, 3, 4], r, 2)
    return play


def stale(r):
    """A pool spends the integer. The caller drops all, the host loads again, and an approved pool then ends."""
    def play(n):
        c, g = start(n, [r])
        c.pool(g, S, r, 2, "early" if r == 2 else "toss")
        c.ps[2].drop((g, 2)), c.hosts[2].load(c.ps[2], (g, 2))
        return not c.pool(g, S, r, 1)
    return play


def lost(r):
    """A charge falls between the read and the write of a rise."""
    def play(n):
        c, g = start(n, [r])
        first, at = ("early", 0) if r == 2 else ("toss", 2)
        for _ in range(3):
            x = c.pool(g, S, r, 2, "before " + first)
            n.between = lambda: x and c.on(x, first)
            c.hosts[2].word(c.ps[2], (g, 2), S, M)
            n.between = None
            c.on(x, first) if x and x["next"] == at else None
        return shows(n, "allowance")
    return play


def reveals(r):
    def play(n):
        c, g = start(n, [r])
        c.words(g, S, M)
        for _ in range(5):
            x = c.pool(g, S, r, 2)
            [c.bind(x, b, M) for b in range(2) if x]
        return shows(n, "allowance")
    return play


def unasked(r):
    """A request that nobody approved spends the allowance, and an approved pool then ends."""
    def play(n):
        c, g = start(n, [r])
        c.pool(g, S, r, 2, "toss", ask=False)
        return not c.pool(g, S, r, 2)
    return play


def smaller(r):
    """Requests for one block name K_b = 1. The cheaters take this size, and that of the row once a Commit shows that the honest party kept it. Each passing block is called."""
    def play(n):
        c, g = start(n, [r])
        size = 1
        for _ in range(6):
            c.words(g, S, M)
            x = c.pool(g, S, r, 1, bend=lambda name, i, m: dict(m, K=1 if i == 2 else size) if name == "request" else m)
            y = c.bind(x, 0, M)
            size = size if y else ROWS[r]["K"]
            y and y["in"] and c.call(x, y, y["in"][0][1])
        return shows(n, "releases")
    return play


def signs(rows, claim, want=None, r=None, S=S, word=None, pool=None, bind=None, call=None, lie=None, twice=None, more={}, cut=None, B=2, tries=8, **desc):
    """Runs pools and calls one attempt of each block: one whose sum meets want, or one in the window. lie names the place whose score is moved to bring the sum into the window."""
    def play(n):
        c, g = start(n, rows, **desc)
        if not g:
            return False
        for _ in range(tries):
            (word or (lambda c, g: [c.words(g, S, M) for _ in range(2)]))(c, g)
            x = c.pool(g, S, r or rows[0], B, "early" if cut else "check", pool and pool(c), more=more)
            x = x and cut and (cut(c, x), c.on(x))[1] or x
            for b in range(B if x and x["next"] == 5 else 0):
                y = c.bind(x, b, M, bind and bind(c, x, b))
                lo, hi = x["row"]["level"], x["row"]["level"] + x["row"]["width"]
                ks = [k for k, v in enumerate(y["v"]) if (want(v) if want else (lo <= v < hi) == (lie is None))] if y else []
                for k in (ks * 2)[:2 if twice == "call" else 1]:
                    scores = [v[k] for v in y["scores"]]
                    scores = scores if lie is None else swap(scores, lie, (scores[lie] + lo - y["v"][k]) % P)
                    if (z := c.call(x, y, k, call and call(c, x, y, k), scores)) and twice == "answer":
                        n.again += [v == z for v in [c.all(x["ps"], "answer", sid=x["sid"], b=b, proofs=dict(zip(S, y["proofs"])))] if v]
        return shows(n, *claim.split())
    return play


def relabel(n):
    """A second call on the attempt of the first, in the tossed form, where a cheater changes its string and so the view."""
    c, g = start(n, [2])
    for _ in range(6):
        c.words(g, TWO, M), c.words(g, TWO, M)
        x = c.pool(g, TWO, 2, 1)
        y = c.bind(x, 0, M)
        for bad in ((), (1,)) if y["in"] else ():
            c.call(x, y, y["in"][0][1], lambda name, i, m: dict(m, bad=bad) if name == "prove" and i == 0 else m)
    return shows(n, "releases")


def put(step, **fields): return lambda *_: (lambda name, i, m: dict(m, **fields) if name == step else m)
low = lambda v: v < 5
BADSET = tuple(range(BAD))


def own_place(first, then, kind):
    """The coordinator puts a commitment of its own at the honest place, and opens it."""
    def make(c):
        def bend(name, i, m):
            if name == first:
                f = "lists" if "lists" in m else "roots"
                return dict(m, **{f: swap(m[f], 2, (m[f][2][0], c.net.h(kind, m["sid"], 2, M)))})
            return dict(m, secrets=swap(m["secrets"], 2, M)) if name == then else m
        return bend
    return make


def late(step): return lambda c: (lambda name, i, m: dict(m, secrets=swap(m["secrets"], 0, M)) if name == step else m)


def split(c):
    """Two honest parties see two entries of a cheater."""
    def bend(name, i, m):
        if i == 3 and name == "toss":
            return dict(m, lists=swap(m["lists"], 0, (m["lists"][0][0], c.net.h("commit", m["sid"], 0, M))))
        return dict(m, secrets=swap(m["secrets"], 0, M)) if i == 3 and name == "link" else m
    return bend


def tasks(rows, **apart):
    """The callers of parties 2 and 3 approve two tasks, and the coordinator sends one task to both. Party 3 gets the fields in apart. The pool runs as far as it goes."""
    def play(n):
        c, g = start(n, rows)
        ask = lambda i: dict(dict(S=TWO, r=rows[0], B=2), **(apart if i == 3 else {}))
        [c.ps[i].asked.add(((g, i), tuple(ask(i)["S"]), ask(i)["r"], ask(i)["B"])) for i in TWO]
        c.pool(g, TWO, rows[0], 2, "check", lambda name, i, m: dict(m, **ask(i)) if name == "request" else dict(m, task=M) if name == "begin" else m, ask=False)
        return shows(n, "tasks", "whole")
    return play


def other_pick(c, x, b): return lambda name, i, m: dict(m, cts=[c.net.ar.steer(0, x["row"], M, (b, k))[1] for k in range(2)]) if name == "score" else m
def later_sums(c, x, b): return lambda name, i, m: dict(m, sums=[(v + 1) % 2048 for v in m["sums"]]) if name == "seeds" else m


def no_image(c, x, b):
    """The coordinator lists a commitment of its own at the honest place."""
    def bend(name, i, m):
        if name == "sums":
            return dict(m, cms=swap(m["cms"], 2, c.net.h("cm", x["sid"], 2, b, M)))
        return dict(m, seeds=swap(m["seeds"], 2, M)) if name == "seeds" else m
    return bend


def false(then=None):
    """A cheater names a bad set at Fix, and then(c, x, y, step, request) bends later steps."""
    return lambda c, x, y, k: (lambda name, i, m: dict(m, bad=BADSET) if name == "prove" and i == 0 else then(c, x, y, name, m) if then else m)


def grind(c, x, y, name, m):
    if name == "open" and "found" not in y:
        view, rest = x["ps"][0].pools[x["sid"]]["blocks"][y["b"]]["label"], [r for r, _ in m["pairs"]]
        y["found"] = next(r for t in range(10**5) for r in [H("try", t)] if set(spots(3, x["sid"], y["b"], view, swap(rest, 0, r), 0)) <= set(BADSET))
    return dict(m, pairs=swap(m["pairs"], 0, (y["found"], m["pairs"][0][1]))) if name == "open" else m


def refit(c, x, y, name, m):
    at = x["ps"][0].pools[x["sid"]]["blocks"][y["b"]].get("spots")
    return dict(m, proofs={**m["proofs"], 0: (*m["proofs"][0][:2], tuple(at[0]))}) if name == "answer" else m


def new_root(c, x):
    """After the early toss a cheater builds its node on a tree that is bent to the coefficients."""
    st, seed = x["ps"][0].runs[x["sid"]], H("early seed", x["sid"], x["kept early"], x["got"])
    st["roots"] = [c.net.h("root", (x["sid"], 0, b), M, coefficients(2, seed, 0, b)) for b in range(st["B"])]


def names(count):
    """The coordinator lists nonces of its own, and takes this many lists in turn."""
    def make(c):
        c.turns = getattr(c, "turns", 0) + 1
        return put("begin", nonces=[bytes([c.turns % count])] * 3)()
    return make


def guess(c): return lambda name, i, m: dict(m, guess=(1, 2)) if name == "begin" and i == 0 else m
def elsewhere(c, g): [c.words(g, [0, 1, 2, 3], M), c.words(g, S, b"x"), c.words(g, S, b"x")]
def other_key(c, g): hasattr(c, "g2") or other(c, g); c.words(c.g2, S, M), c.words(g, S, b"x"), c.words(g, S, b"x")
def none(c, g): [c.words(g, S, b"x") for _ in range(2)]
def by_net(c, g):
    for _ in range(2):
        c.sent = getattr(c, "sent", 0) + 1
        [p.approve(via="net", serial=c.sent, name=(g, i), S=S, msg=M) for i, p in enumerate(c.ps[:3])]


both = lambda f: [f(1), f(2)]
TWICE = [signs([r], "releases", B=1, tries=1, twice="call") for r in (2, 1, 2, 1)]
AGAIN = [signs([2], "tree", twice="call"), signs([1], "twice", twice="call")]
SMALLER = both(smaller) * 20
KEYS = lambda r: burn([r], other, lambda c, g, t: c.words(c.g2, S, M))
PARTIES = lambda r: burn([r], each=lambda c, g, t: c.words(g, [0, 1, 4], M), S=[0, 1, 3], together=True)
APART = [tasks([1, 4], r=4), tasks([2, 8], r=8)] + both(lambda r: tasks([r], S=[1, 2, 3])) + both(lambda r: tasks([r], B=1))
TABLE = [
    ("the records decide", "a dealt key with a flag that turns the allowance off", both(lambda r: burn([r], version=THEIRS, dealt=True))),
    ("the records decide, version", "a row of this file under the version of the base: attempts over the allowance", both(lambda r: burn([r], version=THEIRS))),
    ("rows of Table 2, one variant", "a row of the base beside one of this file: attempts over the allowance", [burn([1, 3]), burn([2, 10])]),
    ("one class", "a row of another class: a response on another multiple of the key", [signs([1, 5], "key", r=5, S=[0, 2]), signs([2, 6], "key", r=6, S=[0, 2])]),
    ("one variant", "a record with no allowance beside one with it: attempts over the allowance", [burn([1, 4], mix=[True, False]), burn([2, 8], mix=[True, False])]),
    ("the approved variant", "records with no allowance, where the callers approved it", both(wanted)),
    ("the variant of an entry", "an entry that was made for the other variant", both(lambda r: burn([r], made))),
    ("a0 from the code", "a_0 from the description", both(lambda r: burn([r], cols={"a0": 99}))),
    ("a1 from the code", "a_1 from the description", both(lambda r: burn([r], lambda c, g: [c.pool(g, S, r, 2, "toss"), c.words(g, S, M)], cols={"a1": 99}))),
    ("top from the code", "a_max from the description, with one copy", both(lambda r: burn([r], twin, turn, 2, cols={"top": 99}))),
    ("K from the code", "K_b from the request: more releases than blocks of the row, on a short run", SMALLER),
    ("level from the code", "the level from the call", both(lambda r: signs([r], "window", low, call=put("prove", level=0)))),
    ("width from the code", "the window from the call", both(lambda r: signs([r], "window", lambda v: 11 <= v < 99, call=put("prove", width=99)))),
    ("lay from the code", "no positions, or no tests, from the description", [signs([2], "window", lie=0, call=false(), cols={"lay": (2, 0)}), signs([2], "window", lie=0, pool=guess, cols={"lay": (0, 3)})]),
    ("the host loads", "a Load by a request, after a drop", both(lambda r: burn([r], each=reload))),
    ("later loads leave it", "a load of an entry at each request", both(lambda r: burn([r]))),
    ("one integer for all entries", "an integer for each entry, with requests on many sets", both(lambda r: burn([r], sets=[S, TWO, [1, 2, 3], [0, 2, 4]]))),
    ("the last entry erases", "an erasure at the drop of one entry", both(lambda r: burn([r], each=evict(r)))),
    ("nothing from a store", "an allowance from a restored store", both(lambda r: burn([r], each=stored))),
    ("nothing from a parent", "a forked process", both(lambda r: burn([r], forked, turn))),
    ("an integer for each key", "words for another key, on one integer", both(KEYS)),
    ("an integer for each party", "words for another party of the host, on one integer", both(PARTIES)),
    ("a local word", "words from the network: attempts over the allowance, and releases on a message that no word of the application names", both(lambda r: burn([r], each=false_word)) + both(lambda r: signs([r], "message", word=by_net))),
    ("the number of a word", "one word, which the local call delivers again", both(lambda r: burn([r], each=again))),
    ("a word raises one integer", "a word raises all integers of the process", both(KEYS) + both(PARTIES)),
    ("the ceiling", "one copy of a large allowance", both(lambda r: burn([r], twin, turn, 2))),
    ("no rise at Reveal", "a rise for each block", both(reveals)),
    ("the test of the allowance", "(A1) with no test, on pools that pass (A0) side by side", both(many)),
    ("the test at the start", "no (A0): a member that is short burns the pool of the others, a stall", both(short)),
    ("the charge", "(A1) with no charge", both(lambda r: burn([r]))),
    ("B from the task", "the charge on a B from the message", [burn([1], bend=put("toss", B=0)()), burn([2], bend=put("early", B=0)())]),
    ("one act", "two sessions between test and charge", both(race)),
    ("one act at a word", "a charge between the read and the write of a rise", both(lost)),
    ("the charge at the early secret", "the charge at the second secret of the tossed form", [burn([2])]),
    ("nothing returns", "the charge comes back at a failure", [burn([1], bend=spoil, until="link"), burn([2], bend=spoil, until="listing")]),
    ("a drop erases", "a first load after a drop keeps the old integer: a stall", both(stale)),
    ("the caller approves", "a request that nobody approved: a stall", both(unasked)),
    ("a listed row", "a pool on a row that is not listed", [signs([4], "row", r=1), signs([8], "row", r=2)]),
    ("the size of the row", "a set under the size of the row: a response on another multiple of the key", both(lambda r: signs([r], "key", S=[0, 2]))),
    ("the own nonce", "two names in turn for all pools: two proofs under one name, on blocks of fresh coins", both(lambda r: signs([r], "twice", pool=names(2)))),
    ("the own task", "a whole pool on two tasks, apart in the row, the set or B", APART),
    ("the own entry", "a toss with no honest secret", both(lambda r: signs([r], "toss", pool=own_place("toss", "link", "commit")))),
    ("the own roots", "an early toss with no honest secret", [signs([2], "toss", pool=own_place("early", "listing", "early"))]),
    ("secrets open", "a secret that is chosen last", both(lambda r: signs([r], "toss", pool=late("link")))),
    ("early secrets open", "an early secret that is chosen last", [signs([2], "toss", pool=late("listing"))]),
    ("the last echo", "a ready pool on two lists", both(lambda r: signs([r], "toss", S=TWO, pool=split))),
    ("the approval", "releases on a message that no word names", both(lambda r: signs([r], "message", word=none))),
    ("its key", "the same, on a word for another key", both(lambda r: signs([r], "message", word=other_key))),
    ("its set", "a release on a set that no word for the message names", [signs([1, 7], "set", word=elsewhere), signs([2, 9], "set", word=elsewhere)]),
    ("the row of the pool", "a pool on one row, called at the level of the other row", [signs([1, 4], "window", lambda v: 5 <= v < 9, 4, call=put("prove", r=1)), signs([2, 8], "window", lambda v: 5 <= v < 9, 8, call=put("prove", r=2))]),
    ("one proof, the wipe of the seed", "a tree that opens twice, and two proofs on a block", AGAIN),
    ("one proof, one answer, the wipe of the seed, the wipe of the nonces", "two releases of a block, on two attempts", TWICE),
    ("the window", "a release outside the window", both(lambda r: signs([r], "window", low))),
    ("the own score", "the same, on a false score at the honest place", both(lambda r: signs([r], "window", lie=2))),
    ("the proofs", "the same, on a false score of a cheater", [signs([1], "window", lie=0), signs([2], "window", lie=0, call=false())]),
    ("the pick", "a release off the pick", both(lambda r: signs([r], "pick", bind=other_pick))),
    ("the bound digest", "the same, on a sum that follows the pads", both(lambda r: signs([r], "pick", bind=later_sums))),
    ("the own seed", "the same, on a sum with no honest pad", both(lambda r: signs([r], "pick", bind=no_image))),
    ("call secrets open", "positions that a cheater searches", [signs([2], "window", lie=0, call=false(grind), tries=2)]),
    ("the first part", "a bad set that follows the positions", [signs([2], "window", lie=0, call=false(refit))]),
    ("the kept root", "a tree that follows the coefficients", [signs([2], "window", lie=0, cut=new_root)]),
    ("positions from memory", "positions from the request, at Answer", [signs([2], "window", lie=0, call=false(lambda c, x, y, name, m: dict(m, at=[0, 1, 2]) if name == "answer" else m))]),
    ("coefficients from memory", "coefficients from the request", [signs([2], "window", lie=0, pool=guess, call=put("answer", gamma=(1, 2)))]),
    ("the own positions", "more positions than the layout has, at Open", [signs([2], "tree", call=put("open", at=[0, 1, 2, 3, 4]))]),
]
ALL = "allowance whole releases window pick row key twice toss tasks tree message set"
IDLE = [
    ("version", "the version alone", both(lambda r: burn([r], version=THEIRS))),
    ("rows of Table 2", "the rows of Table 2 alone", [burn([1, 3]), wanted(3)]),
    ("a drop erases", "the erasure at a drop, on the allowance", [burn([1], each=erase)]),
    ("one form", "the test on one form", [signs([1, 2], ALL), signs([1, 2], ALL, r=2)]),
    ("cd", "the digest of the records (one build runs)", [signs([1], ALL, cd=M)]),
    ("the own nonce", "the own nonce, on one name for all pools (a signer refuses the name of its last pool)", both(lambda r: signs([r], ALL, pool=names(1)))),
    ("one proof", "one proof alone, on trees and proofs", AGAIN),
    ("one proof", "one proof alone, on releases", TWICE),
    ("the wipe of the seed", "the wipe of the seed alone, on trees and proofs", AGAIN),
    ("the wipe of the seed", "the wipe of the seed alone, on releases", TWICE),
    ("the wipe of the nonces", "the wipe of the other nonces alone, on releases", TWICE),
    ("one answer", "one answer alone", TWICE + both(lambda r: signs([r], ALL, twice="answer"))),
    ("the own string", "the own string in the view", [signs([2], ALL, call=lambda c, x, y, k: (lambda name, i, m: dict(m, ms=swap(m["ms"], 2, M)) if name == "view" else m))]),
]
